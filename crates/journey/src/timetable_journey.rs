use crate::{
    Answer,
    discovery::{Group, Probe, group, probes},
    timetable::{Goal, Ride, shortlist, vector},
};
use chrono::{NaiveDate, Utc};
use railopt_core::{
    Coverage, Itinerary, Leg, Offer, OfferKey, Query, SearchResult, Snapshot, Stats, Status, Stock,
    Termination, Trip, local_time, score,
};
use railopt_data::gtfs::{Timetable, Window};
use railopt_provider::{LiveError, Railway, Sample, assemble_observed};
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    sync::atomic::{AtomicBool, Ordering},
    time::{Duration, Instant},
};

const MAX_GROUPS: usize = 12;
const MAX_PENDING: usize = 24;

#[derive(Serialize)]
pub struct TimetableReport {
    pub version: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub release_tag: Option<String>,
    pub first_day: NaiveDate,
    pub last_day: NaiveDate,
    pub groups: usize,
    pub requests: usize,
    pub failure: Option<String>,
}

trait LiveSource {
    fn requests_sent(&self) -> usize;
    fn recent_sample(&self, group: &Group) -> Option<Sample>;
    fn direct_sample(
        &self,
        group: &Group,
        deadline: Instant,
        cancel: &AtomicBool,
    ) -> Result<Sample, LiveError>;
}
impl LiveSource for Railway {
    fn requests_sent(&self) -> usize {
        Railway::requests_sent(self)
    }
    fn recent_sample(&self, g: &Group) -> Option<Sample> {
        Railway::recent_sample(self, g.0, &g.1, &g.2)
    }
    fn direct_sample(
        &self,
        g: &Group,
        deadline: Instant,
        cancel: &AtomicBool,
    ) -> Result<Sample, LiveError> {
        Railway::direct_sample(self, g.0, &g.1, &g.2, deadline, cancel)
    }
}

fn live_failure(err: &LiveError, cancel: &AtomicBool) -> Termination {
    match err {
        LiveError::Interrupted if cancel.load(Ordering::Relaxed) => Termination::Cancelled,
        LiveError::Interrupted => Termination::Timeout,
        _ => Termination::SourceUnavailable,
    }
}

/// Explore a bounded list of independently dated OD queries. Probe the missing
/// link first; only buy network time for the supporting legs when a scheduled
/// bridge in the requested time window actually exists. The final solver
/// receives the same samples as normal shortlisted routes.
struct DiscoveryRun<'a> {
    source: &'a dyn LiveSource,
    q: &'a Query,
    budget: usize,
    deadline: Instant,
    cancel: &'a AtomicBool,
    interactive: bool,
    first_day: NaiveDate,
    last_day: NaiveDate,
}
fn discover(
    run: DiscoveryRun<'_>,
    jobs: &[Probe],
    groups: &mut BTreeMap<Group, Sample>,
    hits: &mut usize,
) -> Result<(), LiveError> {
    let DiscoveryRun {
        source,
        q,
        budget,
        deadline,
        cancel,
        interactive,
        first_day,
        last_day,
    } = run;
    let valid = |g: &Group| (first_day..=last_day).contains(&g.0);
    fn get(
        source: &dyn LiveSource,
        groups: &mut BTreeMap<Group, Sample>,
        g: &Group,
        deadline: Instant,
        cancel: &AtomicBool,
        interactive: bool,
        hits: &mut usize,
    ) -> Result<(), LiveError> {
        if groups.contains_key(g) {
            return Ok(());
        }
        if cancel.load(Ordering::Relaxed) || Instant::now() >= deadline {
            return Err(LiveError::Interrupted);
        }
        let sample = if interactive {
            if let Some(sample) = source.recent_sample(g) {
                *hits += 1;
                sample
            } else {
                source.direct_sample(g, deadline, cancel)?
            }
        } else {
            source.direct_sample(g, deadline, cancel)?
        };
        groups.insert(g.clone(), sample);
        Ok(())
    }
    for job in jobs {
        if cancel.load(Ordering::Relaxed) || Instant::now() >= deadline {
            return Err(LiveError::Interrupted);
        }
        if !valid(&job.bridge) || job.support.iter().any(|g| !valid(g)) {
            continue;
        }
        let needed = std::iter::once(&job.bridge)
            .chain(&job.support)
            .filter(|g| !groups.contains_key(*g))
            .collect::<BTreeSet<_>>()
            .len();
        if groups.len() + needed > budget {
            continue;
        }
        get(
            source,
            groups,
            &job.bridge,
            deadline,
            cancel,
            interactive,
            hits,
        )?;
        let feasible = groups[&job.bridge].snapshot.trips.iter().any(|t| {
            !t.cancelled
                && (q.train_kinds.is_empty() || q.train_kinds.contains(&t.kind))
                && t.stops.first().is_some_and(|s| s.dep_abs >= job.earliest)
                && t.stops.last().is_some_and(|s| s.arr_abs <= job.latest)
        });
        if feasible {
            for g in &job.support {
                get(source, groups, g, deadline, cancel, interactive, hits)?;
            }
        }
        if groups.len() >= budget {
            break;
        }
    }
    Ok(())
}

fn quotes(window: &Window, ride: Ride, sample: &Sample) -> Vec<Offer> {
    let trip = &window.trips[ride.trip];
    let board = &trip.stops[ride.board];
    let alight = &trip.stops[ride.alight];
    if !sample.snapshot.trips.iter().any(|t| {
        t.trip_id == trip.trip_id
            && t.service_date == trip.service_date
            && t.stops[0].dep_abs == board.dep_abs
            && t.stops[1].arr_abs == alight.arr_abs
            && t.stops[0].station_id == board.station_id
            && t.stops[1].station_id == alight.station_id
    }) {
        return Vec::new();
    }
    sample
        .snapshot
        .offers
        .iter()
        .filter(|o| {
            o.key.trip_id == trip.trip_id
                && o.key.service_date == trip.service_date
                && o.key.board_seq == 0
                && o.key.alight_seq == 1
        })
        .map(|o| Offer {
            key: OfferKey {
                board_seq: ride.board,
                alight_seq: ride.alight,
                ..o.key.clone()
            },
            ..o.clone()
        })
        .collect()
}

fn allowed(q: &Query, seat: &str) -> bool {
    (q.seat_classes.is_empty() || q.seat_classes.contains(seat))
        && (q.allow_standing || seat != "standing")
}

fn no_stock(stock: &Stock, people: u32) -> bool {
    matches!(stock, Stock::Unavailable) || matches!(stock, Stock::Available(n) if *n < people)
}

fn key(window: &Window, ride: Ride, seat: &str) -> OfferKey {
    let trip = &window.trips[ride.trip];
    OfferKey {
        trip_id: trip.trip_id.clone(),
        service_date: trip.service_date,
        board_seq: ride.board,
        alight_seq: ride.alight,
        seat_class: seat.into(),
    }
}

fn candidate(table: &Timetable, window: &Window, q: &Query, plan: &[Ride]) -> Itinerary {
    let objectives = vector(window, q, plan, 1);
    let legs = plan
        .iter()
        .enumerate()
        .map(|(i, &ride)| {
            let trip = &window.trips[ride.trip];
            let a = &trip.stops[ride.board];
            let b = &trip.stops[ride.alight];
            let mut possible_seat_change = false;
            let transfer_buffer = i.checked_sub(1).and_then(|i| {
                let last = plan[i];
                possible_seat_change = last.trip == ride.trip;
                (!possible_seat_change).then(|| {
                    a.dep_abs - window.trips[last.trip].stops[last.alight].arr_abs - q.min_transfer
                })
            });
            Leg {
                key: key(window, ride, "unverified"),
                train_no: trip.train_no.clone(),
                from: a.station_id.clone(),
                to: b.station_id.clone(),
                from_name: table.station(&a.station_id).name,
                to_name: table.station(&b.station_id).name,
                depart: local_time(a.dep_abs),
                arrive: local_time(b.arr_abs),
                people: q.people,
                price_fen: None,
                stock: Stock::Unknown,
                status: Status::Unknown,
                observed_at: None,
                expires_at: None,
                source: None,
                transfer_buffer,
                cross_station: None,
                possible_seat_change,
            }
        })
        .collect();
    Itinerary {
        objectives,
        legs,
        status: Status::Unknown,
        total_price_fen: None,
        score: score(&objectives, &q.preferences.weights),
    }
}

type ObservedLeg<'a> = (&'a str, NaiveDate, &'a str, &'a str, &'a str, &'a str);

fn fingerprint(it: &Itinerary) -> Vec<ObservedLeg<'_>> {
    it.legs
        .iter()
        .map(|l| {
            (
                l.key.trip_id.as_str(),
                l.key.service_date,
                l.from.as_str(),
                l.to.as_str(),
                l.depart.as_str(),
                l.arrive.as_str(),
            )
        })
        .collect()
}

// Restore intermediate timetable stops for agreed train instances, while giving
// live stop times priority whenever a timetable is stale or missing a train.
fn add_timetable_stops(snapshot: &mut Snapshot, window: &Window, selected: &BTreeSet<usize>) {
    let timetable: BTreeMap<_, _> = selected
        .iter()
        .map(|&index| {
            let trip = &window.trips[index];
            ((trip.trip_id.as_str(), trip.service_date), trip)
        })
        .collect();
    let mut by_trip = BTreeMap::<_, Vec<_>>::new();
    for offer in &mut snapshot.offers {
        by_trip
            .entry((offer.key.trip_id.clone(), offer.key.service_date))
            .or_default()
            .push(offer);
    }
    for observed in &mut snapshot.trips {
        let id = (observed.trip_id.as_str(), observed.service_date);
        let Some(schedule) = timetable.get(&id) else {
            continue;
        };
        let Some(offers) = by_trip.get_mut(&(id.0.to_owned(), id.1)) else {
            continue;
        };
        let Some(indices) = match_schedule(observed, schedule, offers) else {
            continue;
        };
        for offer in offers {
            offer.key.board_seq = indices[offer.key.board_seq];
            offer.key.alight_seq = indices[offer.key.alight_seq];
        }
        observed.stops.clone_from(&schedule.stops);
    }
}

fn match_schedule(observed: &Trip, schedule: &Trip, offers: &[&mut Offer]) -> Option<Vec<usize>> {
    // One side of a partially observed stop may merely mirror the known side.
    // Match actual boarding departure and alighting arrival evidence only.
    let mut use_arrival = vec![false; observed.stops.len()];
    let mut use_departure = use_arrival.clone();
    for offer in offers {
        *use_arrival.get_mut(offer.key.alight_seq)? = true;
        *use_departure.get_mut(offer.key.board_seq)? = true;
    }
    let mut indices = Vec::with_capacity(observed.stops.len());
    for (i, stop) in observed.stops.iter().enumerate() {
        let mut matches = schedule.stops.iter().filter(|s| {
            s.station_id == stop.station_id
                && (!use_arrival[i] || s.arr_abs == stop.arr_abs)
                && (!use_departure[i] || s.dep_abs == stop.dep_abs)
        });
        let position = matches.next()?.seq;
        if matches.next().is_some() || indices.last().is_some_and(|&prev| prev >= position) {
            return None;
        }
        indices.push(position);
    }
    Some(indices)
}

pub fn search_timetable(
    table: &Timetable,
    railway: Option<&Railway>,
    q: &Query,
    via: &[String],
    goal: Goal,
    cancel: &AtomicBool,
) -> Result<Answer, String> {
    search_timetable_with_preview(table, railway, q, via, goal, cancel, None::<fn(Answer)>)
}

pub fn search_timetable_with_preview(
    table: &Timetable,
    railway: Option<&Railway>,
    q: &Query,
    via: &[String],
    goal: Goal,
    cancel: &AtomicBool,
    preview: Option<impl FnOnce(Answer)>,
) -> Result<Answer, String> {
    run(
        table,
        railway.map(|r| r as &dyn LiveSource),
        q,
        via,
        goal,
        cancel,
        Delivery::Once(preview.map(|send| Box::new(send) as Box<dyn FnOnce(Answer)>)),
    )
}

/// Publish the timetable immediately, then complete routes between live requests.
pub fn search_timetable_with_updates(
    table: &Timetable,
    railway: Option<&Railway>,
    q: &Query,
    via: &[String],
    goal: Goal,
    cancel: &AtomicBool,
    mut update: impl FnMut(Answer),
) -> Result<Answer, String> {
    run(
        table,
        railway.map(|r| r as &dyn LiveSource),
        q,
        via,
        goal,
        cancel,
        Delivery::Interactive(&mut update),
    )
}

enum Delivery<'a> {
    Once(Option<Box<dyn FnOnce(Answer) + 'a>>),
    Interactive(&'a mut dyn FnMut(Answer)),
}

fn run(
    table: &Timetable,
    railway: Option<&dyn LiveSource>,
    q: &Query,
    via: &[String],
    goal: Goal,
    cancel: &AtomicBool,
    mut delivery: Delivery<'_>,
) -> Result<Answer, String> {
    q.validate()?;
    if via.len() > crate::MAX_WAYPOINTS
        || via.iter().any(|code| code == &q.from || code == &q.to)
        || via.iter().collect::<BTreeSet<_>>().len() != via.len()
    {
        return Err("必经站须互不相同，并且不同于出发站和到达站。".into());
    }
    if let Some(code) = [&q.from, &q.to]
        .into_iter()
        .chain(via)
        .find(|code| !table.stations.contains_key(*code))
    {
        return Err(format!(
            "本地时刻表 {} 未收录车站 {code}，无法规划。",
            table.version
        ));
    }
    let started = Instant::now();
    let window = table.for_query(q)?;
    let plans = shortlist(&window, q, via, goal, cancel);
    let local_ms = started.elapsed().as_secs_f64() * 1000.;
    let local_count = plans.len();
    if !matches!(delivery, Delivery::Once(None))
        && railway.is_some()
        && local_count > 0
        && !cancel.load(Ordering::Relaxed)
    {
        let pending: Vec<_> = plans
            .iter()
            .take(MAX_PENDING)
            .map(|plan| candidate(table, &window, q, plan))
            .collect();
        let pending_count = pending.len();
        let now = Utc::now().timestamp();
        let preview = Answer {
            from_name: table.station(&q.from).name,
            to_name: table.station(&q.to).name,
            required: via.iter().map(|code| table.station(code).name).collect(),
            automatic_hubs: vec![],
            acquisition: None,
            timetable: Some(TimetableReport {
                version: table.version.clone(),
                release_tag: table.release_tag.clone(),
                first_day: table.first_day,
                last_day: table.last_day,
                groups: 0,
                requests: 0,
                failure: None,
            }),
            result: SearchResult {
                itineraries: vec![],
                pending,
                termination: Termination::SnapshotIncomplete,
                coverage: Coverage {
                    snapshot: table.version.clone(),
                    source: table.source.clone(),
                    simulated: false,
                    snapshot_observed_at: now,
                    as_of: now,
                    verified_candidates: 0,
                    pending_candidates: pending_count,
                    blocked_opportunities: pending_count,
                    pareto_certified: false,
                    weighted_certified: false,
                    approximate: true,
                },
                stats: Stats {
                    candidate_count: local_count as u64,
                    compute_ms: local_ms,
                    ..Stats::default()
                },
            },
        };
        match &mut delivery {
            Delivery::Once(send) => {
                if let Some(send) = send.take() {
                    send(preview);
                }
            }
            Delivery::Interactive(send) => send(preview),
        }
    }
    let network_started = Instant::now();
    let sent = railway.map_or(0, |r| r.requests_sent());
    let deadline = network_started + Duration::from_secs(18);
    let mut groups = BTreeMap::<Group, Sample>::new();
    let mut hits = 0;
    let mut published = 0;
    let view = SearchView {
        table,
        window: &window,
        q,
        via,
        cancel,
        local_ms,
        local_count,
        network_started,
    };
    let mut termination = Termination::SnapshotIncomplete;
    let mut failure = None;
    let budget = q.budget_requests.min(MAX_GROUPS);
    let first_bookable = crate::china_today();
    let last_bookable = crate::last_bookable_day();
    if let Some(source) = railway {
        let reserved = if plans.is_empty() {
            budget
        } else {
            let first_groups = plans[0]
                .iter()
                .map(|&r| group(&window, r))
                .collect::<BTreeSet<_>>()
                .len();
            (budget / 2).min(5).min(budget.saturating_sub(first_groups))
        };
        if reserved > 0 && !cancel.load(Ordering::Relaxed) {
            let jobs = probes(&window, q, via, &plans, cancel);
            if let Err(err) = discover(
                DiscoveryRun {
                    source,
                    q,
                    budget: reserved,
                    deadline,
                    cancel,
                    interactive: matches!(delivery, Delivery::Interactive(_)),
                    first_day: first_bookable,
                    last_day: last_bookable,
                },
                &jobs,
                &mut groups,
                &mut hits,
            ) {
                termination = live_failure(&err, cancel);
                failure = Some(err.to_string());
            }
        }
    }
    let mut seen = plans.iter().cloned().collect::<BTreeSet<_>>();
    let mut queue = VecDeque::from(plans);
    let mut checked: Vec<(Vec<Ride>, bool)> = Vec::new();
    let mut selected_trips = BTreeSet::new();
    while let Some(plan) = queue.pop_front() {
        if cancel.load(Ordering::Relaxed) {
            termination = Termination::Cancelled;
            break;
        }
        if let Some(railway) = railway {
            let new_groups = plan
                .iter()
                .map(|&ride| group(&window, ride))
                .filter(|g| !groups.contains_key(g))
                .collect::<BTreeSet<_>>();
            if new_groups
                .iter()
                .any(|g| g.0 > last_bookable || g.0 < first_bookable)
            {
                // Keep the timetable candidate pending and spend the live budget
                // on plans whose boarding dates can all be verified.
                checked.push((plan, false));
                continue;
            }
            if failure.is_none() && groups.len() + new_groups.len() > budget {
                termination = Termination::RequestBudget;
                checked.push((plan, false));
                continue;
            }
            if failure.is_none() {
                let complete_groups = groups.len();
                for &ride in &plan {
                    let g = group(&window, ride);
                    if groups.contains_key(&g) {
                        continue;
                    }
                    if matches!(delivery, Delivery::Interactive(_))
                        && let Some(sample) = railway.recent_sample(&g)
                    {
                        hits += 1;
                        groups.insert(g, sample);
                        continue;
                    }
                    // Only solve between whole plans. Coalesce consecutive cache hits
                    // and avoid solving the last graph twice.
                    if published < complete_groups
                        && let Delivery::Interactive(send) = &mut delivery
                        && !cancel.load(Ordering::Relaxed)
                    {
                        let pending = checked
                            .iter()
                            .filter(|(_, done)| !done)
                            .map(|(p, _)| p)
                            .chain(std::iter::once(&plan))
                            .chain(&queue);
                        let report = view.report(
                            groups.len(),
                            railway.requests_sent().saturating_sub(sent),
                            None,
                        );
                        if let Ok(partial) = view.answer(
                            &groups,
                            &selected_trips,
                            pending,
                            report,
                            hits,
                            Termination::SnapshotIncomplete,
                        ) && !partial.result.itineraries.is_empty()
                        {
                            send(partial);
                        }
                        published = complete_groups;
                    }
                    match railway.direct_sample(&g, deadline, cancel) {
                        Ok(sample) => {
                            groups.insert(g, sample);
                        }
                        Err(err) => {
                            termination = live_failure(&err, cancel);
                            failure = Some(err.to_string());
                            break;
                        }
                    }
                }
            }
        }
        let mut impossible = false;
        let mut known_minimum = Some(0_i64);
        let mut uncertain = false;
        let now = Utc::now().timestamp();
        for (i, &ride) in plan.iter().enumerate() {
            let Some(sample) = groups.get(&group(&window, ride)) else {
                known_minimum = None;
                uncertain = true;
                continue;
            };
            selected_trips.insert(ride.trip);
            let offerings = quotes(&window, ride, sample);
            let offerings: Vec<_> = offerings
                .into_iter()
                .filter(|o| allowed(q, &o.key.seat_class) && o.expires_at > now)
                .collect();
            let prices = offerings.iter().filter_map(|o| {
                let enough =
                    matches!(o.stock, Stock::Available(n) | Stock::AtLeast(n) if n >= q.people);
                if enough && o.price_fen.is_some() {
                    o.price_fen
                } else {
                    uncertain |= !no_stock(&o.stock, q.people);
                    None
                }
            });
            let minimum = prices.min();
            uncertain |= offerings.is_empty();
            known_minimum = known_minimum
                .zip(minimum)
                .map(|(total, p)| total + p * i64::from(q.people));
            if !offerings.is_empty() && offerings.iter().all(|o| no_stock(&o.stock, q.people)) {
                impossible = true;
                // A long ticket's stock says nothing about its shorter intervals.
                if plan.len() < usize::from(q.max_segments) {
                    let middle = (ride.board + ride.alight) / 2;
                    if middle > ride.board
                        && middle < ride.alight
                        && window.boarding[ride.trip][middle]
                        && window.alighting[ride.trip][middle]
                    {
                        let mut split = plan.clone();
                        split.splice(
                            i..=i,
                            [
                                Ride {
                                    alight: middle,
                                    ..ride
                                },
                                Ride {
                                    board: middle,
                                    ..ride
                                },
                            ],
                        );
                        if seen.insert(split.clone()) && seen.len() < local_count + 12 {
                            queue.push_back(split);
                        }
                    }
                }
            }
        }
        let within_budget =
            known_minimum.is_some_and(|p| q.max_price_fen.is_none_or(|max| p <= max));
        let known_over_budget = !uncertain
            && known_minimum
                .zip(q.max_price_fen)
                .is_some_and(|(p, max)| p > max);
        let resolved = within_budget && q.preferences.max_downgrade_minutes.is_none();
        checked.push((plan, impossible || known_over_budget || resolved));
    }
    if cancel.load(Ordering::Relaxed) {
        termination = Termination::Cancelled;
    } else if railway.is_some() && failure.is_none() && budget > 0 && groups.len() >= budget {
        termination = Termination::RequestBudget;
    }
    let requests = railway.map_or(0, |r| r.requests_sent().saturating_sub(sent));
    if railway.is_none() {
        failure = Some("仅本地时刻表，待核验余票和票价".into());
    }
    let report = view.report(groups.len(), requests, failure);
    let pending = checked.iter().filter(|(_, done)| !done).map(|(p, _)| p);
    view.answer(&groups, &selected_trips, pending, report, hits, termination)
}

struct SearchView<'a> {
    table: &'a Timetable,
    window: &'a Window,
    q: &'a Query,
    via: &'a [String],
    cancel: &'a AtomicBool,
    local_ms: f64,
    local_count: usize,
    network_started: Instant,
}

impl SearchView<'_> {
    fn report(&self, groups: usize, requests: usize, failure: Option<String>) -> TimetableReport {
        TimetableReport {
            version: self.table.version.clone(),
            release_tag: self.table.release_tag.clone(),
            first_day: self.table.first_day,
            last_day: self.table.last_day,
            groups,
            requests,
            failure,
        }
    }

    fn answer<'a>(
        &self,
        groups: &BTreeMap<Group, Sample>,
        selected_trips: &BTreeSet<usize>,
        pending: impl Iterator<Item = &'a Vec<Ride>>,
        report: TimetableReport,
        hits: usize,
        termination: Termination,
    ) -> Result<Answer, String> {
        let (table, window, q, via) = (self.table, self.window, self.q, self.via);
        let network_ms = self.network_started.elapsed().as_secs_f64() * 1000.;
        let required = [q.from.as_str(), q.to.as_str()]
            .into_iter()
            .chain(via.iter().map(String::as_str));
        let (mut snapshot, _) = assemble_observed(groups.values().cloned(), required);
        // Only restore an unobserved timetable template when its ordered endpoints
        // agree with every sampled interval. A waypoint is not certified merely
        // because it appeared in an old GTFS file.
        let safe_templates: BTreeSet<_> = selected_trips
            .iter()
            .copied()
            .filter(|&index| {
                let train = &window.trips[index];
                groups
                    .values()
                    .all(|sample| sample.agrees_with_schedule(train))
                    && via.iter().all(|stop| {
                        !train.stops.iter().any(|s| &s.station_id == stop)
                            || snapshot.trips.iter().any(|t| {
                                t.trip_id == train.trip_id
                                    && t.service_date == train.service_date
                                    && t.stops.iter().any(|s| &s.station_id == stop)
                            })
                    })
            })
            .collect();
        add_timetable_stops(&mut snapshot, window, &safe_templates);
        let mut codes: BTreeSet<_> = snapshot.stations.iter().map(|s| s.id.clone()).collect();
        for station in &mut snapshot.stations {
            if station.name == station.id && table.stations.contains_key(&station.id) {
                *station = table.station(&station.id);
            }
        }
        for trip in &snapshot.trips {
            for stop in &trip.stops {
                if codes.insert(stop.station_id.clone()) {
                    snapshot.stations.push(table.station(&stop.station_id));
                }
            }
        }
        snapshot.version = format!("GTFS {} / 12306", table.version);
        if groups.is_empty() {
            snapshot.observed_at = Utc::now().timestamp();
            snapshot.source.clone_from(&table.source);
        }
        let mut answer = crate::solve(snapshot, q, via, None, self.cancel)?;
        // A newly observed train can have a missing price or uncertain stock.
        // Keep its live pending route even when it was never in the GTFS shortlist.
        let verified: BTreeSet<_> = answer.result.itineraries.iter().map(fingerprint).collect();
        let mut unresolved = std::mem::take(&mut answer.result.pending);
        unresolved.retain(|i| !verified.contains(&fingerprint(i)));
        unresolved.truncate(MAX_PENDING);
        for itinerary in pending.map(|p| candidate(table, window, q, p)) {
            if unresolved.len() >= MAX_PENDING {
                break;
            }
            let id = fingerprint(&itinerary);
            if !verified.contains(&id) && !unresolved.iter().any(|i| fingerprint(i) == id) {
                unresolved.push(itinerary);
            }
        }
        answer.result.pending = unresolved;
        answer.result.termination = if answer.result.termination == Termination::Timeout
            && termination != Termination::Cancelled
        {
            Termination::Timeout
        } else {
            termination
        };
        let verified_candidates = answer.result.itineraries.len();
        let pending_candidates = answer.result.pending.len();
        answer.result.coverage = Coverage {
            verified_candidates,
            pending_candidates,
            blocked_opportunities: pending_candidates,
            pareto_certified: false,
            weighted_certified: false,
            approximate: true,
            ..answer.result.coverage
        };
        answer.result.stats = Stats {
            candidate_count: self.local_count as u64,
            provider_requests: report.requests,
            cache_hits: hits,
            cache_misses: groups.len() - hits,
            network_ms,
            compute_ms: answer.result.stats.compute_ms + self.local_ms,
            ..answer.result.stats
        };
        answer.timetable = Some(report);
        Ok(answer)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use railopt_core::{Station, Stop};

    #[test]
    fn live_section_number_can_complete_two_transfers_outside_gtfs_numbering() {
        let day = NaiveDate::from_ymd_opt(2026, 12, 10).unwrap();
        let minute =
            |hour, min| day.and_hms_opt(hour, min, 0).unwrap().and_utc().timestamp() / 60 - 480;
        let stations = ["IOQ", "IZQ", "NFZ", "FBZ", "OGQ", "WUZ"]
            .map(|code| Station {
                id: code.into(),
                code: code.into(),
                name: code.into(),
                city: code.into(),
                city_id: code.into(),
            })
            .to_vec();
        let train = |id: &str, number: &str, times: &[(&str, i64, i64)]| Trip {
            trip_id: id.into(),
            service_date: day,
            train_no: number.into(),
            kind: number[..1].into(),
            seats: vec!["second".into()],
            cancelled: false,
            stops: times
                .iter()
                .enumerate()
                .map(|(seq, &(station, arr_abs, dep_abs))| Stop {
                    station_id: station.into(),
                    seq,
                    arr_abs,
                    dep_abs,
                })
                .collect(),
        };
        let first = train(
            "6j000G63030D",
            "G6302",
            &[
                ("IOQ", minute(13, 35), minute(13, 35)),
                ("IZQ", minute(14, 11), minute(14, 11)),
            ],
        );
        let middle = train(
            "6c0000D59600",
            "D596",
            &[
                ("IZQ", minute(14, 34), minute(14, 34)),
                ("NFZ", minute(17, 19), minute(17, 19)),
            ],
        );
        let last = train(
            "71000D835108",
            "D8351",
            &[
                ("NFZ", minute(17, 35), minute(17, 35)),
                ("FBZ", minute(18, 26), minute(18, 26)),
            ],
        );
        let window = Window {
            trips: vec![
                train(
                    &first.trip_id,
                    "G6303",
                    &[
                        ("OGQ", minute(12, 36), minute(12, 38)),
                        ("IOQ", minute(13, 29), minute(13, 35)),
                        ("IZQ", minute(14, 11), minute(14, 11)),
                    ],
                ),
                train(
                    &middle.trip_id,
                    "D596",
                    &[
                        ("IZQ", minute(14, 34), minute(14, 34)),
                        ("WUZ", minute(16, 22), minute(16, 24)),
                        ("NFZ", minute(17, 19), minute(17, 19)),
                    ],
                ),
                last.clone(),
            ],
            boarding: Vec::new(),
            alighting: Vec::new(),
        };
        let now = Utc::now().timestamp();
        let trips = vec![first, middle, last];
        let offers = trips
            .iter()
            .zip([7450, 25000, 5250])
            .map(|(trip, price)| Offer {
                key: OfferKey {
                    trip_id: trip.trip_id.clone(),
                    service_date: day,
                    board_seq: 0,
                    alight_seq: 1,
                    seat_class: "second".into(),
                },
                stock: Stock::AtLeast(1),
                price_fen: Some(price),
                observed_at: now,
                expires_at: now + 90,
                source: "test".into(),
            })
            .collect();
        let mut snapshot = Snapshot {
            version: "test".into(),
            source: "test".into(),
            simulated: false,
            observed_at: now,
            stations,
            trips,
            offers,
            transfers: vec![],
        };
        add_timetable_stops(&mut snapshot, &window, &BTreeSet::from([0, 1, 2]));
        assert_eq!(snapshot.offers[0].key.board_seq, 1);
        assert_eq!(snapshot.offers[1].key.alight_seq, 2);

        let q = Query {
            from: "IOQ".into(),
            to: "FBZ".into(),
            depart_from: minute(7, 0),
            depart_to: minute(22, 0),
            arrive_from: minute(7, 0),
            arrive_to: minute(23, 59),
            max_transfers: 2,
            ..Query::default()
        };
        let cancel = AtomicBool::new(false);
        for via in [vec![], vec!["IZQ".into(), "WUZ".into(), "NFZ".into()]] {
            let answer = crate::solve(snapshot.clone(), &q, &via, None, &cancel).unwrap();
            let route = &answer.result.itineraries[0];
            assert_eq!(route.status, Status::Verified);
            assert_eq!(route.total_price_fen, Some(37700));
            assert_eq!(
                route
                    .legs
                    .iter()
                    .map(|l| l.train_no.as_str())
                    .collect::<Vec<_>>(),
                ["G6302", "D596", "D8351"]
            );
            assert_eq!(route.legs[1].transfer_buffer, Some(8));
            assert_eq!(route.legs[2].transfer_buffer, Some(1));
        }
    }
}

#[cfg(test)]
mod discovery_tests {
    use super::*;
    use chrono::Days;
    use railopt_core::{Station, Stop};
    use std::sync::Mutex;

    struct Mock {
        response: BTreeMap<Group, Sample>,
        called: Mutex<Vec<Group>>,
    }
    impl LiveSource for Mock {
        fn requests_sent(&self) -> usize {
            self.called.lock().unwrap().len()
        }
        fn recent_sample(&self, _: &Group) -> Option<Sample> {
            None
        }
        fn direct_sample(
            &self,
            g: &Group,
            _: Instant,
            _: &AtomicBool,
        ) -> Result<Sample, LiveError> {
            self.called.lock().unwrap().push(g.clone());
            Ok(self
                .response
                .get(g)
                .cloned()
                .unwrap_or_else(|| cap(g, None)))
        }
    }

    fn at(day: NaiveDate, minute: i64) -> i64 {
        day.and_hms_opt(0, 0, 0).unwrap().and_utc().timestamp() / 60 - 480 + minute
    }
    fn station(code: &str) -> Station {
        Station {
            id: code.into(),
            code: code.into(),
            name: code.into(),
            city: code.into(),
            city_id: code.into(),
        }
    }
    type TrainRow<'a> = (&'a str, &'a str, &'a [(&'a str, u16, u16)]);
    type CapturedRow<'a> = (&'a str, &'a str, NaiveDate, i64, i64, (u16, u16));
    fn table(day: NaiveDate, stations: &[&str], rows: &[TrainRow<'_>]) -> Timetable {
        let st: BTreeMap<_, _> = stations.iter().map(|&n| (n, n)).collect();
        let trains: Vec<_> = rows
            .iter()
            .map(|&(id, no, stops)| {
                let events: Vec<_> = stops
                    .iter()
                    .map(|&(code, a, d)| serde_json::json!([code, a, d, true, true]))
                    .collect();
                serde_json::json!({"id":id,"number":no,"service":"all","stops":events})
            })
            .collect();
        serde_json::from_value(serde_json::json!({
            "version":"20261226","publisher":"fixture","source":"fixture",
            "first_day":day,"last_day":day+Days::new(2),"skipped":0,"stations":st,
            "runs":{"all":[day,day+Days::new(1),day+Days::new(2)]},"trips":trains
        }))
        .unwrap()
    }
    fn cap(g: &Group, scheduled: Option<CapturedRow<'_>>) -> Sample {
        let now = Utc::now().timestamp();
        let mut snapshot = Snapshot {
            version: "fixture".into(),
            source: "fixture".into(),
            simulated: false,
            observed_at: now,
            stations: vec![station(&g.1), station(&g.2)],
            trips: vec![],
            offers: vec![],
            transfers: vec![],
        };
        let mut positions = BTreeMap::new();
        if let Some((id, no, origin, dep, arr, ord)) = scheduled {
            let stops = [(&g.1, dep), (&g.2, arr)]
                .into_iter()
                .enumerate()
                .map(|(seq, (code, t))| Stop {
                    station_id: code.clone(),
                    seq,
                    arr_abs: t,
                    dep_abs: t,
                })
                .collect();
            snapshot.trips.push(Trip {
                trip_id: id.into(),
                service_date: origin,
                train_no: no.into(),
                kind: no[..1].into(),
                seats: vec!["second".into()],
                cancelled: false,
                stops,
            });
            snapshot.offers.push(Offer {
                key: OfferKey {
                    trip_id: id.into(),
                    service_date: origin,
                    board_seq: 0,
                    alight_seq: 1,
                    seat_class: "second".into(),
                },
                stock: Stock::AtLeast(1),
                price_fen: Some(10000),
                observed_at: now,
                expires_at: now + 90,
                source: "fixture".into(),
            });
            positions.insert((id.into(), origin), ord);
        }
        Sample::from_observed(snapshot, positions)
    }
    fn query(
        day: NaiveDate,
        from: &str,
        to: &str,
        start: i64,
        end: i64,
        arrive: i64,
        transfers: u8,
    ) -> Query {
        Query {
            from: from.into(),
            to: to.into(),
            depart_from: at(day, start),
            depart_to: at(day, end),
            arrive_from: at(day, start),
            arrive_to: at(day, arrive),
            max_transfers: transfers,
            budget_requests: 12,
            ..Query::default()
        }
    }
    fn mock(entries: Vec<(Group, Sample)>) -> Mock {
        Mock {
            response: entries.into_iter().collect(),
            called: Mutex::default(),
        }
    }
    fn search(t: &Timetable, m: &Mock, q: &Query, via: &[String]) -> Answer {
        run(
            t,
            Some(m),
            q,
            via,
            Goal::Fastest,
            &AtomicBool::new(false),
            Delivery::Once(None),
        )
        .unwrap()
    }

    #[test]
    fn absent_nanjing_extension_discovered_as_one_overnight_train() {
        let day = crate::china_today();
        let t = table(
            day,
            &["XJA", "AOH", "NKH"],
            &[(
                "6x0000G90010",
                "G900",
                &[("XJA", 1200, 1200), ("AOH", 1858, 1858)],
            )],
        );
        let g = (day, "XJA".into(), "NKH".into());
        let m = mock(vec![(
            g.clone(),
            cap(
                &g,
                Some((
                    "6x0000G90010",
                    "G900",
                    day,
                    at(day, 1200),
                    at(day, 1932),
                    (1, 9),
                )),
            ),
        )]);
        let q = query(day, "XJA", "NKH", 1195, 1205, 1980, 0);
        let answer = search(&t, &m, &q, &[]);
        let route = &answer.result.itineraries[0];
        assert_eq!(route.legs.len(), 1);
        assert_eq!(route.legs[0].key.service_date, day);
        assert_eq!(route.legs[0].key.trip_id, "6x0000G90010");
        assert_eq!(route.objectives[0], 732);
        assert_eq!(route.objectives[2], 0);
        assert_eq!(m.called.lock().unwrap().as_slice(), &[g]);
        let next = day + Days::new(1);
        let b = (next, "AOH".into(), "NKH".into());
        let m = mock(vec![(
            b.clone(),
            cap(
                &b,
                Some((
                    "6x0000G90010",
                    "G900",
                    day,
                    at(day, 1862),
                    at(day, 1932),
                    (7, 9),
                )),
            ),
        )]);
        let answer = search(&t, &m, &query(next, "AOH", "NKH", 421, 423, 510, 0), &[]);
        assert_eq!(answer.result.itineraries[0].legs[0].key.service_date, day);
        assert_eq!(answer.result.itineraries[0].objectives[0], 70);
        assert_eq!(m.called.lock().unwrap().as_slice(), &[b]);
    }

    #[test]
    fn newly_observed_route_with_unknown_fare_is_retained_as_pending() {
        let day = crate::china_today();
        let t = table(
            day,
            &["XJA", "AOH", "NKH"],
            &[(
                "6x0000G90010",
                "G900",
                &[("XJA", 1200, 1200), ("AOH", 1858, 1858)],
            )],
        );
        let group = (day, "XJA".into(), "NKH".into());
        let mut sample = cap(
            &group,
            Some((
                "6x0000G90010",
                "G900",
                day,
                at(day, 1200),
                at(day, 1932),
                (1, 9),
            )),
        );
        sample.snapshot.offers[0].price_fen = None;
        let m = mock(vec![(group, sample)]);
        let answer = search(&t, &m, &query(day, "XJA", "NKH", 1195, 1205, 1980, 0), &[]);
        assert!(answer.result.itineraries.is_empty());
        assert_eq!(answer.result.pending[0].legs[0].train_no, "G900");
        assert_eq!(answer.result.pending[0].total_price_fen, None);
    }

    #[test]
    fn missing_middle_edge_is_probed_without_a_complete_local_candidate() {
        let day = crate::china_today();
        for last_dep in [1055u16, 1053] {
            let t = table(
                day,
                &["IOQ", "IZQ", "NFZ", "FBZ"],
                &[
                    ("first", "T6363", &[("IOQ", 816, 816), ("IZQ", 847, 847)]),
                    (
                        "last",
                        "K8353",
                        &[("NFZ", last_dep, last_dep), ("FBZ", 1106, 1106)],
                    ),
                ],
            );
            let a = (day, "IOQ".into(), "IZQ".into());
            let b = (day, "IZQ".into(), "NFZ".into());
            let c = (day, "NFZ".into(), "FBZ".into());
            let m = mock(vec![
                (
                    a.clone(),
                    cap(
                        &a,
                        Some(("first", "T6362", day, at(day, 816), at(day, 847), (2, 4))),
                    ),
                ),
                (
                    b.clone(),
                    cap(
                        &b,
                        Some(("middle", "K596", day, at(day, 874), at(day, 1039), (1, 8))),
                    ),
                ),
                (
                    c.clone(),
                    cap(
                        &c,
                        Some((
                            "last",
                            "K8353",
                            day,
                            at(day, i64::from(last_dep)),
                            at(day, 1106),
                            (1, 2),
                        )),
                    ),
                ),
            ]);
            let q = query(day, "IOQ", "FBZ", 800, 900, 1200, 2);
            let w = t.for_query(&q).unwrap();
            assert!(shortlist(&w, &q, &[], Goal::Fastest, &AtomicBool::new(false)).is_empty());
            let answer = search(&t, &m, &q, &[]);
            assert!(m.called.lock().unwrap().contains(&b));
            if last_dep == 1055 {
                let route = answer.result.itineraries.first().unwrap();
                assert_eq!(
                    route
                        .legs
                        .iter()
                        .map(|l| l.train_no.as_str())
                        .collect::<Vec<_>>(),
                    ["T6362", "K596", "K8353"]
                );
                assert_eq!(route.legs[1].transfer_buffer, Some(12));
                assert_eq!(route.legs[2].transfer_buffer, Some(1));
            } else {
                assert!(answer.result.itineraries.is_empty());
            }
        }
    }

    #[test]
    fn existing_direct_candidate_does_not_hide_a_faster_missing_bridge() {
        let day = crate::china_today();
        let t = table(
            day,
            &["IOQ", "IZQ", "NFZ", "FBZ"],
            &[
                ("first", "T6363", &[("IOQ", 816, 816), ("IZQ", 847, 847)]),
                ("last", "K8353", &[("NFZ", 1055, 1055), ("FBZ", 1106, 1106)]),
                ("slow", "K1", &[("IOQ", 816, 816), ("FBZ", 1199, 1199)]),
            ],
        );
        let d = (day, "IOQ".into(), "FBZ".into());
        let a = (day, "IOQ".into(), "IZQ".into());
        let b = (day, "IZQ".into(), "NFZ".into());
        let c = (day, "NFZ".into(), "FBZ".into());
        let m = mock(vec![
            (
                d.clone(),
                cap(
                    &d,
                    Some(("slow", "K1", day, at(day, 816), at(day, 1199), (1, 2))),
                ),
            ),
            (
                a.clone(),
                cap(
                    &a,
                    Some(("first", "T6362", day, at(day, 816), at(day, 847), (2, 4))),
                ),
            ),
            (
                b.clone(),
                cap(
                    &b,
                    Some(("middle", "K596", day, at(day, 874), at(day, 1039), (1, 8))),
                ),
            ),
            (
                c.clone(),
                cap(
                    &c,
                    Some(("last", "K8353", day, at(day, 1055), at(day, 1106), (1, 2))),
                ),
            ),
        ]);
        let q = query(day, "IOQ", "FBZ", 800, 900, 1200, 2);
        let answer = search(&t, &m, &q, &[]);
        assert!(
            answer
                .result
                .itineraries
                .iter()
                .any(|r| r.legs.len() == 3 && r.objectives[0] == 290)
        );
        assert!(m.called.lock().unwrap().len() <= MAX_GROUPS);
        let mut q = q;
        q.budget_requests = 1;
        let m = mock(vec![]);
        let answer = search(&t, &m, &q, &[]);
        assert!(m.called.lock().unwrap().len() <= 1);
        assert!(!answer.result.coverage.pareto_certified);
    }

    #[test]
    fn old_humen_stop_is_not_certified_by_through_ticket() {
        let day = crate::china_today();
        let t = table(
            day,
            &["XJA", "HMQ", "WHN"],
            &[(
                "G388",
                "G388",
                &[("XJA", 446, 446), ("HMQ", 488, 490), ("WHN", 728, 728)],
            )],
        );
        let direct = (day, "XJA".into(), "WHN".into());
        let m = mock(vec![(
            direct.clone(),
            cap(
                &direct,
                Some(("G388", "G388", day, at(day, 446), at(day, 728), (1, 2))),
            ),
        )]);
        let q = query(day, "XJA", "WHN", 430, 470, 800, 1);
        assert_eq!(search(&t, &m, &q, &[]).result.itineraries[0].legs.len(), 1);
        assert!(
            search(&t, &m, &q, &["HMQ".into()])
                .result
                .itineraries
                .is_empty()
        );
        let q = query(day, "XJA", "HMQ", 430, 470, 600, 0);
        assert!(search(&t, &m, &q, &[]).result.itineraries.is_empty());
    }
}
