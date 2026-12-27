//! Bounded single-leg discovery when the community timetable is incomplete.
//! Local reachability supplies candidates; never use the ticket site's through
//! itinerary recommendations as an upper bound on the route search.
use crate::timetable::Ride;
use chrono::{Days, NaiveDate};
use railopt_core::{Minute, Query};
use railopt_data::gtfs::Window;
use std::{
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet},
    sync::atomic::{AtomicBool, Ordering},
};

pub(crate) type Group = (NaiveDate, String, String);
const FRONTIER_WIDTH: usize = 12;
const MAX_BRIDGES: usize = 36;

pub(crate) fn booking_day(t: Minute) -> NaiveDate {
    chrono::DateTime::from_timestamp((t + 480) * 60, 0)
        .expect("validated time")
        .date_naive()
}

pub(crate) fn group(window: &Window, ride: Ride) -> Group {
    let trip = &window.trips[ride.trip];
    let board = &trip.stops[ride.board];
    (
        booking_day(board.dep_abs),
        board.station_id.clone(),
        trip.stops[ride.alight].station_id.clone(),
    )
}

#[derive(Clone, Debug)]
struct Partial {
    time: Minute,
    rides: Vec<Ride>,
}

type Front = BTreeMap<String, Partial>;

fn better(candidate: Minute, old: Minute, reverse: bool) -> bool {
    if reverse {
        candidate > old
    } else {
        candidate < old
    }
}

// Scan actual, dated train events; keep one earliest arrival (or latest
// departure) per station and number of boarded trains. The two directions
// deliberately do not consult geographic distance.
fn reach(
    window: &Window,
    q: &Query,
    reverse: bool,
    rounds: usize,
    cancel: &AtomicBool,
) -> Vec<Front> {
    let (endpoint, time) = if reverse {
        (&q.to, q.arrive_to)
    } else {
        (&q.from, q.depart_from)
    };
    let mut layers = vec![BTreeMap::from([(
        endpoint.clone(),
        Partial {
            time,
            rides: vec![],
        },
    )])];
    for round in 0..rounds {
        let prior = layers.last().unwrap();
        let mut next = Front::new();
        for (i, trip) in window.trips.iter().enumerate() {
            if i % 128 == 0 && cancel.load(Ordering::Relaxed) {
                return layers;
            }
            let mut boarding: Option<(usize, &Partial)> = None;
            for j in 0..trip.stops.len() {
                let seq = if reverse { trip.stops.len() - 1 - j } else { j };
                let stop = &trip.stops[seq];
                let (exit, report_time) = if reverse {
                    (window.boarding[i][seq], stop.dep_abs)
                } else {
                    (window.alighting[i][seq], stop.arr_abs)
                };
                if exit
                    && report_time >= q.depart_from
                    && report_time <= q.arrive_to
                    && let Some((enter, previous)) = boarding
                    && next
                        .get(&stop.station_id)
                        .is_none_or(|p| better(report_time, p.time, reverse))
                {
                    let ride = if reverse {
                        Ride {
                            trip: i,
                            board: seq,
                            alight: enter,
                        }
                    } else {
                        Ride {
                            trip: i,
                            board: enter,
                            alight: seq,
                        }
                    };
                    let mut rides = previous.rides.clone();
                    if reverse {
                        rides.insert(0, ride);
                    } else {
                        rides.push(ride);
                    }
                    next.insert(
                        stop.station_id.clone(),
                        Partial {
                            time: report_time,
                            rides,
                        },
                    );
                }
                let (can_enter, event) = if reverse {
                    (window.alighting[i][seq], stop.arr_abs)
                } else {
                    (window.boarding[i][seq], stop.dep_abs)
                };
                if boarding.is_some() || !can_enter || event < q.depart_from || event > q.arrive_to
                {
                    continue;
                }
                if let Some(p) = prior.get(&stop.station_id) {
                    let transfer = if round == 0 { 0 } else { q.min_transfer };
                    if p.rides.iter().any(|r| r.trip == i) {
                        continue;
                    }
                    let feasible = if reverse {
                        event + transfer <= p.time && (round != 0 || event >= q.arrive_from)
                    } else {
                        event >= p.time + transfer && (round != 0 || event <= q.depart_to)
                    };
                    if feasible {
                        boarding = Some((seq, p));
                    }
                }
            }
        }
        if next.is_empty() {
            break;
        }
        layers.push(next);
    }
    layers
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Probe {
    pub bridge: Group,
    pub support: Vec<Group>,
    pub earliest: Minute,
    pub latest: Minute,
}

fn days(start: Minute, end: Minute) -> impl Iterator<Item = NaiveDate> {
    let first = booking_day(start);
    let last = booking_day(end.max(start));
    (0..=7)
        .filter_map(move |n| first.checked_add_days(Days::new(n)))
        .take_while(move |d| *d <= last)
}

fn top<'a>(
    layer: &'a Front,
    degrees: &BTreeMap<&str, usize>,
    reverse: bool,
) -> Vec<(&'a String, &'a Partial)> {
    let mut ranked: Vec<_> = layer.iter().collect();
    ranked.sort_by_key(|(station, p)| {
        (
            Reverse(degrees.get(station.as_str()).copied().unwrap_or(0)),
            if reverse { -p.time } else { p.time },
            *station,
        )
    });
    ranked.truncate(FRONTIER_WIDTH);
    ranked
}

pub(crate) fn probes(
    window: &Window,
    q: &Query,
    via: &[String],
    local: &[Vec<Ride>],
    cancel: &AtomicBool,
) -> Vec<Probe> {
    let mut jobs = Vec::new();
    let mut seen = BTreeSet::new();
    let mut add = |probe: Probe| {
        if seen.insert((probe.bridge.clone(), probe.support.clone())) {
            jobs.push(probe);
        }
    };
    let max_rides = (usize::from(q.max_transfers) + 1).min(usize::from(q.max_segments));

    // Mandatory waypoints on a through train need independently observed stop
    // evidence; a stale through ticket alone must not certify a pass-through.
    for plan in local.iter().take(4) {
        for &ride in plan {
            let trip = &window.trips[ride.trip];
            for seq in ride.board + 1..ride.alight {
                if via.contains(&trip.stops[seq].station_id) && window.alighting[ride.trip][seq] {
                    add(Probe {
                        bridge: group(
                            window,
                            Ride {
                                alight: seq,
                                ..ride
                            },
                        ),
                        support: vec![],
                        earliest: trip.stops[ride.board].dep_abs,
                        latest: trip.stops[seq].arr_abs,
                    });
                }
            }
        }
    }
    // Query the requested OD independently of whether a local plan exists.
    for day in days(q.depart_from, q.depart_to.min(q.arrive_to)) {
        add(Probe {
            bridge: (day, q.from.clone(), q.to.clone()),
            support: vec![],
            earliest: q.depart_from,
            latest: q.arrive_to,
        });
    }
    if max_rides <= 1 || cancel.load(Ordering::Relaxed) {
        return jobs;
    }

    // Keep this pass bounded in both CPU and network fan-out. Longer itineraries
    // can still have up to six local rides around the missing leg.
    let rounds = (max_rides - 1).min(3);
    let forward = reach(window, q, false, rounds, cancel);
    let backward = reach(window, q, true, rounds, cancel);
    let mut degrees = BTreeMap::new();
    for trip in &window.trips {
        for stop in &trip.stops {
            *degrees.entry(stop.station_id.as_str()).or_insert(0usize) += 1;
        }
    }
    let local_groups: BTreeSet<_> = local.iter().flatten().map(|&r| group(window, r)).collect();
    // Round-robin two-sided, missing-first and missing-last bridges, rather
    // than letting popular stations in one category use the whole budget.
    let mut categories = [Vec::new(), Vec::new(), Vec::new()];
    for (f, layer) in forward.iter().enumerate() {
        for (b, other) in backward.iter().enumerate() {
            if f + b == 0 || f + b + 1 > max_rides {
                continue;
            }
            for (a, prefix) in top(layer, &degrees, false) {
                for (z, suffix) in top(other, &degrees, true) {
                    if a == z || a == &q.to || z == &q.from {
                        continue;
                    }
                    let earliest = prefix.time + if f == 0 { 0 } else { q.min_transfer };
                    let latest = suffix.time - if b == 0 { 0 } else { q.min_transfer };
                    if earliest >= latest {
                        continue;
                    }
                    let last_board = if f == 0 {
                        latest.min(q.depart_to)
                    } else {
                        latest
                    };
                    if earliest > last_board {
                        continue;
                    }
                    let support = prefix
                        .rides
                        .iter()
                        .chain(&suffix.rides)
                        .map(|&r| group(window, r))
                        .collect::<Vec<_>>();
                    for (offset, day) in days(earliest, last_board).enumerate() {
                        let bridge = (day, a.clone(), z.clone());
                        if local_groups.contains(&bridge) || support.contains(&bridge) {
                            continue;
                        }
                        let category = if f > 0 && b > 0 {
                            0
                        } else if f == 0 {
                            1
                        } else {
                            2
                        };
                        // Fewer supporting groups and a tight feasible temporal
                        // interval are evidence-based priorities, never a proof of optimality.
                        let rank = (
                            offset,
                            support.len(),
                            latest - earliest,
                            Reverse(
                                degrees.get(a.as_str()).copied().unwrap_or(0)
                                    + degrees.get(z.as_str()).copied().unwrap_or(0),
                            ),
                        );
                        categories[category].push((
                            rank,
                            Probe {
                                bridge,
                                support: support.clone(),
                                earliest,
                                latest,
                            },
                        ));
                    }
                }
            }
        }
    }
    for bucket in &mut categories {
        bucket.sort_by_key(|(rank, _)| *rank);
    }
    for i in 0..MAX_BRIDGES / 3 {
        for bucket in &categories {
            if let Some((_, probe)) = bucket.get(i) {
                add(probe.clone());
            }
        }
    }
    jobs
}
