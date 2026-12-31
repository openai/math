module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEGap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondReadyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthBarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCommon
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitCenters
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Fits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.RimAt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWindEpoch

/-!
# Certifying the nominal installation: exact geometry

First of three implementation files:
* here: exact geometry, internal to a single installation;
* `Descends`: limit geometry and lens descents;
* `AtlasAPI`: finish the atlas of the nominal rays.

Here we work in a `Scene`: an internal nominal configuration with
some fixed bounds satisfied. We have `Ev` this happens with some fixed
ordinary constants (`scenes`).

* All knots lie in the district, hence below the inner horizon;
  every cast is admitted (or printing), and the printing casts do
  visit the axis. For stems and probes the cone and briefness
  statements from `Tube` first apply at echo zero. Then translate;
  the same period translates both exact hits and briefness.
* Exit through a work level takes place exactly once: even the
  wide ray continued arbitrarily cannot reenter a closed level.
  At radial equality departure is strict to first order. In the past
  the horizon barrier keeps the ray strictly inside the work level.
* For FIR clearance use the algebraic Shallow test: for nonprinters,
  by Run at small gaps. For printers, on their whole Has-domain
  (which is short), use secant to print time instead. The separating
  patch margin here is the same for all installed stations: source
  alignment and rates exactly coincide with the limiting ones.
* Links are two flights meeting at the inter-leg cut; both half-links
  stay in the district. No uniformity in the number of links needed.

The remaining Atlas assertions (including uniformity of margins)
are by compactness in the sequel.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Linework

set_option autoImplicit false
open scoped Accelerate
open Filter Topology Set

open scoped Price Tactic.Generic
open Ep Ray Passage Shop
open Cyl hiding radial

class Supply [Epoch] : Prop extends Material, Source.Config.Ready cfg where
  print : ∃ C : ℝ, 0 < C ∧ Ev (InkGood C)
  rims : Rims
  good : Ev station.Good
  fixed : flatStation.Good
  echo : Ev (station.L = Δ)
  limit : Station.Cvg station flatStation
  slots : Ev (station.slots = flatStation.slots)
  rates : Ev (station.v = Ep.rates)
  patch : flatStation.SafePatch design ampSensor readPatch
  zoom (i : ℋ ℤ) : Wedge.Zoom.FollowsZoom station.wideZoom (mark i) flatStation.wideZoom

lemma stock : Usually Supply := by
  generic[16] ep =>
    exact {
      toMaterial := demand% Material.usually
      toReady := demand% ready
      print := demand% ink_good
      rims := demand% rims
      good := demand% station_good
      fixed := demand% flatStation_good
      echo := demand% station_period
      limit := demand% station_cvg
      slots := demand% station_slots
      rates := demand% station_rates
      patch := demand% flatStation_safePatch
      zoom := demand% station_wideZoom
    }

variable [Epoch]

/-- Regular both inside and outside the physical tube. -/
structure Solid (S : Station cfg) : Prop where
  ok : S.Good
  period : S.L = Δ
  room : S.Roomy design

section
variable [cfg.Ready]

lemma many : 100 ≤ cfg.M :=
  (by norm_num : 100 ≤ 10^20).trans Source.Config.Ready.large

namespace Solid
variable {S : Station cfg} (h : Solid S)
include h

lemma strong : Cyl.Good (↑(3 : ℕ)) S.G :=
  h.ok.geo.good.of_le (by have := many; norm_cast; omega)

lemma good : Cyl.Good 3 S.wide :=
  CoreModel.wide_good h.strong h.ok.pos h.ok.geo.periodic

lemma eq (s : Side) : EqOn (S.wide s) (S.G s) (Cyl.tube 1) :=
  CoreModel.wide_eq h.strong h.ok.pos h.ok.geo.periodic s

lemma per (s : Side) (i : ℤ) : Periodic (S.wide s) (mark i) :=
  ((h.period ▸ CoreModel.wide_periodic h.strong h.ok.pos h.ok.geo.periodic s) :
    Periodic _ Δ).int_mul _

omit [cfg.Ready] in
lemma hper (s : Side) (i : ℤ) : Periodic (S.H s) (mark i) :=
  ((h.period ▸ h.ok.geo.horPeriodic s) : Periodic _ Δ).int_mul _

lemma reg (s : Side) : ∃ C, Regular (S.wide s) C :=
  CoreModel.wide_regular h.strong h.ok.pos h.ok.geo.periodic (by decide) s

lemma hor (s : Side) : IsHorizon 2 s (S.wide s) univ (S.H s) := by
  have d := (h.ok.geo.horizon s).of_le (j := 2) (by have := many; norm_cast; omega)
  exact d.change_metric fun _ _ hg => h.eq s (d.tube_of_gap hg.le)

lemma range (s : Side) (x) : S.H s x ∈ Ioo 0.24 0.26 :=
  (h.hor s).range _ trivial

end Solid
end

section
variable [Supply]

lemma solid : Ev (Solid station) := by
  evt [Supply.good, Supply.echo, Material.room] with h e g
  exact ⟨h, e, g⟩

lemma fixed : Solid flatStation := ⟨Supply.fixed, Material.period, Material.flat⟩
end

/-- A complete time-line (on just one side). -/
structure Track (G : GField) (p : ℝ → Phase 3) : Prop where
  ne (t : ℝ) : (p t).2 ≠ 0
  eq (a t : ℝ) : flow G 0 a t (p a) = p t

omit [Epoch] in
lemma trackFlow {G : GField} {z : Phase 3} {C : ℝ}
    (r : Regular G C) (u : ℝ) (hz : z.2 ≠ 0) :
    Track G (fun t => flow G 0 u t z) where
  ne _ := freq_pos.mp (r.flows _ _ hz).freq_pos
  eq _ _ := (r.flows _ _ hz).flow_change (r.flows _ _ hz)

namespace Solid
variable [cfg.Ready] {S : Station cfg} (h : Solid S)
  {u : ℝ} {z : Phase 3}
include h

lemma ne (he : Exits S.wide u z) : z.2 ≠ 0 := by
  have p := he.freq_pos h.good (show Cyl.Window _ .inner u u z from he.lt.le)
  simpa [through] using freq_pos.mp p

lemma track (he : Exits S.wide u z) (s : Side) :
    Track (S.wide s) (fun t => through S.wide s u t z) := by
  obtain ⟨_, r⟩ := h.reg s
  cases s
  · exact trackFlow r _ (h.ne he)
  · refine trackFlow r _ ?_
    have p := he.freq_pos h.good (show Cyl.Window _ .outer u _ z from le_rfl)
    simpa [through] using freq_pos.mp p
end Solid

/-! ## Field data and speeds -/

structure Pins where
  rim : ℝ
  seat : ℝ
  ink : ℝ
  speed : Side → ℝ
  sep : ℝ

structure Pace (G : GField) (c : ℝ) : Prop where
  lip {p} (h : Track G p) (t r : ℝ) :
    dist (dir (p t)) (dir (p r)) ≤ c * dist t r
  loc {p} (h : Track G p) (t r : ℝ) :
    dist (event t (p t)) (event r (p r)) ≤ c * dist t r

/-- The internal geometry and bounds we take into the pointwise
arguments. We keep `Supply` available throughout that API (e.g., for
periodicity and other non-`Cur` data). -/
structure Scene [Supply] [Cur] (p : Pins) : Prop extends Solid station where
  slots : station.slots = flatStation.slots
  rates : station.v = Ep.rates
  wf : board.WF
  short (l : Lens) : l.Ok → l.leg.Short stationI district maxSpan
  remain (l : Lens) : l.Ok → 0 < l.remaining
  tied : ∀ x, board.IsWire x → Tied x (Ep.wire x)
  rim : RimAt p.rim
  seats : SeatSpecs p.seat
  seat_pos : 0 < p.seat
  ink : InkGood p.ink
  ink_pos : 0 < p.ink
  size : cluster ≤ design.gateRadius
  pace (s) : Pace (station.wide s) (p.speed s)
  sep : ∀ x ∈ readPatch, ∀ y, flatStation.Shallow design y →
    Near flatStation.zoom design y → p.sep ≤ dist x y
  sep_pos : 0 < p.sep

variable [Supply]

lemma pace (s : Side) : ∃ c : ℝ, Ev (Pace (station.wide s) c) := by
  obtain ⟨c, hc⟩ := StationBounds.wide_regular s
  obtain ⟨b, -, f⟩ := flow_bounds 3 c
  refine ⟨max 1 b, ?_⟩
  evt [hc] with r
  have lip (p) (h : Track (station.wide s) p) (t a : ℝ) :
      dist (dir (p t)) (dir (p a)) ≤ max 1 b * dist t a := by
    have g := (f _ a t (p a) (r.flows _ _ (h.ne _)) (fun _ _ => (r _).2)).2
    rw [h.eq, logDist, ← Real.dist_eq t a] at g
    exact le_trans (le_trans (le_add_of_nonneg_right (abs_nonneg _)) g)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  refine ⟨fun hp => lip _ hp, fun hp t a => ?_⟩
  have d := lip _ hp t a
  rw [Prod.dist_eq] at d
  rw [event, event, dist_eq_norm, ← X.cons_sub, X.norm_cons, ← dist_eq_norm, ← dist_eq_norm]
  exact max_le (le_mul_of_one_le_left dist_nonneg (le_max_left _ _)) ((le_max_left _ _).trans d)

lemma scenes : ∃ p : Pins, Ev (Scene p) := by
  obtain ⟨r, rim⟩ := Supply.rims.point
  obtain ⟨s, hs, seat⟩ := Seated.specs
  obtain ⟨i, hi, ink⟩ := Supply.print
  choose c speed using pace
  obtain ⟨d, hd, sep⟩ := Supply.patch.away
  refine ⟨⟨r, s, i, c, d⟩, ?_⟩
  have frames : Ev (∀ l : Lens, l.Ok → l.leg.Short stationI district maxSpan ∧
      0 < l.remaining) :=
    Ev.forall_imp.mpr fun _ h => (Lit.placed h).short.and (Lit.remaining h)
  have ropes : Ev (∀ p, board.IsWire p → Tied p (wire p)) :=
    Ev.forall_imp.mpr fun _ h => tied (Cable.final_draft h)
  have tiny : Ev (cluster ≤ design.gateRadius) :=
    cluster_cv.ev (ge_mem_nhds fixed.room.wide.radius)
  evt [solid, Supply.slots, Supply.rates, Designed.board_wf, frames, ropes, rim, seat, ink, tiny,
    speed .inner, speed .outer] with base slots rates wf pl tied rim seat ink size inn out
  exact ⟨base, slots, rates, wf, fun l h => (pl l h).1, fun l h => (pl l h).2, tied,
    rim, seat, hs, ink, hi, size, fun x => by cases x; exact inn; exact out, sep, hd⟩

def pins := scenes.choose

lemma field : Ev (Scene pins) := scenes.choose_spec

lemma pins_sep : 0 < pins.sep := Ev.const_iff.mp (field.mono fun s => s.sep_pos)

/-! ## District cones at knots -/

omit [Supply] in
lemma normalize {c : X 4 → Set (X 3)} (cones : district.Cones c) {x : X 4}
    (hx : x ∈ district.region) {z : Phase 3} (hz : z.2 ∈ c x) :
    z.2 ≠ 0 ∧ freq (dir z) = 1 ∧ design.Cone c x (dir z).2 := by
  have ne : z.2 ≠ 0 := fun e => cones.ne x hx (e ▸ hz)
  exact ⟨ne, freq_dir ne,
    subset_closure ⟨hx, cones.smul hx hz (inv_pos.mpr (freq_pos.mpr ne))⟩⟩

section
omit [Supply]
variable {G : GField} {l : StableAttractors.Leg} (s : l.Short G district maxSpan)
  (d : district.Ok G)
include d s

abbrev mast (l : StableAttractors.Leg) (G : GField) : Phase 3 :=
  (X.tail (l.event G), l.ruling G)

lemma rule_base : (mast l G).2 ≠ 0 ∧ freq (dir (mast l G)) = 1 ∧
    design.Rule (l.event G) (dir (mast l G)).2 :=
  normalize d.rulings (bend_region s) s.ruling

lemma sweep_base {θ} (ht : θ ∈ Icc 0 1) :
    (l.sweep G θ).2 ≠ 0 ∧ freq (dir (l.sweep G θ)) = 1 ∧
    design.Guide (l.event G) (dir (l.sweep G θ)).2 := by
  have f := s.corridor (u := l.t)
    ⟨⟨s.lt₁.le, s.lt₂.le⟩, ht, by simp, by simp⟩
  rw [StableAttractors.Leg.pose, flow_self] at f
  exact normalize d.corridor (bend_region s) f
end

omit [Epoch] [Supply] in
lemma event_mast (l : StableAttractors.Leg) (G : GField) :
    event l.t (dir (mast l G)) = l.event G :=
  X.cons_tail (l.event G)

namespace Scene
variable [Cur] {m : Pins} (h : Scene m)
include h

lemma nearby {a} (ha : a ∈ board.gates) :
    dist (seat a).x design.site ≤ design.gateRadius :=
  site_eq ▸ (h.seats.near ha).trans h.size

lemma region {k : Knot} (hk : k.Ok) : k.pt ∈ district.region := by
  cases k with
  | gate a j =>
    rw [Knot.pt, h.seats.gate_pt hk]
    exact (district_period j).region _ |>.mpr (h.room.wide.site _ (h.nearby hk))
  | bend l => exact bend_region (h.short l hk)

lemma knot_gap {k : Knot} (hk : k.Ok) : gap (station.H .inner) k.pt < 0 :=
  (h.room.wide.region _ (subset_closure (h.region hk))).2.1

lemma unit {c : Cast} (hc : c.Ok) : freq c.z = 1 := by
  cases c with
  | stem => exact (h.seats.carrier hc).1
  | probe => exact (h.seats.probe hc.1).1
  | fan => exact (sweep_base (h.short _ hc.1) h.room.wide.ok hc.2).2.1
  | rule => exact (rule_base (h.short _ hc) h.room.wide.ok).2.1

lemma rule {l : Lens} (hl : l.Ok) : design.Rule l.pt l.z.2 :=
  (rule_base (h.short _ hl) h.room.wide.ok).2.2

end Scene

section
omit [Supply]
variable [Cur]

lemma gate_ok {p : Port} (hp : board.HasPort p) : p.gate ∈ board.gates :=
  hp.elim And.left And.left

lemma stump {c : Cast} (hc : c.Ok) : c.knot.Ok := by
  cases c
  · exact gate_ok hc
  · exact hc.1
  · exact hc.1
  · exact hc

lemma launch (c : Cast) : event c.u c.z = c.knot.pt := by
  cases c
  · rfl
  · rfl
  · rfl
  · exact event_mast _ _

lemma basept (c : Cast) : c.pt c.u = c.knot.pt := by
  rw [Cast.pt, Cast.pose, flow_self, launch]

lemma ruling_launch (l : Lens) : event l.t l.z = l.pt :=
  launch (Cast.rule l)

end

namespace Scene
variable [Cur] {m : Pins} (h : Scene m)
include h

lemma exits {c : Cast} (hc : c.Ok) :
    Exits station.wide c.u c.z ∧ c.finish ≤ c.u + design.B :=
  h.room.wide.exits c.u c.z
    (by rw [launch]; exact subset_closure (h.region (stump hc))) (h.unit hc)

lemma shift_axis (j t) :
    station.orbit.ray (t + mark j) = station.orbit.ray t + X.cons (mark j) 0 := by
  rw [mark, ← h.period]
  exact h.ok.solves.charts.ray_shift _ _

lemma shift_psi (j : ℤ) (t x) :
    X.tail (station.wideZoom.unchart (X.cons (t+mark j) x)) =
    X.tail (station.wideZoom.unchart (X.cons t x)) := by
  change X.tail (station.orbit.psi _) = X.tail (station.orbit.psi _)
  have e : mark j = j * station.orbit.L := by rw [mark, ← h.period]; rfl
  rw [show X.cons (t+mark j) x = X.cons t x + X.cons (mark j) 0 by
      rw [← X.cons_add, add_zero],
    e, h.ok.solves.charts.psi_shift, X.tail_add, X.tail_cons, add_zero]

lemma shift_flow (j : ℤ) (u t : ℝ) :
    flow stationI 0 (u + mark j) (t + mark j) = flow stationI 0 u t :=
  (h.per _ j).flow _ _

omit h [Epoch] [Supply] [Cur] in
lemma gap_cons {H : Horizon} {d : ℝ} (p : Periodic H d) (t : ℝ) (z) :
    gap H (event (t+d) z) = gap H (event t z) := by
  rw [gap, gap, event, event, p.cons, rad, rad, X.tail_cons, X.tail_cons]

lemma shift_brief {u z} (j) (e : Exits station.wide u z)
    (g : Brief station.wide (station.H .inner) design u z) :
    Brief station.wide (station.H .inner) design (u + mark j) z := by
  intro t
  obtain ⟨t, rfl⟩ := (Equiv.addRight (mark j)).surjective t
  simp only [Equiv.coe_addRight]
  rw [Ride.end_shift ⟨e, h.good⟩ (h.per _ j), h.shift_flow, gap_cons (h.hper _ j),
      add_le_add_iff_right, add_right_comm u, add_lt_add_iff_right]
  exact g t

lemma pos_shift (u z t j) :
    inkPos station.wideZoom (u+mark j) z (t+mark j) =
    inkPos station.wideZoom u z t := by
  have f : flow station.wideZoom.g 0 (u + mark j) (t + mark j) =
      flow station.wideZoom.g 0 u t := h.shift_flow _ _ _
  rw [inkPos, inkPos, f, event, h.shift_psi]
  rfl

lemma shift_ink {u z} (j) (g : Ink station.wideZoom design u z) :
    Ink station.wideZoom design (u+mark j) z where
  near t := by
    obtain ⟨t, rfl⟩ := (Equiv.addRight (mark j)).surjective t
    simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub]
    intro a
    change dist (event (t+mark j) (flow stationI _ _ _ _)) (station.orbit.ray (t+mark j)) < _
    have E (w : Phase 3) : event (t+mark j) w = event t w + X.cons (mark j) 0 := by
      rw [event, event, ← X.cons_add, add_zero]
    rw [h.shift_axis, h.shift_flow, E, dist_add_right]
    exact g.near t a
  secant s t := by
    obtain ⟨s, rfl⟩ := (Equiv.addRight (mark j)).surjective s
    obtain ⟨t, rfl⟩ := (Equiv.addRight (mark j)).surjective t
    simpa only [Equiv.coe_addRight, h.pos_shift, add_le_add_iff_right, add_sub_add_right_eq_sub]
      using g.secant s t

/-! ## Launches -/

abbrev BriefAt := Brief station.wide (station.H .inner) design

lemma out {a} (ha : a ∈ board.gates) (z) (hz : freq z = 1)
    (hx : event gateTime z = (seat a).x) :
    dist (event gateTime z) design.site ≤ design.gateRadius ∧ Exits station.wide gateTime z := by
  have e : dist (event gateTime z) design.site ≤ design.gateRadius := by rw [hx]; exact h.nearby ha
  have r := h.room.wide.site _ e
  exact ⟨e, (h.room.wide.exits _ _ (subset_closure r) hz).1⟩

lemma fanGate {a} (ha : a ∈ board.gates) (j) (z)
    (hz : freq z = 1) (hx : event gateTime z = (seat a).x)
    (f : dist z.2 design.fan ≤ design.gateRadius) :
    design.Guide (gatePt a j) z.2 ∧ BriefAt (gateTime + mark j) z := by
  obtain ⟨d, e⟩ := h.out ha z hz hx
  obtain ⟨g, b⟩ := h.room.wide.fanCone _ _ hz d f
  refine ⟨subset_closure ⟨h.region (k := .gate a j) ha, ?_⟩, h.shift_brief j e b⟩
  change z.2 ∈ district.corridor (gatePt a j)
  rw [h.seats.gate_pt ha, (district_period j).corridor, ← hx]
  exact g

lemma fan_s {p} (hp : board.Regular p) (j) :
    design.Guide (gatePt p.gate j) (gateZ p).2 ∧ BriefAt (gateTime + mark j) (gateZ p) :=
  h.fanGate (gate_ok hp.1) j _ (h.seats.carrier hp.1).1 (h.seats.carrier hp.1).2 (h.seats.regular hp)

lemma fan_p {a} (ha : a ∈ board.gates) (g : (board.node a).detect) (j) :
    design.Guide (gatePt a j) (probeZ a).2 ∧ BriefAt (gateTime + mark j) (probeZ a) :=
  h.fanGate ha j _ (h.seats.probe ha).1 (h.seats.probe ha).2 (h.seats.detector ha g)

lemma ink_s {p} (hp : board.Printing p) (j) :
    BriefAt (gateTime + mark j) (gateZ p) ∧
    Ink station.wideZoom design (gateTime + mark j) (gateZ p) := by
  have ok : board.HasPort p := hp.elim fun _ g => .inr g.1
  obtain ⟨u, f⟩ := h.seats.carrier ok
  obtain ⟨d, e⟩ := h.out (gate_ok ok) _ u f
  obtain ⟨_, b, k⟩ := h.room.wide.inkCone _ _ u d (h.seats.printing hp)
  exact ⟨h.shift_brief j e b, h.shift_ink j k⟩

variable {c : Cast}

lemma guide (hc : c.Ok) (f : ¬ c.Rule) (g : ¬ c.Printing) :
    design.Guide c.knot.pt c.z.2 := by
  cases c with
  | stem p j => exact (h.fan_s ⟨hc, fun a => g ⟨_, _, rfl, a⟩⟩ j).1
  | probe a j => exact (h.fan_p hc.1 hc.2 j).1
  | fan _ _ => exact (sweep_base (h.short _ hc.1) h.room.wide.ok hc.2).2.2
  | rule => exact (f ⟨_, rfl⟩).elim

lemma rule_cast (hc : c.Ok) (r : c.Rule) : design.Rule c.knot.pt c.z.2 := by
  obtain ⟨l, rfl⟩ := r; exact h.rule hc

lemma brief (hc : c.Ok) (f : c.Quick) : BriefAt c.u c.z := by
  rcases f with ⟨p, j, rfl⟩ | ⟨a, j, rfl⟩ | rule
  · by_cases g : board.Printing p
    · exact (h.ink_s g j).1
    · exact (h.fan_s ⟨hc, g⟩ j).2
  · exact (h.fan_p hc.1 hc.2 j).2
  · exact (h.room.wide.aim _ _ (h.unit hc) (by rw [launch]; exact h.rule_cast hc rule)).2.1

lemma admits (hc : c.Ok) (f : ¬ c.Printing) :
    design.Admits (event c.u c.z) c.z.2 := by
  rw [launch]
  by_cases g : c.Rule
  · exact .inr (h.rule_cast hc g)
  · exact .inl (h.guide hc g f)

lemma run (hc : c.Ok) (f : ¬ c.Printing) :
    Passage.Run station.wide (station.H .inner) station.wideZoom design c.u c.z :=
  h.room.wide.run _ _ (h.unit hc) (h.admits hc f)

lemma has (hc : c.Ok) : c.Has c.u :=
  ⟨(h.exits hc).1.lt.le, fun _ => by
    rw [basept]; exact le_trans (h.knot_gap (stump hc)).le (half_pos h.room.wide.buffer).le,
   fun _ => sub_le_self _ (div_nonneg h.room.wide.time.le (by norm_num))⟩

lemma full {p} (hp : board.HasPort p) : (fullZ p).2 ≠ 0 :=
  freq_pos.mp ((inv_pos.mpr h.seat_pos).trans_le (h.seats.freq_port hp).1)

/-- Printing incidence before provisioning the quantitative buffer. -/
lemma stamp {p late} (hp : board.Prints p late) (j) :
    let x := nominal (.print late) j
    x = station.orbit.ray (x 0) ∧
    x 0 - (Cast.stem p j).u ∈ Icc m.ink⁻¹ (design.τ/4) ∧
    (Cast.stem p j).pt (x 0) = x := by
  have tm : nominal (.print late) j 0 = printTime late + mark j :=
    congrArg (· + mark j) (station.orbit.ray_time _)
  dsimp only
  rw [tm, h.shift_axis]
  refine ⟨rfl, ?_, ?_⟩
  · change _ - (gateTime + mark j) ∈ _
    rw [add_sub_add_right_eq_sub]
    exact h.ink.short _
  obtain ⟨v, g, e⟩ := h.seats.print_ray hp
  obtain ⟨_, r⟩ := h.reg .inner
  change event _ (flow stationI 0 (gateTime + mark j) (printTime late + mark j)
      (dir (fullZ p))) = _
  change fullZ p = _ at e
  have a := r.flows gateTime (printTime late) (h.full (.inr hp.1))
  rw [h.shift_flow, a.flow_dir, e, dflow, (h.ink.flight _ g).hit]
  change X.cons _ (X.tail (printAxis late)) = printAxis late + _
  nth_rw 2 [← X.cons_tail (printAxis late)]
  rw [← X.cons_add, add_zero,
    show printAxis late 0 = printTime late from station.orbit.ray_time _]

/-! ## Echoes -/

variable {l : Lens}

lemma desk : Desk := ⟨h.reg _, h.per _⟩

omit h [Supply] in
lemma shift_leg (l : Lens) (j) : (l.shift j).leg = l.leg.shift (mark j) := by
  change ((wire l.track).leg l.index).shift (mark (l.epoch+j)) =
    (((wire l.track).leg l.index).shift (mark l.epoch)).shift _
  simp [StableAttractors.Leg.shift, mark_add, add_assoc]

lemma copy (hl : l.Ok) (j : ℤ) :
    (l.shift j).pt = l.pt + X.cons (mark j) 0 ∧
    (l.shift j).leg.sweep stationI = l.leg.sweep stationI ∧
    (l.shift j).z = l.z := by
  have s := h.short _ hl
  obtain ⟨e, _, w, r⟩ := h.desk.copy (l := l.leg) ⟨s.toFits, s.incoming⟩ j
  change ((l.shift j).leg.event stationI = _) ∧ _ ∧
    dir (X.tail ((l.shift j).leg.event stationI), (l.shift j).leg.ruling stationI) = _
  change ((l.leg.shift (mark j)).event stationI) = _ at e
  rw [shift_leg, r, w, e, X.tail_add, X.tail_cons, add_zero]
  exact ⟨rfl, rfl, rfl⟩

lemma shift_knot {k : Knot} (hk : k.Ok) (j : ℤ) :
    (k.shift j).pt = k.pt + X.cons (mark j) 0 := by
  cases k with
  | gate => rw [Knot.shift, Knot.pt, Knot.pt, gatePt, gatePt, mark_add,
      ← X.cons_add, add_zero, add_assoc]
  | bend => exact (h.copy hk _).1

lemma shift_u (hc : c.Ok) (j : ℤ) : (c.shift j).u = c.u + mark j := by
  have e : (c.shift j).knot = c.knot.shift j := by cases c <;> rfl
  rw [Cast.u, Knot.t, e, h.shift_knot (stump hc)]
  rfl

lemma shift_z (hc : c.Ok) (j : ℤ) : (c.shift j).z = c.z := by
  cases c with
  | stem | probe => rfl
  | fan => rw [Cast.shift, Cast.z, (h.copy hc.1 j).2.1]; rfl
  | rule => exact (h.copy hc j).2.2

lemma shift_pose (hc : c.Ok) (j : ℤ) (t) :
    (c.shift j).pose (t + mark j) = c.pose t := by
  rw [Cast.pose, h.shift_u hc, h.shift_z hc, h.shift_flow]
  rfl

lemma shift_sample (hc : c.Ok) (j : ℤ) (t : ℝ) :
    (c.shift j).sample (t + mark j) = c.sample t := by
  change station.wideZoom.read _ _ ((c.shift j).pose _) =
    station.wideZoom.read _ _ (c.pose _)
  rw [h.shift_pose hc, h.shift_u hc]
  simp only [Wedge.Zoom.read, Wedge.uncomPhase, Wedge.sliceLift, Wedge.depth,
    add_sub_add_right_eq_sub, h.shift_psi]

lemma shift_y (hc : c.Ok) (j : ℤ) : (c.shift j).y = c.y := by
  have e : (fun q => Tendsto (c.shift j).sample atBot (𝓝 q)) =
      (fun q => Tendsto c.sample atBot (𝓝 q)) := by
    ext q
    conv_lhs => rw [← (OrderIso.addRight (mark j)).map_atBot, tendsto_map'_iff]
    rw [show (c.shift j).sample ∘ (OrderIso.addRight (mark j)) = c.sample from
      funext (h.shift_sample hc j)]
  change X.tail (Classical.epsilon
    (fun q => Tendsto (c.shift j).sample atBot (𝓝 q))).1 = _
  rw [e]; rfl

section
omit h [Supply]
lemma shift_ok (hc : c.Ok) (j : ℤ) : (c.shift j).Ok := by
  cases c <;> exact hc

lemma shift_prt (c : Cast) (j : ℤ) : (c.shift j).Printing ↔ c.Printing := by
  cases c <;> simp [Cast.Printing, Cast.shift]
end

lemma ride (hc : c.Ok) : Ride station.wide c.u c.z :=
  ⟨(h.exits hc).1, h.good⟩

lemma shift_finish (hc : c.Ok) (j : ℤ) :
    (c.shift j).finish = c.finish + mark j := by
  rw [Cast.finish, h.shift_u hc, h.shift_z hc]
  exact (h.ride hc).end_shift (h.per _ j)

lemma shift_has (hc : c.Ok) (j : ℤ) (t) :
    (c.shift j).Has (t+mark j) ↔ c.Has t := by
  have iff (c : Cast) (u) : c.Has u ↔ u ≤ c.finish ∧
      (¬ c.Rule → gap (station.H .inner) (c.pt u) ≤ design.δ/2) ∧
      (c.Stem → c.u - design.τ/3 ≤ u) :=
    ⟨fun x => ⟨x.finish, x.gap, x.stem⟩, fun x => ⟨x.1, x.2.1, x.2.2⟩⟩
  have r : (c.shift j).Rule ↔ c.Rule := by cases c <;> simp [Cast.Rule, Cast.shift]
  have s : (c.shift j).Stem ↔ c.Stem := by cases c <;> simp [Cast.Stem, Cast.shift]
  rw [iff, iff, r, s, h.shift_finish hc, h.shift_u hc, Cast.pt, h.shift_pose hc,
    gap_cons (h.hper _ j), add_sub_right_comm, add_le_add_iff_right, add_le_add_iff_right]
  rfl

omit h [Epoch] [Supply] [Cur] in
lemma shift_inf {s r : Set ℝ} {d : ℝ} (ne : s.Nonempty) (bd : BddBelow s)
    (f : ∀ t, t+d ∈ r ↔ t ∈ s) :
    sInf r = sInf s + d := by
  let e := OrderIso.addRight d
  have g : e ⁻¹' r = s := Set.ext f
  have eq : e '' s = r := g ▸ image_preimage_eq _ e.surjective
  rw [← eq]
  exact (e.map_csInf' ne bd).symm

lemma ground (a) (ha : a ∈ levels) : WorkProps m.rim a :=
  h.rim.work a ha

lemma outside (hc : c.Ok) {a} (ha : a ∈ levels) :
    c.pt c.finish ∉ Ep.work a := by
  intro g
  have t := tube_mem.mp ((h.ground a ha).small g)
  exact (by norm_num : ¬(1 : ℝ) ≤ 0.3)
    (le_trans (by rw [Cast.pt, rad, event, X.tail_cons]; exact (h.exits hc).1.rim.ge) t)

lemma echo (hc : c.Ok) (j : ℤ) : c.Echo j := by
  refine ⟨shift_ok hc j, h.shift_u hc j, h.shift_z hc j, h.shift_pose hc j,
    h.shift_sample hc j, h.shift_finish hc j, ?_, h.shift_has hc j, fun _ => h.shift_y hc j⟩
  intro a ha
  change sInf {t | (c.shift j).u ≤ t ∧ (c.shift j).pt t ∉ work a} =
    sInf {t | c.u ≤ t ∧ c.pt t ∉ work a} + _
  refine shift_inf ⟨c.finish, (h.exits hc).1.lt.le, h.outside hc ha⟩ ⟨c.u, fun _ g => g.1⟩ ?_
  intro t
  rw [mem_ofPred, mem_ofPred, h.shift_u hc, add_le_add_iff_right, Cast.pt, h.shift_pose hc]
  exact and_congr_right fun _ => not_congr
    (iff_of_eq (((h.ground a ha).echo.int_mul j).cons t _))

lemma aim (hl : l.Ok) :
    ∃ t, Aimed cfg.count station.wide station.H station.wideZoom design l.t l.z t :=
  (h.room.wide.aim l.t l.z (h.unit (c := .rule l) hl)
    (by rw [ruling_launch]; exact h.rule hl)).2.2

lemma route (hl : l.Ok) : Ride station.wide l.t l.z :=
  h.ride (c := .rule l) hl

abbrev lost (l : Lens) : Set ℝ :=
  {t | l.entry ≤ t ∧ gapOut station.wide station.H l.t l.z t ≤ -(design.δ/2)}

lemma target {t}
    (a : Aimed cfg.count station.wide station.H station.wideZoom design l.t l.z t) :
    t ∈ lost l :=
  ⟨a.after.le, a.gap.le.trans (by price only [h.room.wide.buffer])⟩

lemma echoLens (hl : l.Ok) (j : ℤ) : l.Echo j := by
  obtain ⟨pt, _, z⟩ := h.copy hl j
  have t : (l.shift j).t = l.t + mark j := h.shift_u (c := .rule l) hl _
  have e : (l.shift j).entry = l.entry - mark j := by
    rw [Lens.entry, z, t]
    exact (h.route hl).birth_shift (h.per _ j)
  have f (w) :
      through station.wide .outer (l.shift j).t (w + -mark j) (l.shift j).z =
      through station.wide .outer l.t w l.z := by
    rw [t, z]
    exact (h.route hl).through_shift (h.per _ j) (h.per _ j)
  refine ⟨hl, shift_leg _ _, pt, e, ?_, f⟩
  obtain ⟨_, a⟩ := h.aim hl
  change sInf (lost (l.shift j)) = sInf (lost l) + - mark j
  refine shift_inf ⟨_, h.target a⟩ ⟨l.entry, fun _ g => g.1⟩ fun w => ?_
  rw [lost, lost, mem_ofPred, mem_ofPred, e, sub_eq_add_neg, add_le_add_iff_right,
    gapOut, f, gap_cons (h.hper _ j).neg]
  rfl

/-! ## Stopping: first exterior crossing after birth -/

omit h [Epoch] [Supply] [Cur] in
lemma first_hit {f : ℝ → ℝ} {a b v : ℝ} (ab : a ≤ b)
    (c : ContinuousOn f (Icc a b)) (l : v < f a) (r : f b ≤ v) :
    let t := sInf {u | a ≤ u ∧ f u ≤ v}
    a < t ∧ t ≤ b ∧ f t = v := by
  have p : IsCompact (Icc a b ∩ f ⁻¹' Iic v) :=
    isCompact_Icc.of_isClosed_subset
      (c.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨x, ⟨hx, fv⟩, lo⟩ := p.exists_isLeast ⟨b, ⟨ab, le_rfl⟩, r⟩
  have m : IsLeast {u | a ≤ u ∧ f u ≤ v} x := by
    refine ⟨⟨hx.1, fv⟩, fun y g => ?_⟩
    rcases le_total y b with d|d
    · exact lo ⟨⟨g.1, d⟩, g.2⟩
    · exact hx.2.trans d
  dsimp only
  rw [m.csInf_eq]
  obtain ⟨w, hw, e⟩ := intermediate_value_Icc' hx.1
    (c.mono (Icc_subset_Icc_right hx.2)) (show v ∈ Icc _ _ from ⟨fv, l.le⟩)
  obtain rfl := hw.2.antisymm (m.2 ⟨hw.1, e.le⟩)
  exact ⟨lt_of_le_of_ne hx.1 (by rintro rfl; exact l.ne e.symm), hx.2, e⟩

omit h [Epoch] [Supply] [Cur] in
lemma radius_event (t) (z : Phase 3) : rad (event t z) = len z.1 := by
  rw [rad, event, X.tail_cons]

lemma lip_entry (hl : l.Ok) : len (l.line .outer l.entry).1 = 1 :=
  ((h.route hl).exits.birth_iff h.good le_rfl).mpr rfl

lemma stop_hit (hl : l.Ok) {b}
    (a : Aimed cfg.count station.wide station.H station.wideZoom design l.t l.z b) :
    l.entry < l.stop ∧ l.stop ≤ b ∧
    gapOut station.wide station.H l.t l.z l.stop = -(design.δ/2) := by
  have c : ContinuousOn (gapOut station.wide station.H l.t l.z) (Icc l.entry b) := by
    intro t ht
    have f := (h.route hl).exits.hasDerivAt h.good (s := .outer) ht.1
    have r : 0 < rad (event t (through station.wide .outer l.t t l.z)) := by
      rw [radius_event]
      exact LT.lt.trans (by norm_num) (a.outer t ht).2.1
    have x := (X.contDiff_cons (n := 0)).continuous.continuousAt.comp
      (continuousAt_id.prodMk f.continuousAt.fst)
    exact (((h.hor _).reg_gap trivial r).continuousAt.comp (f := fun r =>
      event r (through station.wide .outer l.t r l.z)) x).continuousWithinAt
  refine first_hit a.after.le c ?_ (h.target a).2
  change _ < gap _ (event l.entry (l.line .outer l.entry))
  rw [gap, radius_event, h.lip_entry hl]
  price only [h.room.wide.buffer, (h.range .outer (event l.entry (l.line .outer l.entry))).2]

/-! ## Stopping: inner work levels -/

variable (hc : c.Ok)
include hc

lemma past (t) (ht : t ≤ c.u) : gap (station.H .inner) (c.pt t) ≤ 0 := by
  have e := (h.exits hc).1
  have d := (h.good.of_le (j := 1) (by decide)).side .inner
  have p := le_segment_of_ge d.regular ht ((e.inner_iff h.good).mpr (ht.trans e.lt.le))
  by_contra! g
  have neg : Side.inner.sign = -1 := rfl
  have r := ((h.hor _).of_le (by decide)).barrier_le d p (by
    rw [neg, neg_one_mul, neg_nonpos]
    exact g.le)
  rw [neg, neg_one_mul, neg_nonpos, launch] at r
  exact (h.knot_gap (stump hc)).not_ge r

lemma flows (t) : Flows stationI 0 c.u t c.z := by
  obtain ⟨_, r⟩ := h.reg .inner
  exact r.flows _ _ (h.ne (h.exits hc).1)

lemma pt_der (t) :
    HasDerivAt c.pt (event 1 (rhs stationI 0 t (c.pose t))) t :=
  (h.flows hc t).event_deriv

omit hc in
lemma rp : 0 < m.rim := zero_lt_one.trans_le h.rim.one_le

variable {a : ℝ} (ha : a ∈ levels)
include ha

omit hc in
lemma low {x} (g : gap (station.H .inner) x ≤ 0) : x ∈ interior (work a) :=
  (h.ground a ha).inside _ g (Metric.mem_closedBall_self (div_pos h.rim.delta h.rp).le)

lemma closed : IsClosed (c.pt ⁻¹' work a) :=
  (h.ground a ha).closed.preimage
    (continuous_iff_continuousAt.mpr fun t => (h.pt_der hc t).continuousAt)

lemma earlier {t s} (inw : c.pt t ∈ work a) (le : s ≤ t) : c.pt s ∈ work a := by
  refine h.rim.upstream ha le inw (fun u _ =>
    ⟨(h.pt_der hc u).continuousAt, fun w eq => ?_⟩)
  rw [(((h.rim.reg _ trivial).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt u
    (h.pt_der hc u)).deriv]
  obtain ⟨_, d⟩ := h.reg .inner
  apply h.rim.work_speed ha w eq (d (c.pt u)).1.eventually_temporal.self_of_nhds _
    (show (0 : ℝ) < 1 from zero_lt_one) ((h.flows hc u).good.future_base le_rfl)
  rw [h.eq .inner w.1, dist_self]
  exact (div_pos h.rim.delta h.rp).le

lemma start : c.pt c.u ∈ work a :=
  interior_subset (h.low ha (h.past hc _ le_rfl))

lemma work_iff (t) : c.pt t ∈ work a ↔ t ≤ c.stop a := by
  let s := c.pt ⁻¹' work a
  have bd : BddAbove s :=
    ⟨c.finish, fun _ g => le_of_not_gt fun l => h.outside hc ha
      (h.earlier hc ha g l.le)⟩
  have n : c.u ∈ s := h.start hc ha
  have top := (h.closed hc ha).csSup_mem ⟨_, n⟩ bd
  have iff (x) : c.pt x ∈ work a ↔ x ≤ sSup s :=
    ⟨le_csSup bd, h.earlier hc ha top⟩
  have e : {x | c.u ≤ x ∧ c.pt x ∉ work a} = Ioi (sSup s) := by
    ext x
    rw [mem_ofPred, iff, not_le, mem_Ioi]
    exact and_iff_right_of_imp (fun g => (le_csSup bd n).trans g.le)
  change _ ↔ t ≤ sInf {x | c.u ≤ x ∧ c.pt x ∉ work a}
  rw [e, csInf_Ioi]
  exact iff t

lemma stop_work : c.pt (c.stop a) ∈ work a :=
  (h.work_iff hc ha _).mpr le_rfl

lemma stop_pre : c.stop a < c.finish :=
  lt_of_not_ge (mt (h.work_iff hc ha _).mpr (h.outside hc ha))

lemma before {t} (w : c.pt t ∈ interior (work a)) : t < c.stop a := by
  have g : ∀ᶠ s in 𝓝 t, c.pt s ∈ work a :=
    (h.pt_der hc t).continuousAt (mem_interior_iff_mem_nhds.mp w)
  obtain ⟨s, r, l⟩ := ((g.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ s in 𝓝[>] t, t < s from self_mem_nhdsWithin)).exists
  exact l.trans_le ((h.work_iff hc ha _).mp r)

lemma radial_eq : radial (c.pt (c.stop a)) = a * rimDelta :=
  let g := h.stop_work hc ha
  eq_of_le_of_not_lt g.2 (fun l => lt_irrefl _ (h.before hc ha ((h.rim.work_interior_iff ha g).mpr l)))

omit ha in
lemma annulus (t) (hi : 0.1 * rimDelta ≤ radial (c.pt t)) : c.u < t := by
  by_contra! ht
  have a : (0.1 : ℝ) ∈ levels := ⟨le_rfl, by norm_num⟩
  have g := h.low a (h.past hc t ht)
  exact hi.not_gt ((h.rim.work_interior_iff a (interior_subset g)).mp g)

end Scene

/-! ## Clearance of sensors -/

namespace Scene
variable [Cur] {m : Pins} (h : Scene m)
include h

lemma same_axis : station.orbit.ray = flatStation.orbit.ray :=
  congrArg (fun (s : ℝ → Source.Slots cfg) t =>
    Source.chart (fun u => (s u).pose) (X.cons t focus)) h.slots

def Protected (m : Pins) (y : X 4) : Prop :=
  ∀ x ∈ readPatch, m.sep ≤ dist y x

lemma protect {y} (a : station.Shallow design y) (b : Near station.wideZoom design y) :
    Protected m y := by
  have e : station.orbit.psi = flatStation.orbit.psi :=
    congrArg (fun (s : ℝ → Source.Slots cfg) => Source.unchart (fun u => (s u).pose)) h.slots
  intro x hx
  rw [dist_comm]
  apply h.sep x hx
  · unfold Station.Shallow at a ⊢
    rwa [e, h.rates] at a
  · change dist y (flatStation.orbit.ray _) < _
    rw [← h.same_axis]
    exact b

lemma voyage {u z}
    (r : Passage.Run station.wide (station.H .inner) station.wideZoom design u z)
    {t} (ht : t ≤ endTime station.wide u z)
    (g : gap (station.H .inner) (event t (flow stationI 0 u t z)) ≤ design.δ) :
    Protected m (event t (flow stationI 0 u t z)) := by
  obtain ⟨lo, hi, deep, f⟩ := r.bounds t ht
  exact h.protect (.inl ⟨Wedge.depth station.v u t, Real.exp_pos _, lo, hi, deep⟩) (f g).1

lemma anywhere {x} (hx : x ∈ district.region) : Protected m x := by
  obtain ⟨p, hp⟩ := h.room.wide.ok.corridor.nonempty _ hx
  obtain ⟨_, u, g⟩ := normalize h.room.wide.ok.corridor hx
    (z := (X.tail x, p)) hp
  let z := dir (X.tail x, p)
  have e : event (x 0) z = x := X.cons_tail x
  have a := h.room.wide.run (x 0) z u (by rw [e]; exact .inl g)
  have b := h.room.wide.exits (x 0) z (by rw [e]; exact subset_closure hx) u
  have q := (h.room.wide.region _ (subset_closure hx)).2.1
  have d := h.voyage a b.1.lt.le
  rw [flow_self, e] at d
  exact d (q.le.trans h.room.wide.buffer.le)

variable {c : Cast}

lemma ink_guard (k : Ink station.wideZoom design c.u c.z) {s}
    (hit : c.pt s = station.orbit.ray s) (hs : |s-c.u| ≤ design.τ)
    {t} (ht : |t-c.u| ≤ design.τ) :
    Protected m (c.pt t) := by
  let p := inkPos station.wideZoom c.u c.z
  have z : p s = 0 := by
    change X.tail (station.orbit.psi (c.pt s)) - focus = _
    rw [hit]
    change X.tail (station.orbit.psi (station.orbit.phi _)) - _ = _
    rw [h.ok.solves.charts.psi_phi, X.tail_cons, sub_self]
  refine h.protect (.inr ?_) (k.near t ht)
  change ‖X.tail (p t)‖ ≤ design.B * |p t 0|
  have B : 0 ≤ design.B := by price only [h.room.wide.large]
  rcases le_total s t with l|l
  · have a : ‖X.tail (p t - p s)‖ ≤ _ := (k.secant s t hs ht l).2
    change _ ≤ _ * (p t - p s) 0 at a
    rw [z, sub_zero] at a
    exact a.trans (mul_le_mul_of_nonneg_left (le_abs_self _) B)
  · have a : ‖X.tail (p s - p t)‖ ≤ _ := (k.secant t s ht hs l).2
    change _ ≤ _ * (p s - p t) 0 at a
    rw [z, zero_sub, X.tail_neg, norm_neg] at a
    exact a.trans (mul_le_mul_of_nonneg_left (neg_le_abs _) B)

lemma stem_seen {p} (hp : board.HasPort p) {j t} (has : (Cast.stem p j).Has t) :
    |t - (Cast.stem p j).u| ≤ design.τ/3 := by
  let c := Cast.stem p j
  have sm : c.Stem := ⟨_, _, rfl⟩
  have nr : ¬ c.Rule := by simp [c, Cast.Rule]
  have d := h.room.wide.buffer
  have f := h.brief (c := c) hp (.inl sm) t has.finish
    ((has.gap nr).trans (half_le_self d.le))
  change |t-c.u| ≤ _
  have u : c.u - design.τ/3 ≤ t := has.stem sm
  exact abs_le.mpr (by constructor <;> price only [f, u, h.room.wide.time])

lemma guard (hc : c.Ok) {t} (ht : c.Has t)
    (lo : gap (station.H .inner) (c.pt t) ≤ design.δ) :
    Protected m (c.pt t) := by
  by_cases f : c.Printing
  · obtain ⟨p, j, rfl, g⟩ := f
    have d := (h.stem_seen hc ht).trans (show design.τ/3 ≤ design.τ by price only [h.room.wide.time])
    have k : Ink station.wideZoom design (Cast.stem p j).u (Cast.stem p j).z :=
      (h.ink_s g j).2
    obtain ⟨late, g⟩ := g
    obtain ⟨e, ⟨l, r⟩, u⟩ := h.stamp g j
    exact h.ink_guard k (u.trans e)
      (abs_le.mpr (by constructor <;> price only [l, r, h.room.wide.time, h.ink_pos])) d
  · exact h.voyage (h.run hc f) ht.finish lo

end Scene

/-! ## The wire itself

Track incidence and links including epoch translates.
A link is presented as two flights with a common cut,
possibly with zero duration on one side (a gate endpoint).
-/

namespace Scene
variable [Cur] {m : Pins} (h : Scene m)
include h

lemma max_pos : 0 < maxSpan := by
  rw [Seated.span]
  exact div_pos h.room.wide.time (by norm_num)

lemma seen {c : Cast} (hc : c.Ok) {t} (d : |t-c.u| ≤ design.τ/3)
    (r : c.pt t ∈ district.region) :
    c.Has t := by
  refine ⟨((h.exits hc).1.inner_iff h.good).mp ?_,
    fun _ => (h.room.wide.region _ (subset_closure r)).2.1.le.trans
      (half_pos h.room.wide.buffer).le, fun _ => by price only [(abs_le.mp d).1]⟩
  have a := (h.room.wide.region _ (subset_closure (h.region (stump hc)))).1.le
  rw [← launch c, radius_event] at a
  have dt := d.trans (show _ ≤ design.τ by price only [h.room.wide.time])
  exact (h.room.wide.short.good _ _ dt _ a (h.unit hc)).1

lemma dir_flight {c : Cast} {z : Phase 3} (ne : z.2 ≠ 0) (eq : dir z = c.z) (t) :
    c.pt t = event t (flow stationI 0 c.u t z) := by
  obtain ⟨_, r⟩ := h.reg .inner
  rw [Cast.pt, Cast.pose, ← eq, (r.flows _ _ ne).flow_dir]
  rfl

lemma track_ok {p i c t} (s : OnTrack p i c t) :
    c.Ok ∧ c.Has t ∧ |t-c.u| ≤ design.τ/3 := by
  cases s with
  | launch hp g => exact ⟨.inr hp, g, h.stem_seen (.inr hp) g⟩
  | arrive hp g =>
    have d := h.wf.target _ hp
    exact ⟨.inl d, g, h.stem_seen (.inl d) g⟩
  | @bend _ θ l hl _ _ f =>
    have ok : (Cast.fan l θ).Ok := ⟨hl, f.2.1⟩
    have k := h.short _ hl
    have d : |t-l.leg.t| ≤ design.τ/3 :=
      abs_le.mpr (by constructor <;>
        price only [k.lt₁, k.lt₂, k.length_lt, f.1.1, f.1.2, Seated.span])
    refine ⟨ok, h.seen ok d ?_, d⟩
    rw [h.dir_flight (k.live.sweep_ne θ) rfl]
    exact k.region f

/-- The cut between legs, within a link. -/
def cutT (r : Link) : ℝ := (wire r.track).cut r.index + mark r.epoch

def cutZ (r : Link) : Phase 3 :=
  let w := wire r.track
  if r.index < w.n then (w.leg r.index).z else w.last.out stationI

structure Toward (r : Link) (c : Cast) (k : Knot) (z : Phase 3) : Prop where
  ok : c.Ok
  knot : c.knot = k
  ne : z.2 ≠ 0
  start : dir z = c.z
  cut : flow stationI 0 c.u (cutT r) z = cutZ r
  region {t} : t ∈ uIcc c.u (cutT r) → event t (flow stationI 0 c.u t z) ∈ district.region

lemma towardGate (r : Link) {p} (hp : board.HasPort p) (j)
    (t : cutT r = gateTime + mark j) (z : cutZ r = fullZ p) :
    Toward r (.stem p j) (.gate p.gate j) (fullZ p) := by
  change cutT r = (Cast.stem p j).u at t
  refine ⟨hp, rfl, h.full hp, rfl, by rw [t, z, flow_self], fun {s} g => ?_⟩
  rw [t, uIcc_self, mem_singleton_iff] at g
  rw [g, flow_self]
  exact h.region (k := .gate p.gate j) (gate_ok hp)

lemma towardOut {l : Lens} (r : Link) (hl : l.Ok)
    (t : cutT r = l.leg.stop) (z : cutZ r = l.leg.out stationI) :
    Toward r (.fan l 1) (.bend l) (l.leg.sweep stationI 1) := by
  have k := h.short _ hl
  refine ⟨⟨hl, zero_le_one, le_rfl⟩, rfl, k.live.sweep_ne _, rfl, by rw [t, z]; rfl, fun {u} p => ?_⟩
  change u ∈ uIcc l.leg.t (cutT r) at p
  rw [t, uIcc_of_le k.lt₂.le] at p
  exact k.region (θ := 1)
    ⟨⟨k.lt₁.le.trans p.1, p.2⟩, ⟨zero_le_one, le_rfl⟩,
      fun g => (g.not_ge p.1).elim, fun _ => rfl⟩

lemma towardIn {l : Lens} (r : Link) (hl : l.Ok)
    (t : cutT r = l.leg.start) (z : cutZ r = l.leg.z) :
    Toward r (.fan l 0) (.bend l) (l.leg.sweep stationI 0) := by
  have k := h.short _ hl
  refine ⟨⟨hl, le_rfl, zero_le_one⟩, rfl, k.live.sweep_ne _, rfl,
    by rw [t, z]; exact k.live.pose_start, fun {u} p => ?_⟩
  change u ∈ uIcc l.leg.t (cutT r) at p
  rw [t, uIcc_of_ge k.lt₁.le] at p
  exact k.region (θ := 0)
    ⟨⟨p.1, p.2.trans k.lt₂.le⟩, ⟨le_rfl, zero_le_one⟩, fun _ => rfl,
      fun g => (g.not_ge p.2).elim⟩

def Honest (C : ℝ) : Prop :=
  ∀ l : Lens, l.Ok → C⁻¹ ≤ l.t - l.leg.start ∧ C⁻¹ ≤ l.leg.stop - l.t

variable {r : Link} (hr : r.Ok) {C : ℝ} (f : Honest C)
include hr

lemma cut_prev (i : ℕ) (j : r.index = i+1) :
    cutZ r = ((wire r.track).leg i).out stationI := by
  dsimp only [cutZ]
  rw [j]
  split_ifs with g
  · exact ((h.tied _ hr.1).follows i g).z.symm
  · have e := hr.2
    rw [Wire.last, show (wire r.track).n - 1 = i by omega]

include f

lemma left :
    Toward r r.left r.src r.start ∧
    cutT r - r.src.t ∈ Icc 0 maxSpan ∧
    (r.index ≠ 0 → C⁻¹ ≤ cutT r - r.src.t) := by
  have d := h.tied _ hr.1
  cases j : r.index with
  | zero =>
    have t : cutT r = gateTime + mark r.epoch := by
      rw [cutT, j, d.ok.cut_zero, d.inlet]
    have z : cutZ r = fullZ r.track := by
      dsimp only [cutZ]
      rw [j, ite_eq_left d.ok.pos]; exact d.first
    rw [Link.left, Link.src, Link.start, j, ite_eq_left rfl, ite_eq_left rfl, knot]
    refine ⟨h.towardGate _ (.inr hr.1.1) _ t z, ?_, fun g => (g rfl).elim⟩
    change cutT r - (gateTime + mark r.epoch) ∈ _
    rw [t, sub_self]
    exact ⟨le_rfl, h.max_pos.le⟩
  | succ i =>
    have hi : i < (wire r.track).n := by have := hr.2; omega
    let l : Lens := ⟨r.track, i, r.epoch⟩
    have hl : l.Ok := ⟨hr.1, hi⟩
    have t : cutT r = l.leg.stop := by
      rw [cutT, j, ← d.ok.stop i hi]; rfl
    have z : cutZ r = l.leg.out stationI := by
      obtain ⟨_, reg⟩ := h.reg .inner
      rw [h.cut_prev hr i j]
      exact ((d.ok.ok i hi).live.shift_out reg (h.per _ r.epoch)).symm
    rw [Link.left, Link.src, Link.start, Link.leftLens, j, ite_eq_right (Nat.succ_ne_zero i),
      ite_eq_right (Nat.succ_ne_zero i), knot, ite_eq_left hi]
    refine ⟨h.towardOut _ hl t z, ?_, ?_⟩
    · have k := h.short _ hl
      rw [t]
      change l.leg.stop - l.leg.t ∈ _
      exact ⟨sub_nonneg.mpr k.lt₂.le, le_trans (sub_le_sub_left k.lt₁.le _) k.length_lt.le⟩
    · rw [t]
      exact fun _ => (f _ hl).2

lemma right :
    Toward r r.right r.dst r.stop ∧
    r.dst.t - cutT r ∈ Icc 0 maxSpan ∧
    (r.index = 0 → C⁻¹ ≤ r.dst.t - cutT r) := by
  rw [Link.right, Link.dst, knot, Link.stop]
  split_ifs with hi
  · have hl : r.rightLens.Ok := ⟨hr.1, hi⟩
    have t : cutT r = r.rightLens.leg.start := by
      rw [cutT, ← Wire.start hi]; rfl
    have z : cutZ r = r.rightLens.leg.z := by
      dsimp only [cutZ]
      rw [ite_eq_left hi]; rfl
    refine ⟨h.towardIn r hl t z, ?_, ?_⟩
    · rw [t]
      have k := h.short _ hl
      exact ⟨sub_nonneg.mpr k.lt₁.le, le_trans (sub_le_sub_right k.lt₂.le _) k.length_lt.le⟩
    · rw [t]
      exact fun _ => (f _ hl).1
  · have d := h.tied _ hr.1
    have e := hr.2.antisymm (not_lt.mp hi)
    have t : cutT r = gateTime + mark (r.epoch + board.shift r.track) := by
      rw [cutT, e, Wire.cut_n, d.outlet, mark_add]; abel
    have z : cutZ r = fullZ (board.dst r.track) := by
      dsimp only [cutZ]
      rw [ite_eq_right hi]
      exact d.last
    refine ⟨h.towardGate r (.inl (h.wf.target _ hr.1)) _ t z, ?_, ?_⟩
    · change (gateTime + mark (r.epoch + board.shift r.track)) - cutT r ∈ _
      rw [t, sub_self]; exact ⟨le_rfl, h.max_pos.le⟩
    · have := d.ok.pos
      intro; omega

lemma link : r.Join C := by
  obtain ⟨a, ⟨am, ap⟩, al⟩ := h.left hr f
  obtain ⟨b, ⟨bm, bp⟩, bl⟩ := h.right hr f
  have s : r.left.u = r.src.t := congrArg Knot.t a.knot
  have d : r.right.u = r.dst.t := congrArg Knot.t b.knot
  have step : r.dst.t - r.src.t ∈ Icc C⁻¹ (design.τ / 4) := by
    constructor
    · by_cases e : r.index = 0
      · price only [am, bl e]
      · price only [bm, al e]
    · price only [am, ap, bp, Seated.span]
  obtain ⟨_, reg⟩ := h.reg .inner
  have same (t) :
      flow stationI 0 r.left.u t r.start = flow stationI 0 r.right.u t r.stop := by
    rw [← (reg.flows _ (cutT r) a.ne).flow_change (reg.flows _ _ a.ne),
        a.cut, ← b.cut]
    exact (reg.flows _ _ b.ne).flow_change (reg.flows _ _ b.ne)
  refine ⟨hr, a.ok, b.ok, a.knot, b.knot, a.start, b.start, step,
    by rw [← s, same, d, flow_self], fun {t} ht => ?_⟩
  have base : event t (flow stationI 0 r.left.u t r.start) ∈ district.region := by
    rcases le_total t (cutT r) with g|g
    · exact a.region (mem_uIcc_of_le (by rw [s]; exact ht.1) g)
    · rw [same]
      exact b.region (mem_uIcc_of_ge g (by rw [d]; exact ht.2))
  constructor
  · apply h.seen a.ok
    · rw [s, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      price only [ht.1, ht.2, step.2]
    · rwa [h.dir_flight a.ne a.start]
  · apply h.seen b.ok
    · rw [d, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      price only [ht.1, ht.2, step.2]
    · rwa [h.dir_flight b.ne b.start, ← same]
end Scene

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Linework
