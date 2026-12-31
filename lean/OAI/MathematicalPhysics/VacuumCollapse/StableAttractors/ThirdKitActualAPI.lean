module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitActual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.Plugin -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEventAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarCharges -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEnginePeelAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Spacing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitCenters -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Encounter.Chords -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitHalo -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitSeatAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpacious -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Visit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensDuctAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensDuctGeoAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensOutflow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdLensTrack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneFree -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneGateBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLanding -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI

-- internal

/-!
# Visits and contact geometry (Kit.4–5)

After tuning, the ducts everywhere closely follow nominal casts.
Thus all close encounters are governed to coarse accuracy by the
non-collision tests of the nominal arrangement. Then chord arguments
sharpen the accuracy to width scale.

Building on Pilot (also used upstream for DuctGeo) and Chords.

* `Pin`: full visited contact estimates.
* `routing`: result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
noncomputable section

-- begin internal

open scoped Accelerate FastAdditive

section
namespace Kit.Encounter
open scoped Epoch EvRW VDom

open Ep Kit Set

epoch_bundle Desk where
  ladder := StableAttractors.ladder
  bg := background
  ink := ink_good
  station := station_good
  wedge := wedges
  probe := probeGeometry
  low := lowBook
  track := ductTracks
  good := goodDucts
  regions := ductRegions
  outflow := ductOutflow
  seats := seated
  gates := gateBases
  free := freeStems
  land := landings

attribute [local instance] Desk.ladder Desk.bg Desk.low Desk.track Desk.good Desk.regions
  Desk.outflow Desk.gates Desk.free Desk.land Desk.probe

variable [Epoch] [Desk] {x : ℋ (X 4)}

lemma pilot {p : ℋ Port} (i : ℋ ℤ) (h : Ev (board.HasOut p)) : Pilot p i :=
  ⟨h, GoodDucts.good i h, DuctTracks.track i h, (DuctRegions.geo i h).start⟩

/-! ## Marked vertices -/

variable {v : ℋ Vertex} {i j : ℋ ℤ} {g : ℋ Addr} {p : ℋ Port}

/-- Vertex tracking and clearance. -/
structure Marked (v : ℋ Vertex) (j : ℋ ℤ) : Prop where
  pos : Close (event v j) (nominal v j)
  time : ordinary.Dom (vertexTime v j - mark j) 1
  work {x : ℋ (X 4)} : Close x (event v j) → Ev (x ∈ work 20)

lemma Marked.metric (h : Marked v j) (x : ℋ (X 4)) (hx : Close x (event v j)) :
    Close (ER.tensor g0 x) (stationI (nominal v j)) := by
  have hw : Ev (x ∈ Ep.work 60) := (Desk.wedge.work_sub (by norm_num) x (h.work hx)).1
  have he : Ev (stationI x = station.G .inner x) := by
    evt [Desk.station, StationBounds.good, hw] with hs hg hw
    exact CoreModel.wide_eq hg hs.pos hs.geo.periodic _ hw.1
  vdom [LowBook.tensor_close x hw, a_pos, he, station_close hx, station_close h.pos]

lemma gate_time (hg : Ev (g ∈ board.gates)) (j : ℋ ℤ) :
    Ev (vertexTime (.gate g) j = birth j) := by
  evt [GateBases.time j hg] with h
  rw [vertexTime_eq, event_gate]
  exact h

lemma gate_pos (hg : Ev (g ∈ board.gates)) (j : ℋ ℤ) :
    Close (event (.gate g) j) (nominal (.gate g) j) := by
  simp only [event_gate, nominal]
  vdom [GateBases.center j hg, a_pos, Desk.seats.gate_pt hg j]

/-- Gates are in the interior clear set: away from the axis, with room,
and by silence no ruling comes close. -/
lemma clear_gate (hg : Ev (g ∈ board.gates)) (j : ℋ ℤ) :
    ClearIn (nominal (.gate g) j) := by
  change ClearIn (Knot.gate g j).pt
  have off := (Spacious.knot Background.spacing (k := .gate g j) hg).off
  refine ⟨clear_of_avoid ((Desk.wedge.axis_clear_iff _).mpr off) ?_, ?_⟩
  · intro l t ht hc
    have ha := Background.spacing.silence.knot (a := .gate g j) ht hg (by vdom [hc])
    exact Ev.not_iff.mp (Ev.all (fun h => by cases h)) ha
  · obtain ⟨C, hC, ha⟩ := atlas
    have hi : Ev (Cyl.gap (station.H .inner) (nominal (.gate g) j) ≤ 0) :=
      (ha.and hg).mono fun h =>
        (h.1.knot (k := .gate g j) h.2).inside.trans (neg_nonpos.mpr (inv_pos.mpr hC).le)
    obtain ⟨δ, hm, hr⟩ := Desk.wedge.inside (levN 20) (by norm_num) hi off
    exact ⟨δ, hm.1.mono fun h => h.1, hm.2, hr⟩

lemma gate_marked (hg : Ev (g ∈ board.gates)) (j : ℋ ℤ) : Marked (.gate g) j := by
  refine ⟨gate_pos hg j, ?_, ?_⟩
  · have he : Ev (vertexTime (.gate g) j - mark j = gateTime) :=
      (gate_time hg j).mono fun h => sub_eq_iff_eq_add.mpr h
    vdom [he]
  · intro x hx
    exact ((clear_gate hg j).move (by vdom [hx, gate_pos hg j])).work
      (Desk.wedge.ev_punct_subset_work (levEv 20))

lemma print_exact (l : ℋ Bool) (j : ℋ ℤ) :
    Ev (event (.print l) j = fromPrint l j 0) ∧
    Ev (vertexTime (.print l) j = printTime l + mark j) ∧
    Ev (event (.print l) j ∈ work 1) := by
  simp only [← Ev.and_iff]
  evt [Photo.data, (Photo.axis l 0 .zero).2] with hp hw
  rw [vertexTime_eq, event_print, ← hp.from_shift, zero_add, hp.from_time, Pi.zero_apply, zero_add]
  exact ⟨rfl, rfl, hw j⟩

lemma print_marked (l : ℋ Bool) (j : ℋ ℤ) : Marked (.print l) j := by
  obtain ⟨-, ht, hw⟩ := print_exact l j
  constructor
  · simp only [event_print, nominal]
    have hx : Close (fromPrint l 0 0) (printAxis l) := by
      simp only [fromPrint, vertexAt, zero_add, mark_zero, add_zero]
      exact Desk.wedge.close (vertex l)
    vdom [hx]
  · obtain ⟨_, _, hi⟩ := Desk.ink
    have hp : Ev (0 < printTime l ∧ printTime l < Δ - 1) := hi.mono fun h => h.window l
    vdom [hp, ht]
  · intro x hx
    have hd : ¬ K.Lo 0 (x - event (.print l) j) := by vdom [hx]
    obtain ⟨_, hc, hb⟩ := Scale.not_lo_iff.mp hd
    exact Desk.wedge.work_near levOne (levN 20) (by norm_num) hw hb hc

lemma marked (hv : Ev (board.HasVertex v)) (j : ℋ ℤ) : Marked v j := by
  revert hv
  rcases split_vertex v with ⟨g, he⟩ | ⟨l, he⟩ <;> evrw [he]
  · exact fun hg => gate_marked hg j
  · exact fun _ => print_marked l j

/-! ## Anchor the visits -/

def Before (s t : ℋ ℝ) : Prop :=
  Ev (s < t) ∧ K.Lo 0 (t-s)

def Offset (b v : ℋ Vertex) (s t : ℋ ℝ) : Prop :=
  (Ev (v = b) ∧ Ev (t = s)) ∨ (Ev (v ≠ b) ∧ Before s t)

/-- An anchor at a marked vertex, with timing estimates. -/
structure Pin (p : ℋ Port) (i : ℋ ℤ) (v : ℋ Vertex) (j : ℋ ℤ) : Prop extends
    Anchor p i (event v j) (vertexTime v j) where
  valid : Ev (board.HasVertex v)
  order : Offset p.birth v (duct p i).birth (vertexTime v j)
  stop : Before (vertexTime v j) (duct p i).stop

local notation "D" => duct p i
local notation "T" => vertexTime v j

namespace Pilot
open scoped Dominance

lemma step (i : ℋ ℤ) (hw : Ev (board.IsWire p)) :
    Before (birth i) (birth (i + board.shift p)) := by
  unfold birth
  constructor <;> vdom [wire_gap i hw, Δ_pos]

variable (h : Pilot p i)
include h

lemma exit : Before (birth (i + board.shift p)) (D).stop := by
  obtain ⟨c, hc, h'⟩ := (DuctRegions.geo i h.out).exit
  unfold birth
  constructor <;> vdom [h', hc]

lemma exit_birth : Before (birth i) (D).stop := by
  by_cases hw : Ev (board.IsWire p)
  · constructor <;> vdom [(step i hw).1, h.exit.1, h.exit.2]
  · evrw [← h.fixed (Ev.not_iff.mpr hw)]
    exact h.exit

omit [Desk] in
private lemma make_pin (valid : Ev (board.HasVertex v))
    (here : Duct.Here D (X.cons T 0))
    (center : K.Bd (-a) ((D).emb (X.cons T 0) - event v j))
    (times : Spur p i T ∧ Offset p.birth v (D).birth T ∧ Before T (D).stop) :
    Pin p i v j :=
  ⟨⟨h, here, center, times.1⟩, valid, times.2.1, times.2.2⟩

lemma gate_pin (hv : Ev (Visits p i (.gate g) j)) : Pin p i (.gate g) j := by
  have valid : Ev (board.HasVertex (.gate g)) :=
    (wf.and hv).mono fun h => h.2.1.vertex h.1
  have gd := visit_gated hv
  apply h.make_pin valid
  · simp only [vertexTime_eq, event_gate]
    exact gd.visits
  · simp only [vertexTime_eq, event_gate]
    change K.Bd (-a) ((D).emb (X.cons (sillAt g j).time 0) - _)
    dominance only [gd.center]
  · evrw [gate_time valid j, h.start]
    rcases visit_gate hv with ⟨he, hj⟩ | ⟨hne, hw, -, hj⟩ <;> evrw [hj]
    · exact ⟨.inl (.all rfl), .inl ⟨he.mono (congrArg _), .all rfl⟩, h.exit_birth⟩
    · have hn := hne.mono fun hh => mt Vertex.gate.inj hh
      exact ⟨.inr (.all le_rfl), .inr ⟨hn, step i hw⟩, h.exit⟩

lemma print_pin {l : ℋ Bool} (hl : Ev (board.Prints p l)) : Pin p i (.print l) i := by
  have hd := Landings.good i hl
  obtain ⟨he, ht, -⟩ := print_exact l i
  refine h.make_pin (.all trivial) ?_ ?_ ?_ <;> evrw [ht]
  · exact hd.visits
  · evrw [he]
    have : Ladder := Desk.ladder
    dominance only [hd.center]
  have hw : Ev (¬ board.IsWire p) := hl.mono fun hl hw => by cases hl.2.symm.trans hw.2
  evrw [h.start, h.track.stop_free hw]
  have ha : Before (birth i) (printTime l + mark i) := by
    obtain ⟨C, hC, hc⟩ := Desk.ink
    have hearly : Ev (C⁻¹ ≤ printTime l - gateTime) := hc.mono fun h => (h.short _).1
    unfold birth
    constructor <;> vdom [hearly, inv_pos.mpr hC]
  refine ⟨.inr (by vdom [ha.1, h.fixed hw]), .inr ⟨.all (fun h => by cases h), ha⟩, ?_⟩
  obtain ⟨C, hC, hc⟩ := atlas
  have hlate : Ev (printTime l + mark i + rimDelta / C ≤ (Cast.stem p i).stop 50) :=
    (hc.and hl).mono fun h => (h.1.arrival h.2 i).buffer (levN 50)
  constructor <;> vdom [hlate, Desk.wedge.deltaPos, Desk.wedge.deltaMag, hC]

end Pilot

lemma pin (h : Ev (Visits p i v j)) : Pin p i v j := by
  have hp := pilot i (h.mono fun h => h.1.1)
  revert h
  rcases split_vertex v with ⟨g, he⟩ | ⟨l, he⟩ <;> evrw [he] <;> intro h
  · exact hp.gate_pin h
  · obtain ⟨hl, hj⟩ := visit_print h
    evrw [hj]
    exact hp.print_pin hl

namespace Pin

variable (h : Pin p i v j)
include h

lemma mark : Marked v j := marked h.valid j

/-- No early outflow: compare to same ray at later clock, near visit. -/
lemma early (hx : Duct.Inside D x)
    (ht : ¬ K.Lo 0 (max ((D).time x - T) 0)) : Ev (x ∈ work 20) := by
  have hs : Ev (max T ((D).time x) ∈ uIcc T ((D).time x)) := Ev.all ⟨min_le_max, le_rfl⟩
  have hr := h.path hx hs
  evrw [← hx.eq]
  exact DuctOutflow.earlier h.out hx.here hr
    (Ev.all (X.tail_cons ..).symm)
    (show Ev ((D).time x ≤ max T ((D).time x)) from Ev.all (le_max_right ..))
    (h.mark.work (by vdom [h.travel hr, ht, h.thin hx, a_pos]))

lemma visited : Visited p i v j where
  birth := by
    rcases h.order with hb | hs
    · exact hb.2.mono fun h _ => h
    · exact hs.1.mono fun h h' => (h h').elim
  second hn := by
    rcases h.order with hb | hs
    · exact (Ev.not_iff.mp hn hb.1).elim
    · exact hs.2
  stop := h.stop.1
  buffer := h.stop.2
  here := h.here
  center := h.center
  early := h.early

lemma chord (hx : Duct.Inside D x) (hc : Close x (nominal v j))
    {d : ℝ} (hd : -a ≤ d) (hl : K.Bd d ((D).labels x)) :
    Trace (stationI (nominal v j)) (event v j) x ((D).time x - T) (dir p i x) d :=
  h.trace (station_adm _) h.mark.metric hx (by vdom [hc, h.mark.pos]) hd hl

lemma narrow (hx : Duct.Inside D x) (hc : Close x (nominal v j))
    {d : ℝ} (hd : -a ≤ d) (hl : K.Bd d ((D).labels x))
    {y : ℋ (X 4)} {u : ℋ ℝ} {q : ℋ (X 3)}
    (hy : Trace (stationI (nominal v j)) (event v j) y u q d)
    (hpq : K.Lo 0 (dist (dir p i x) q)) (hxy : K.Bd d (x-y)) :
    K.Bd d (x - event v j) :=
  h.width_x hx hd hl ((h.chord hx hc hd hl).narrow hy (station_adm _) hpq hxy).1

end Pin

/-! ## Routing -/

lemma seat_dir (i : ℋ ℤ) (hp : Ev (board.HasPort p)) :
    ¬ K.Lo 0 (Ray.dir ((sillAt p.gate i).center (optic.label p)) - gateZ p) := by
  have f := FreeStems.good i hp
  have ht := (f.near (t := (sillAt p.gate i).time)
    (w := (sillAt p.gate i).center (optic.label p)) (by vdom) (by vdom)).track
  simp only [Lens.Shot.pose, Ray.flow_self] at ht
  evrw [f.time.mono And.left, Background.spacing.cast_dir_self (c := .stem p i) hp] at ht
  exact ht

theorem routing : Routing where
  vertex _ j hv := ⟨by vdom [(marked hv j).pos], (marked hv j).time⟩
  seat _ i hp := seat_dir i hp
  distinct {v w i j} hv hw hc :=
    Background.spacing.traffic.vertex hv hw
      (by vdom [hc, (marked hv i).pos, (marked hw j).pos])
  visit h := (pin h).visited
  through {p i x v j} hp hx hv hc := by
    obtain ⟨_, _, hf⟩ := (pilot i hp).follow hx
    exact Background.spacing.traffic.visit hf.track hv
      (by vdom [hf.point, hc, (marked hv j).pos])
  contact {p q i j x y d} hp hx hq hy hxq ha hd hl hl' hxy := by
    obtain ⟨_, _, hf⟩ := (pilot i hp).follow hx
    obtain ⟨_, _, hf'⟩ := (pilot j hq).follow hy
    obtain ⟨hs, v, k, hv, hc⟩ := Background.spacing.traffic.meet hf.track hf'.track hxq
      (by vdom [hf.point, hf'.point, hxy, hd])
    have hcx : Close x (nominal v k) := by vdom [hf.point, hc]
    have hcy : Close y (nominal v k) := by vdom [hcx, hxy, hd]
    have hs' : K.Lo 0 (dist (dir p i x) (dir q j y)) := by
      vdom [hs, hf.angle, hf'.angle]
    have pinx := pin (hv.mono fun h => h.1)
    have piny := pin (hv.mono fun h => h.2)
    refine ⟨?_, v, k, hv, pinx.narrow hx hcx ha hl (piny.chord hy hcy ha hl') hs' hxy⟩
    unfold dir at hs'
    vdom [hs']

end Kit.Encounter
end

-- end internal

namespace Ep

public theorem routing : Usually Routing := /-impl-/
  Kit.Encounter.Desk.usually.mono fun _ => Kit.Encounter.routing

end Ep

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
