module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSceneSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitSpace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarSceneOK -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBoard -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutValid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitActualAPI

-- internal

/-!
# Clearances

Continues the clearance and chord arguments of `ActualAPI`
(using its internal implementation and imports).

Geometry of the reserved regions.
Main results (`Ep.sensorSpace` and beam/low clearances) are at the end.

* The read patch is unaffected by the high carriers (`read_inactive`).
* The pump footprint is built from non-printing tracks, rooted at
  vertices other than detectors (`of_strong`).
* Detector neighborhoods are away from all fog (`det_clear`).
* A probe meeting a regular track comes within width of a visit at the
  detector (`Glimpse.meeting`). This is another instance of the
  chord argument of `ActualAPI`, now using the probe ray. By the cuts
  the cell must be rooted at the detector; thus probes do not meet
  the pump footprint.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive -- internal

noncomputable section

section
namespace Ep

open Fifth

/-- All tracks through bus or pumped cells are regular, even on
cells of outgoing legs. These gates are not printers. -/
public theorem bus_or_pumped_clean [Epoch] [Designed] {g : ℋ Gate} {c : ℋ Cell}
    (hg : OnBoard g) (hv : Ev (c.vertex = .gate g.addr))
    (hp : Ev (g.zone.Sub .bus) ∨ Ev g.Pumped) :
    Ev (∀ p, c.Has p → board.Regular p) := /-impl-/ by
  evt [hg, hv, design_ok.wired, hg.discipline, Ev.or_iff.mpr hp] with hg hv w d hp
  intro p h
  refine ⟨.inr h.1.1, ?_⟩
  rintro ⟨k, hk⟩
  have he : g.port p.label = p := by
    rcases h.1.2 with hb | ha
    · exact Port.ext (Vertex.gate.inj (hv.symm.trans hb)) rfl
    · rw [Board.arrival, hk.2, hv] at ha
      cases ha
  have prints := (w.prints hg).mp (show layout.board.Prints (g.port p.label) k from he.symm ▸ hk)
  have zone := d.prints _ _ prints
  rcases hp with h | (h | ⟨a, ha, strong⟩)
  · rw [zone] at h
    obtain ⟨_, hx⟩ := h
    cases hx
  · cases zone.symm.trans h
  · cases strong.symm.trans (d.printer_weak _ ⟨_, prints⟩ a ha)

end Ep
end

-- begin internal

section
namespace Kit.Encounter
open scoped Epoch Price VDom

open Ep Fifth Set

epoch_bundle Panel where
  desk := Desk.usually
  design := designed
  scene := sceneOK
  patch := patchBase
  gate := probe_gate
  slot := near_slot
  trace := photoExtra

attribute [local instance] Desk.ladder Desk.bg Desk.regions
  Desk.probe Panel.desk Panel.design Panel.scene Panel.trace

variable [Epoch] [Panel]
variable {c : ℋ Cell} {p : ℋ Port} {x : ℋ (X 4)}

/-! ## The read patch -/

lemma no_read {c : ℋ Cast} {t : ℋ ℝ} (hc : Cast.Here c t) (h : Close x (c.pt t)) :
    ¬ Ev (x ∈ readPatch) := by
  intro hx
  obtain ⟨C, hC, ha⟩ := Background.spacing.cast_flight hc.ok
  have hd : Ev (C⁻¹ ≤ dist (c.pt t) x) := by
    evt [ha, hc.has, hx] with ha ht hx
    exact ha.fir ht x hx
  vdom [h, hd, inv_pos.mpr hC]

theorem inactive (hx : Ev (x ∈ readPatch)) : ¬ beamActive x := by
  intro hb
  have hw : Ev (x ∈ work 30) := (Panel.patch.work.and hx).mono fun h => h.1 _ (levN 30) h.2
  obtain ⟨c, p, -, hp, h⟩ := SceneOK.cover hw hb
  have hi := (Panel.slot c p x hp ⟨0.1, by norm_num, h⟩).1
  obtain ⟨_, _, hf⟩ := (pilot _ (hp.mono fun h => h.1.1)).follow hi
  exact no_read hf.here hf.point hx

/-! ## Footprints -/

/-- Within the cell near a regular track. -/
structure CleanCut (c : ℋ Cell) (p : ℋ Port) (x : ℋ (X 4)) : Prop where
  has : Ev (c.Has p)
  near : Cell.Near c p x
  regular : Ev (board.Regular p)

omit [Panel] in
lemma CleanCut.out (h : CleanCut c p x) : Ev (board.HasOut p) :=
  h.has.mono fun h => h.1.1

lemma CleanCut.away (h : CleanCut c p x) : DuctAway x :=
  ((DuctRegions.geo _ h.out).regular (Panel.slot _ _ _ h.has h.near).1 h.regular).1

lemma CleanCut.off (h : CleanCut c p x) : OffAxis x :=
  (Desk.wedge.off_iff x (levEv 55)).mpr h.away.axis

lemma of_bus (hx : busView.has x) : ∃ c p, CleanCut c p x := by
  obtain ⟨_, hg, hz, _, c, hc, p, hp, hn⟩ := hx
  have hr := bus_or_pumped_clean hg (hc.mono fun h => h.2.1) (.inl hz)
  exact ⟨_, _, hp, hn, (hr.and hp).mono fun h => h.1 _ h.2⟩

def Unstaffed [Cur] (v : Vertex) : Prop :=
  ∀ a, (board.node a).detect = true → v ≠ .gate a

lemma of_strong (hx : strongView.has x) : ∃ c p, CleanCut c p x ∧ Ev (Unstaffed c.vertex) := by
  obtain ⟨_, hg, hz, _, c, hc, p, hp, hn⟩ := hx
  have hr := bus_or_pumped_clean hg (hc.mono fun h => h.2.1) (.inr hz)
  refine ⟨_, _, ⟨hp, hn, (hr.and hp).mono fun h => h.1 _ h.2⟩, ?_⟩
  evt [hc, hg.get, hg.discipline, hz] with hc hg hd hz
  rw [hc.2.1]
  intro a ha he
  change (layout.get a).detect = true at ha
  rw [← Vertex.gate.inj he, hg] at ha
  rcases hz with h | ⟨b, hb, h⟩
  · cases h.symm.trans (hd.detect ha)
  · cases h.symm.trans (hd.detector_weak ha _ hb)

lemma null_on_cuts {v : View K (X 4)} (h : ∀ x : ℋ (X 4), v.has x → ∃ c p, CleanCut c p x) :
    v.Null (gStar - g0) := by
  refine View.Null.zero.germ fun x hx => ?_
  obtain ⟨_, _, ha⟩ := h x hx
  evt [ha.away.low] with hl
  exact hl.mono fun _ he => (sub_eq_zero.mpr he.symm).symm

/-! ## Detector views -/

lemma off_print (hx : OffAxis x) (l : ℋ Bool) (j : ℋ ℤ) :
    K.Lo 0 (X.tail (toPrint l j x)) := by
  simpa only [toPrint, X.tail_sub, vertexAt, X.tail_cons] using (Desk.wedge.off_actual _).mp hx

variable {P : ℋ Probe} {i : ℋ ℤ} {t : ℋ ℝ}

lemma end_mem (P : ℋ Probe) : Ev (probeEnd ∈ probeWindow P) := by
  have f := ProbeGeometry.flight P
  exact ((f.late _).and f.stop).mono fun h => ⟨h.1.le, h.2.le⟩

lemma detector (P : ℋ Probe) :
    Ev (detAddr P ∈ board.gates ∧ (board.node (detAddr P)).detect) :=
  (PhotoExtra.trace P 0 _ (end_mem P)).here.ok

lemma det_gate (P : ℋ Probe) : Ev (detAddr P ∈ board.gates) :=
  (detector P).mono fun h => h.1

lemma det_nom (hx : (detView i P).has x) : Close x (nominal (.gate (detAddr P)) i) := by
  change K.Bd (-0.85 * qbar) (x - detCenter i P) at hx
  unfold detCenter at hx
  have h := gate_pos (det_gate P) i
  simp only [event_gate] at h
  have : Ladder := Desk.ladder
  vdom [hx, h]

lemma det_clear (hx : (detView i P).has x) : ClearIn x :=
  (clear_gate (det_gate P) i).move (by vdom [det_nom hx])

lemma det_off (hx : (detView i P).has x) : OffAxis x :=
  (Desk.wedge.axis_clear_iff _).mp (det_clear hx).1.axis

/-! ## Probe clearance -/

abbrev d : ℝ := -0.9994 * a

omit [Panel] in
lemma d_lo : -a ≤ d := by unfold d; price only [a_pos]
omit [Panel] in
lemma d_neg : d < 0 := by unfold d; price only [a_pos]

abbrev path [Cur] (P : Probe) (i : ℤ) (t : ℝ) : X 4 :=
  fromPrint false i (Ray.event t (probeRay P t))

/-- In an aperture about the probe ray: compare to the nominal probe
cast, off axis whenever `x` is. -/
structure Glimpse (P : ℋ Probe) (i : ℋ ℤ) (t : ℋ ℝ) (x : ℋ (X 4)) : Prop where
  seen : Ev (t ∈ probeWindow P)
  width : K.Bd d (x - path P i t)

namespace Glimpse

lemma of (ht : Ev (t ∈ probeWindow P))
    (hx : K.Bd (-a) (toPrint false i x - Ray.event t (probeRay P t))) :
    Glimpse P i t x := by
  refine ⟨ht, ?_⟩
  have he := Photo.data.mono fun h => h.from_to false i x
  have lip (y z : ℋ (X 4)) : ordinary.Dom (dist (fromPrint false i y) (fromPrint false i z))
      (dist y z) := by
    simpa only [dist_add_right] using! Desk.wedge.chart_dist_dom Desk.wedge.near_actual
      (y + vertexAt false i) (z + vertexAt false i)
  unfold path
  vdom [lip (toPrint false i x) (Ray.event t (probeRay P t)), hx, he, d_lo]

local notation "B" => probeCast P i
local notation "T" => t + earlyTime i
local notation "V" => Vertex.gate (detAddr P)
local notation "J" => i + probeLag

variable (h : Glimpse P i t x)
include h

lemma here : Cast.Here B T := (PhotoExtra.trace P i t h.seen).here

lemma point : Close x ((B).pt T) := by
  have hp := (PhotoExtra.trace P i t h.seen).point
  change ¬ K.Lo 0 (path P i t - _) at hp
  vdom [hp, h.width, d_neg]

lemma live (ho : OffAxis x) : Cast.Live B T := by
  have hn : Ev (¬ (B).Printing) := by
    evt []; rintro ⟨_, _, h, _⟩; cases h
  exact (Background.spacing.depth.axis h.here hn).mpr
    (Desk.wedge.move_off ho h.point)

lemma det {Q : ℋ Probe} {k : ℋ ℤ} (hx : (detView k Q).has x) : Ev (k = J ∧ Q = P) := by
  have hc : Close ((B).pt T) (nominal (.gate (detAddr Q)) k) := by
    vdom [h.point, det_nom hx]
  exact (Panel.gate (detAddr P) _ J k T h.here (det_gate Q) hc).mono
    fun h => ⟨h.2.symm, detAddr_injective h.1.symm⟩

lemma vector_eq : Ev (X.cons 1 (Ray.rhs stationI 0 (B).u (B).z).1 =
    vector (stationI (nominal V J)) (B).z.2) := by
  obtain ⟨_, _, ha⟩ := Background.spacing.cast_flight h.here.ok
  obtain ⟨_, hr⟩ := station_reg
  evt [ha, hr] with ha hr
  have hg : Ray.Good stationI 0 (B).u (B).z :=
    Ray.good_null.mpr ⟨(hr _).1, len_ne_zero.mp (ne_of_eq_of_ne ha.unit one_ne_zero)⟩
  rw [hg.rhs_fst, ha.launch]
  rfl

/-- The probe chord near detection. It starts precisely at the detector
(in either time direction) and has the reference tangent up to power-small
errors, by tracking after tuning. -/
lemma chord (ht : Close t probeEnd) :
    Trace (stationI (nominal V J)) (event V J) x (t - probeEnd) (B).z.2 d := by
  have he : Ev (path P i probeEnd = event V J) := by
    evt [(ProbeGeometry.flight P).hit] with h
    rw [event_gate]
    exact h i
  refine Trace.of_curve (Background.spacing.cast_unit h.here.ok) (path P i) _ _
    (by vdom [he]) (by vdom [h.width]) ?_
  intro r hr
  have hw : Ev (r ∈ probeWindow P) := by
    evt [hr, end_mem P, h.seen] with hr he ht
    exact uIcc_subset_Icc he ht hr
  simp only [mem_uIcc] at hr
  obtain ⟨v, hv, hc⟩ := (PhotoExtra.trace P i r hw).tangent (by vdom [hr, ht])
  refine ⟨v, 1, by vdom [h.vector_eq, hc], by vdom, ?_⟩
  simpa only [one_smul] using hv

/-- A regular track meeting the probe must be rooted at
the detector (for this cell), and the probe is near its detection time. -/
lemma meeting (ha : CleanCut c p x) : Close t probeEnd ∧ Ev (c.vertex = V) := by
  -- Inside the duct; if within width of a vertex, we have the cell root.
  obtain ⟨hi, hw, hroot⟩ := Panel.slot _ _ _ ha.has ha.near
  obtain ⟨c', s, hf⟩ := (pilot _ ha.out).follow hi
  -- Nominal casts close. Thus an angled encounter near detection.
  have hc : Close (c'.pt s) ((B).pt T) := by vdom [hf.point, h.point]
  obtain ⟨hgap, hv, hv'⟩ := Background.spacing.traffic.probe
    (a := detAddr P) (j := J) hf.track (h.live ha.off) hc
  change Close (c'.pt s) (nominal V J) at hv'
  have hx : Close x (nominal V J) := by vdom [hf.point, hv']
  have ht : Close T (B).u :=
    time_close (x := (B).pt T) (y := nominal V J) (by vdom [hc, hv'])
  have he : Ev (probeEnd + earlyTime i = (B).u) := by
    evt []
    change _ = gateTime + mark J
    rw [mark_add, probeEnd, earlyTime]
    rw [← add_assoc (_ - _), sub_add_cancel, add_right_comm gateTime, add_assoc]
  have ht' : Close t probeEnd := by vdom [ht, he]
  -- Sharpen with the chord argument to get the root.
  change K.Lo 0 (dist (c'.dir s) ((B).dir T)) at hgap
  have hsep : K.Lo 0 (dist (dir p (c.birthEp p) x) (B).z.2) := by
    vdom [hgap, (Background.spacing.cast_base h.here.ok ht).2, hf.angle]
  have hd := (pin hv).narrow hi hx d_lo hw (h.chord ht') hsep (by vdom)
  exact ⟨ht', hroot V J (det_gate P) hd⟩

lemma space : ProbeSpace P i t x where
  det _ _ := h.det
  fir := Ev.not_iff.mpr (no_read h.here h.point)
  bus hx := by
    obtain ⟨_, _, ha⟩ := of_bus hx
    vdom [(h.meeting ha).1]
  strong hx := by
    obtain ⟨_, _, ha, hu⟩ := of_strong hx
    exact Ev.not_iff.mp
      ((hu.and (detector P)).mono fun h => h.1 _ h.2.2)
      (h.meeting ha).2

end Glimpse

theorem result : SensorSpace where
  clear hx := ⟨det_clear hx, (det_clear hx).work (Desk.wedge.ev_punct_subset_work (levEv 20))⟩
  det _ _ _ hx := off_print (det_off hx)
  away hx := by
    apply off_print
    rcases hx with h | h | h
    · obtain ⟨_, _, ha, -⟩ := of_strong h; exact ha.off
    · obtain ⟨_, _, ha⟩ := of_bus h; exact ha.off
    · exact Panel.patch.off _ h
  probe _ _ _ _ ht hx := (Glimpse.of ht hx).space

end Kit.Encounter
end

-- end internal

public section
namespace Ep
open Kit.Encounter -- internal

/-! ## Results -/

theorem sensorSpace : Usually SensorSpace := /-impl-/ by
  filter_upwards [Panel.usually] with e h using result

theorem read_inactive :
    Usually (∀ x : ℋ (X 4), Ev (x ∈ readPatch) → ¬ beamActive x) := /-impl-/ by
  filter_upwards [Panel.usually] with e h
  exact fun _ => inactive

/-- Low and full base metrics agree in powers on the strong locus. -/
theorem strong_base : Usually (strongView.Null (gStar - g0)) := /-impl-/ by
  filter_upwards [Panel.usually] with e h
  refine null_on_cuts fun _ hx => ?_
  obtain ⟨_, _, ha, -⟩ := of_strong hx
  exact ⟨_, _, ha⟩

/-- Low and full base metrics agree in powers on the bus locus. -/
theorem bus_base : Usually (busView.Null (gStar - g0)) := /-impl-/ by
  filter_upwards [Panel.usually] with e h using null_on_cuts (fun _ => of_bus)

end Ep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
