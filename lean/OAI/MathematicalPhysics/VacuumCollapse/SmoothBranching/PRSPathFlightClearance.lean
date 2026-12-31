module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSPathFlightProfile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Node

/-!
# Endpoints and clearance

* Poles: choices on a sky; long-age convergence
* Chord order; echoes; frame stability
* Room for a cleared layout; short separations
* Provides `Flight.API`
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions Ultra.Extensions

/-!
# Ends and pole avoidance

In the presence of the north/south dynamics we prepare three
single-direction exclusions per vertex:
* two past labels must avoid the respective sources;
* a position-space meeting with the sink on the home branch is forbidden.

These are sufficient to preclude arbitrarily long-age competing contacts.
-/

section
namespace PRS
open Stab.Port Geometry Cyl Ultra
open Geometry.Sheet hiding shift
open Bichar hiding shift
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Flight

variable {n p : ℕ} {g : Fabric} {b d : Bool} {u v : Sky} {t s r : ℝ}

/-! ## The sink -/

def gate (g : Fabric) (b : Bool) (s : ℝ) : Sky :=
  let e := (sheet g b).phase s (sink g b s)
  (tx s e.1, e.2)

@[simp] theorem gate_t : (gate g b s).t = s := rfl

theorem gate_phase : (gate g b s).phase = (sheet g b).phase s (sink g b s) :=
  by simp [Sky.phase, gate]

theorem final_eq : finalDir g b t = turnSky (gate g b (-t)) := by
  simp [gate, finalDir, turnSky, Sky.t]

@[simp] theorem final_time : (finalDir g b t).t = t := rfl

theorem At.starts (ha : At g b d u t) (hs : cross g b d u radius ≤ s) :
    (sky g b d u t).ThroughTo (gout d g) disk s := by
  rw [Sky.ThroughTo, sky_t]
  exact ha.through hs

theorem At.state (ha : At g b d u t) (ht : cross g b d u radius ≤ t) :
    Regular (gout d g) (sky g b d u t).1 :=
  (ha.starts ht).livesTo.start.1

end Flight
open Flight

namespace Course
variable {n p : ℕ} {g : Fabric} {b : Bool} (h : Course n p g)
include h

theorem src_orbit (b) : (sheet g b).Orbit (shrink b g) (src g b) :=
  (h.poles b).ns.sourcePole.orbit

theorem orbit (b) : (sheet g b).Orbit (shrink b g) (sink g b) :=
  (h.poles b).ns.sinkPole.orbit

theorem final_gap (b t) :
    (sheet g b).gap (taus (finalDir g b t).1) = 0 := by
  rw [final_eq, turnSky_fst, taus_taus]
  exact (h.valid b).gap_pt (-t) (sink g b (-t))

theorem final_unit (b t) : rad (finalDir g b t).2 = 1 := by
  rw [final_eq, turnSky_snd, rad_neg]
  exact (h.valid b).unit ..

theorem final_miss {z} (hz : Track g b (sp z)) (t) : z ≠ (finalDir g b t).1 := by
  rintro rfl
  have hz' : Track g b (sp (taus (finalDir g b t).1)) := by simpa
  exact hz'.rail.vertex.gap.ne (h.final_gap b t)

variable [ChangeAPI]

theorem final_p (b t s) :
    pRay (gout b g) t (finalDir g b t).phase s = (finalDir g b s).phase := by
  have hp := (in_out g b).pRay_eq ((h.valid b).lives (-t) (sink g b (-t)) (-s))
  rw [(h.valid b).invariant, (h.orbit b).step, neg_neg, neg_neg] at hp
  simpa only [final_eq, turnSky_phase, gate_phase]

theorem final_pos (b t s) :
    ((finalDir g b t).atTime (gout b g) s).1 = (finalDir g b s).1 := by
  have hp : (ray (gout b g) t (finalDir g b t).phase s).1 = (finalDir g b s).phase.1 :=
    by rw [← h.final_p b t s]; rfl
  rw [← Sky.tx_phase, Sky.phase_atTime, final_time, hp]
  exact (finalDir g b s).tx_phase

theorem final [BasinAPI] (b) : FinalLaw g b where
  unit := h.final_unit b
  small t := by simpa [rpos] using h.small_of_gap (h.final_gap b t).le
  through t s := by
    have := (in_out g b).disk_through (sheet_through h.toBasic b (-t) (sink g b (-t)) (-s))
    rw [final_eq, turnSky_phase, gate_phase]
    simpa using! this
  pRay := h.final_p b
  misses hz := h.final_miss hz _
  transverse {u t} hu ht he hh := by
    have U := hu.air h.toBasic
    have ha := U.point ht
    have hs := ha.state ht |>.sliced
    have hn := unit_ne (h.final_unit b t)
    have hp := (linked_of_heading hs ha.ne hn he hh).atTime ha.ne hn (gout b g) u.t
    have hw := hp.event
    rw [ha.atTime (U.before radius_mem).le, sky_vertex, h.final_pos] at hw
    exact h.final_miss hu.track _ hw

end Course

namespace Flight

section Faults

/-! ## Faults -/

/-- Home ray meets the sink generator. -/
structure Hazard (g : Fabric) (b : Bool) (u : Sky) (t : ℝ) : Prop where
  after : cross g b b u radius ≤ t
  eq : (sky g b b u t).1 = (finalDir g b t).1

/-- Label fallback. -/
def Fell (g : Fabric) (d : Bool) (x : Sky) : Prop :=
  (sheet g d).label (shrink d g) x.t x.phase = src g d x.t

def Fault (g : Fabric) (b : Bool) (u : Sky) : Option Bool → Prop
  | none => ∃ t, Hazard g b u t
  | some d => Fell g d (bud g b d u)

variable {n p : ℕ} {g : Fabric} {b d : Bool} {u v : Sky} {t s r : ℝ}

namespace Air
variable (U : Air n p g b u)
include U
variable [BasinAPI] [ChangeAPI]

theorem bud_ne (d) : (bud g b d u).2 ≠ 0 :=
  (U.enterGoes (d := d) le_rfl).livesTo.start.2

theorem bud_disk (d) : (bud g b d u).1 ∈ disk :=
  (U.enterGoes (d := d) le_rfl).start

theorem stamp_fault [RayAPI] [LabelAPI] (h : Course n p g) (d) (s) :
    stamp g d (bud g b d u) s = src g d s ↔ Fault g b u (some d) := by
  let x := bud g b d u
  have ha := U.approaches (b := d) (U.bud_disk d) (U.bud_ne d)
  have hv := (h.valid d).raw
  have hun := (h.ha d).labeling.label_unit ha
  unfold Fault Fell stamp labelAt
  refine ⟨fun he => ?_, by intro e; rw [e, (h.src_orbit d).step]⟩
  have hm := congrArg (fun y => (sheet g d).step (shrink d g) s y x.t) he
  dsimp only [x] at hm
  rw [hv.step_comp, hv.step_self, (h.src_orbit d).step] at hm
  simpa [angle, dir, hun] using hm

theorem safe_iff [RayAPI] [LabelAPI] (h : Course n p g) :
    Safe g b u ↔ ∀ i, ¬Fault g b u i := by
  refine ⟨fun hu i he => ?_, fun he => ⟨U.toOK, ?_, ?_, ?_⟩⟩
  · cases i with
    | none =>
      obtain ⟨t, haz⟩ := he
      exact hu.avoids t haz.after haz.eq
    | some d =>
      rcases side d b with rfl | rfl
      · rw [Fault, bud_wall] at he
        exact hu.self_ne he
      · have hp := (U.stamp_fault h _ (-u.t)).mpr he
        rw [bud_seat] at hp
        exact hu.away_ne hp
  · intro hf
    apply he (some b)
    rw [Fault, bud_wall]
    exact hf
  · intro hf
    apply he (some (!b))
    rw [← U.stamp_fault h _ (-u.t), bud_seat]
    exact hf
  · intro t ht hf
    exact he none ⟨t, ht, hf⟩

omit U [BasinAPI] [ChangeAPI] in
theorem hazard_event (hy : Hazard g b u t) :
    (home g b (turnSky u) (-t)).1 = (sheet g b).pt (-t) (sink g b (-t)) := by
  have e := hy.eq
  rw [sky_home, final_eq, turnSky_fst, turnSky_fst] at e
  exact (Function.Involutive.injective taus_taus) e

omit [ChangeAPI] in
theorem hazard_lt (hy : Hazard g b u t) : t < u.t := by
  by_contra! h
  have hg := U.start.past_inside (neg_le_neg h)
  rw [hazard_event hy, (U.valid b).gap_pt] at hg
  exact lt_irrefl _ hg

omit [ChangeAPI] in
theorem hazard_emit [ArenaAPI] (hy : Hazard g b u t) :
    emit (shrink b g) radius 1 (sp (turnSky u).1)
      ((sheet g b).pt (-t) (sink g b (-t))) = (turnSky u).t := by
  rw [← hazard_event hy]
  exact (U.ha b).emit_eq (.inl rfl) U.cast.rail
    (fore (U.homeGoes hy.after) (neg_le_neg (U.hazard_lt hy).le))

end Air

theorem Linked.turn (h : Linked u v) : Linked (turnSky u) (turnSky v) :=
  ⟨by simp [h.event], by simp [dir_neg, h.dir]⟩

theorem turn_linked_iff : Linked (turnSky u) (turnSky v) ↔ Linked u v :=
  ⟨fun h => by simpa using h.turn, Linked.turn⟩

namespace Cast
variable (H : Cast n p g b u)
include H
variable [BasinAPI] [LabelAPI]

theorem home_inv (h : Course n p g) (hf : Fell g b u) :
    dir u.2 = (sheet g b).skyInv (shrink b g) u.t (sp u.1) (src g b u.t) := by
  refine ((H.ha b).labeling.sky (fun p hp =>
    ⟨(H.ha b).approaches u.t H.start.hd (unit_ne hp), H.vertex.rank p hp⟩)
    (src g b u.t)).2.2 _ H.rd ?_
  refine (label_rescale _ _ _ u.phase H.pos_dil).trans ?_
  rw [show angle (src g b u.t) = src g b u.t from by
    simp [angle, dir, (h.src_orbit b).rad]]
  exact hf

variable [RayAPI] [ChangeAPI]

omit [BasinAPI] [RayAPI] [ChangeAPI] in
theorem mark_normal :
    mark g b u.1 u.t (dir u.2) = awayLabel g b u u.t :=
  congrFun (awayLabel_dilate H.pos_dil g b u) u.t

theorem mark_bij :
    BijOn (mark g b u.1 u.t) {p | rad p = 1} {p | rad p = 1} :=
  sphere_bij (fun _ _ => rad_mark ..)
    (fun _ hp => (H.switch (unit_ne hp)).start.cd_mark u.t)
    (fun _ hp => ((H.switch (unit_ne hp)).view hp).rank)

end Cast

namespace Air
variable [BasinAPI] [ChangeAPI] [LabelAPI] [RayAPI]
variable (U : Air n p g b u)
include U

theorem away_mark (h : Course n p g) (hf : Fault g b u (some (!b))) :
    mark g b (turnSky u).1 (turnSky u).t (dir (turnSky u).2) =
      src g (!b) (turnSky u).t := by
  have hx := (U.stamp_fault h _ (turnSky u).t).mpr hf
  rw [bud_seat] at hx
  exact U.cast.mark_normal.trans hx

theorem unique_fault [ArenaAPI] (h : Course n p g) (V' : Air n p g b v)
    (he : u.1 = v.1) {i} (hu : Fault g b u i) (hv : Fault g b v i) : Linked u v := by
  have he' : (turnSky u).1 = (turnSky v).1 := congrArg taus he
  have et : (turnSky u).t = (turnSky v).t := congrFun he' 0
  apply turn_linked_iff.mp
  cases i with
  | none =>
    obtain ⟨t, ht⟩ := hu
    obtain ⟨s, hs⟩ := hv
    have ets : t = s := by
      rw [← neg_inj]
      apply ((h.ha b).emit_orbit U.cast.rail (h.orbit b)).injective
      beta_reduce
      rw [U.hazard_emit ht, he', V'.hazard_emit hs, et]
    subst s
    exact U.cast.unique_home (U.homeGoes ht.after) (V'.homeGoes hs.after) he'
      ((hazard_event ht).trans (hazard_event hs).symm) (neg_lt_neg (U.hazard_lt ht)).ne'
  | some d =>
    refine ⟨he', ?_⟩
    rcases side d b with rfl | rfl
    · rw [Fault, bud_wall] at hu hv
      rw [U.cast.home_inv h hu, V'.cast.home_inv h hv, et, he']
    · apply U.cast.mark_bij.injOn U.cast.rd V'.cast.rd
      rw [U.away_mark h hu, et, he', V'.away_mark h hv]

end Air

/-! ## Strong comparison in presence of poles -/

end Faults

@[elab_without_expected_type]
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.chart {s x} {t : Hy ℝ} {y : Hy (V 3)}
    (ht : Near (𝓝 s) t) (hy : Near (𝓝 x) y) : Near (𝓝 (tx s x)) (tx t y) :=
  (ht.prodMk hy).map_nhds (continuous_fst.tx continuous_snd).continuousAt

@[elab_without_expected_type]
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.turned {u : Sky} {v : Hy Sky}
    (h : Near (𝓝 u) v) : Near (𝓝 (turnSky u)) (turnSky v) :=
  h.map_nhds (cd_turn (k := 1)).continuous.continuousAt

structure Halcyon (k n p : ℕ) (f : Hy Fabric) (g : Fabric) : Prop
    extends Calm k n p f g where
  model : Course n p g

namespace Halcyon
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} (H : Halcyon k n p f g)
include H
variable {b d : Bool} {u : Sky} {v : Hy Sky} {s : ℝ} {t : Hy ℝ}
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI] [DynamicsAPI]

theorem gate_near (b) (ht : Near (𝓝 s) t) :
    Near (𝓝 (gate g b s)) (gate f b t) := by
  have hs := (H.matching.near_poles H.model b ht).2
  have hz := (H.model.orbit b).rad s
  have hy := H.state b (aligned_of_near ht p) hz hs
  have han := hs.map_nhds (contDiffAt_angle (k := 1) (unit_ne hz)).continuousAt
  exact (ht.chart (hy.fst.smul han)).prodMk hy.snd

theorem final_near (b) (ht : Near (𝓝 s) t) :
    Near (𝓝 (finalDir g b s)) (finalDir f b t) := by
  simp only [final_eq]
  exact (H.gate_near b ht.neg).turned

variable [ChangeAPI] [LabelAPI] [LensAPI]

theorem target : Ev (Course n p f) := H.course H.model

end Halcyon

structure Wake (k n p : ℕ) (f : Hy Fabric) (g : Fabric) (b : Bool) (v : Hy Sky) (u : Sky) : Prop
    extends Halcyon k n p f g where
  ok : OK g b u
  hv : Near (𝓝 u) v

theorem Halcyon.wake {k n p : ℕ} {f : Hy Fabric} {g : Fabric} {b} {u} {v : Hy Sky}
    (H : Halcyon k n p f g) (hu : OK g b u) (hv : Near (𝓝 u) v) :
    Wake k n p f g b v u := ⟨H, hu, hv⟩

namespace Wake
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric}
  {b d : Bool} {u : Sky} {v : Hy Sky} {s : ℝ} {t : Hy ℝ} (U : Wake k n p f g b v u)
include U

theorem fly : Air n p g b u := U.ok.air U.basic

variable [BasinAPI] [ChangeAPI]

theorem bud_near (d) : Near (𝓝 (bud g b d u)) (bud f b d v) := by
  rcases side d b with rfl | rfl
  · simp only [bud_wall]
    exact U.hv.turned
  · simp only [bud_seat]
    exact (U.strong.seatC U.fly.start).near U.hv.turned

theorem rim (d) : Near (𝓝 (cross g b d u radius)) (cross f b d v radius) :=
  U.cross_near U.fly U.hv d radius_mem

theorem sky_near (hs : cross g b d u radius ≤ s) (ht : Near (𝓝 s) t) :
    Near (𝓝 (sky g b d u s)) (sky f b d v t) := by
  have h := (U.strong.skyC U.fly hs).near (U.hv.prodMk ht)
  exact h

variable [RayAPI] [TransferAPI] [GentleTransferAPI] [LabelAPI] [LensAPI]

theorem ev_fly : Ev (Air n p f b v) := U.air U.fly U.hv

theorem bud_in (d) : Ev ((bud f b d v).1 ∈ disk) :=
  U.ev_fly.mono fun h => h.bud_disk _

end Wake

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.sandwich {a b : ℝ} {x y z : Hy ℝ}
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y) (hz : Ev (x ≤ z)) (hz' : Ev (z ≤ y)) :
    ∃ c, Near (𝓝 c) z := by
  have h : Ev (z ∈ Icc (a-1) (b+1)) := by
    filter_upwards [hx.ev (le_mem_nhds (show a-1 < a by linarith)),
      hy.ev (ge_mem_nhds (show b < b+1 by linarith)), hz, hz']
      with i hx hy hz hz' using ⟨hx.trans hz, hz'.trans hy⟩
  obtain ⟨c, -, hc⟩ := isCompact_Icc.exists_near h
  exact ⟨c, hc⟩

namespace Wake
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric}
  {b d : Bool} {u : Sky} {v : Hy Sky} {s : ℝ} {t : Hy ℝ} (U : Wake k n p f g b v u)
include U

variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI] [DynamicsAPI]

theorem fault {i} (he : Ev (Fault f b v i)) : Fault g b u i := by
  cases i with
  | none =>
    obtain ⟨t, ht⟩ := ev_exists.mp he
    have hb := ht.mono Hazard.after
    obtain ⟨s, hs⟩ := (U.rim b).sandwich U.hv.sky_t hb
      ((U.ev_fly.and ht).mono fun h => (h.1.hazard_lt h.2).le)
    have hs' := (U.rim b).le hs hb
    exact ⟨s, hs', (U.sky_near hs' hs).fst.eq_of_eq (U.final_near b hs).fst
      (ht.mono Hazard.eq)⟩
  | some d =>
    have hl := (U.matching.tail (b := d) (U.fly.bud_ne d) (U.bud_near d) (U.bud_in d)).label
    have hp := (U.matching.near_poles U.model d (U.bud_near d).sky_t).1
    exact hl.eq_of_eq hp he

theorem safe (hu : Safe g b u) : Ev (Safe f b v) := by
  have hn : Ev (∀ i, ¬Fault f b v i) :=
    eventually_all.mpr fun i => ev_not.mpr fun he =>
      (U.fly.safe_iff U.model).mp hu i (U.fault he)
  filter_upwards [U.ev_fly, U.target, hn] with i h hg hn
  exact (h.safe_iff hg).mpr hn

end Wake

theorem Aligned.neg {p s} {t : Hy ℝ} (ha : Aligned p t s) : Aligned p (-t) (-s) := by
  obtain ⟨j, hj⟩ := ha
  refine ⟨-j, hj.neg.congr ?_⟩
  refine Ev.of_forall ?_
  intro
  rw [neg_mul, shift_neg]
  ring

namespace Wake
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric}
  {b d : Bool} {u : Sky} {v : Hy Sky} {s : ℝ} {t : Hy ℝ} (U : Wake k n p f g b v u)
include U
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI]

theorem ends_near (hu : Safe g b u) (d) (ht : Near atTop t) (ha : Aligned p t s) :
    Near (𝓝 (finalDir g d s).phase) (normed (sky f b d v t).phase) := by
  have hn : ¬ Fell g d (bud g b d u) := (U.fly.safe_iff U.model).mp hu (some d)
  have hend := U.ends U.model d (U.fly.bud_ne d) hn (U.bud_near d) (U.bud_in d)
    (ht.map tendsto_neg_atTop_atBot) ha.neg
  simp only [final_eq, turnSky_phase, gate_phase]
  refine (hend.map_nhds turnP.continuous.continuousAt).congr ?_
  apply Ev.of_forall
  intro
  rw [sky_bud, turnSky_phase, normed_turnP, home, Sky.phase_atTime, pRay]

theorem ends_pos (hu : Safe g b u) (d) (ht : Near atTop t) (ha : Aligned p t s) :
    Near (𝓝 (sp (finalDir g d s).1)) (sp (sky f b d v t).1) :=
  (U.ends_near hu d ht ha).fst

end Wake

theorem shift_unlimited {p : ℕ} (hp : 0 < p) {j : Hy ℤ} (hj : Near atTop j) :
    Near atTop (shift (j*p)) := by
  simp only [shift, Int.cast_mul, Int.cast_natCast]
  have hc := hj.map (tendsto_intCast_atTop_atTop (R := ℝ))
  exact (hc.tendsto.atTop_mul_const (by positivity)).atTop_mul_const
    (Real.log_pos (by norm_num))

namespace Halcyon
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} (H : Halcyon k n p f g)
include H
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI]

theorem ends_slice {b u} (hu : Safe g b u) {v : Hy Sky} (hv : Near (𝓝 u) v)
    (d) (j : Hy ℤ) (hj : Near atTop j) {s} {t : Hy ℝ} (ht : Near (𝓝 s) (t - shift (j*p))) :
    Near (𝓝 (finalDir g d s).phase) (normed (sky f b d v t).phase) := by
  have hl : Near atTop t := by
    simpa using! ht.tendsto.add_atTop (shift_unlimited H.basic.pos hj)
  exact (H.wake hu.toOK hv).ends_near hu d hl ⟨j, ht⟩

theorem safe [DynamicsAPI] {b u} (hu : Safe g b u) {v : Hy Sky} (hv : Near (𝓝 u) v) :
    Ev (Safe f b v) :=
  (H.wake hu.toOK hv).safe hu

end Halcyon
end Flight
end PRS
end

/-!
# Flight laws

Timelike chord order, outward-ray meetings, and echo action; auxiliary facts
on their stability as courses vary. PRS IV.
-/

section
namespace PRS
open Stab.Port Geometry Cyl Ultra
open Geometry.Sheet hiding shift
open Bichar hiding shift
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Flight

/-! ## Chords -/

theorem vel_flat {c : ℝ → V 4} {v t} (h : HasDerivAt c v t) :
    SmoothBranching.vel (flat 4) c t = v := by
  let K : V 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let D := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v).comp K
  have hd : HasFDerivAt (inCharts line (flat 4) c t (c t)) D (line.chart t t) :=
    h.hasFDerivAt.comp _ K.hasFDerivAt
  rw [SmoothBranching.vel, jac, hd.fderiv]
  calc
    _ = (matCL 4 1 ((matCL 4 1).symm D)) (Pi.single 0 1) := by
      change _ = (matCL 4 1).symm D *ᵥ Pi.single 0 1
      simp
    _ = v := by simp [D, K]

theorem cd_flat {c : ℝ → V 4} {k} (h : ContDiff ℝ k c) (t) :
    CdAt line (flat 4) k c t :=
  ⟨h.continuous.continuousAt.continuousWithinAt,
   fun _ _ _ _ => (h.comp
     ((ContinuousLinearMap.proj (0 : Fin 1) : V 1 →L[ℝ] ℝ).contDiff)).contDiffAt.contDiffWithinAt⟩

theorem convex_disk : Convex ℝ disk := by
  intro x hx y hy a b ha hb hab
  change rad _ ≤ _
  rw [sp_add, sp_smul, sp_smul]
  apply (rad_add_le ..).trans
  rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc
    _ ≤ a * radius + b * radius := add_le_add
      (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = _ := by rw [← add_mul, hab, one_mul]

variable {n p : ℕ} {g : Fabric} {b d : Bool} {u v : Sky} {t s r : ℝ}
variable {x y z : V 4}

@[simp] theorem taus_disk : taus x ∈ disk ↔ x ∈ disk := by simp [disk]

theorem Track.inside (hx : Track g b (sp x)) (h : Course.Basic n p g) :
    x ∈ disk :=
  (h.small_of_gap hx.rail.vertex.gap.le).le.trans (by norm_num [radius])

theorem Track.vertical (hx : Track g b (sp x)) :
    (Cone.ofSlice (gout b g x)).time (tx 1 0) := by
  rw [(out_in ..).timelike]
  have k : Track g b (sp (taus x)) := by simpa
  simpa [← tx_neg] using k.rail.vertex.time

theorem Chord.inset (hx : Chord g b x y) (h : Course.Basic n p g) :
    segment ℝ x y ⊆ disk :=
  convex_disk.segment_subset (hx.track.inside h) (hx.track'.inside h)

theorem Chord.chrono (hx : Chord g b x y) (h : Course.Basic n p g) :
    Chrono g b (taus y) (taus x) := by
  let c := (AffineMap.lineMap y x : ℝ →ᵃ[ℝ] V 4)
  have hc {t} (ht : t ∈ Icc (0:ℝ) 1) : c t ∈ segment ℝ x y :=
    by rw [segment_symm]; exact lineMap_mem_segment ℝ y x ht
  refine ⟨fun t => taus (c t), Lor.TimelikeOn.of_vel ?_ ?_, ?_, by simp [c], by simp [c]⟩
  · have hc' : ContDiff ℝ 1 c := by
      change ContDiff ℝ 1 (fun t => c t)
      simp only [c, AffineMap.lineMap_apply_module]
      fun_prop
    exact fun t _ => cd_flat (tausCLM.contDiff.comp hc') t
  · intro t ht
    have hd : HasDerivAt (fun s => taus (c s)) (taus (x-y)) t :=
      tausCLM.hasFDerivAt.comp_hasDerivAt _ AffineMap.hasDerivAt_lineMap
    rw [vel_flat hd, ← neg_sub y x, taus_neg]
    exact ((out_in g b).timelike ..).mp (hx.timelike _ (hc ht))
  · rw [shell_eq_disk]
    exact fun _ ht => taus_disk.mpr (hx.inset h (hc ht))

theorem Earlier.chrono [ArenaAPI] (hx : Earlier g b x y) (h : Course.Basic n p g) :
    Chrono g b (taus y) (taus x) := by
  induction hx with
  | single c => exact c.chrono h
  | tail _ c ih =>
    exact Deck.chron_chain ⟨h, by simpa using c.track'⟩ (c.chrono h) ih

/-! ## Meetings after turning -/

theorem Air.duo [ArenaAPI] (U : Air n p g b u) (V' : Air n p g b v)
    (hc : Earlier g b u.1 v.1) : Duo n p g b (turnSky v) (turnSky u) :=
  ⟨V'.cast, U.cast, neg_lt_neg hc.lt, hc.chrono U.toBasic⟩

theorem Meet.shrink {c} (h : Meet g b c d u v t) :
    (home g d (bud g b d u) (-t)).1 = (home g d (bud g c d v) (-t)).1 := by
  simpa [sky_bud] using congrArg taus h.eq

namespace Air
variable (U : Air n p g b u) (V' : Air n p g b v)
include U V'
variable [BasinAPI]

theorem clash (h : Hit g b u v t) : Clash g b (turnSky v) (turnSky u) (-t) :=
  ⟨V'.homeGoes h.right, U.homeGoes h.left, by simpa only [bud_wall] using h.symm.shrink⟩

variable [ArenaAPI] [ChangeAPI]

theorem origin (hc : Earlier g b u.1 v.1) (h : Meet g b b d u v t) : d = b := by
  rcases side d b with h | rfl
  · exact h
  exact (V'.cast.away_exclusive U.cast (hc.chrono U.toBasic) (reached h.right)
    (reached h.left) (by simpa only [bud_seat] using! h.symm.shrink)).elim

theorem contact (hc : Earlier g b u.1 v.1) (h : Hit g b u v t) :
    Contact g b u v t := by
  have D := U.duo V' hc
  have c := U.clash V' h
  have l : u.t < t := neg_lt_neg_iff.mp (D.between c).2
  have k := U.point h.left
  have k' := V'.point h.right
  have ht := (U.before radius_mem).trans l
  refine ⟨⟨l, neg_lt_neg_iff.mp (D.between c).1⟩, fun he => D.angle c ?_, ⟨ht, ?_⟩,
    fun hs => neg_injective (D.unique_time (U.clash V' hs) c)⟩
  · have hs := linked_of_heading (k.state h.left).sliced k.ne k'.ne h.eq he
    simpa [sky_home] using hs.turn.symm
  · rwa [← k'.rad_lt_iff radius_mem, ← h.eq, k.rad_lt_iff radius_mem]

theorem linked (he : u.1 = v.1) (h : Meet g b b d u v t) (ht : d = b → t ≠ u.t) :
    Linked u v := by
  apply turn_linked_iff.mp
  rcases side d b with h' | rfl
  · subst d
    exact U.cast.unique_home (U.homeGoes h.left) (V'.homeGoes h.right)
      (congrArg taus he) (U.clash V' h).eq.symm (neg_injective.ne (ht rfl))
  · exact U.cast.unique_away V'.cast (congrArg taus he) (reached h.left) (reached h.right)
      (by simpa only [bud_seat] using! h.shrink)

end Air

/-! ## Echoes -/

@[simp] theorem sp_day (x : V 4) (T) : sp (x + tx T 0) = sp x := by simp [sp_add]
theorem OK.shift (hu : OK g b u) (T) : OK g b (u.shift T) :=
  ⟨by simpa [Sky.shift] using hu.track, hu.ne⟩

structure Day (n p : ℕ) (g : Fabric) (T : ℝ) : Prop where
  h : Course n p g
  tick : ∃ j : ℤ, T = shift (j*p)

theorem day (h : Course n p g) (j : ℤ) : Day n p g (shift (j*p)) := ⟨h, j, rfl⟩

namespace Day
variable {T : ℝ} (D : Day n p g T)
include D

theorem neg : Day n p g (-T) := by
  obtain ⟨j, rfl⟩ := D.tick
  rw [← shift_neg, ← neg_mul]
  exact day D.h _

theorem echo : Translate n p g g T :=
  let ⟨_, he⟩ := D.tick
  he.symm ▸ echoShift D.h.toBasic _

theorem metric (b x) : gout b g (x + tx T 0) = gout b g x := by
  have e := (congrFun (D.neg.echo.metric b) (taus x)).symm
  rw [gout_eq, gout_eq, taus_add, taus_tx]
  exact congrArg (fun m => pull m tausMat) e

theorem chord (c : Chord g b x y) :
    Chord g b (x + tx T 0) (y + tx T 0) := by
  refine ⟨by simpa using c.track, by simpa using c.track', by simpa using c.lt, ?_⟩
  rw [segment_eq_image', add_sub_add_right_eq_sub]
  rintro _ ⟨r, hr, rfl⟩
  dsimp only
  rw [add_right_comm, D.metric]
  exact c.timelike _ (by rw [segment_eq_image']; exact ⟨r, hr, rfl⟩)

theorem earlier (c : Earlier g b x y) :
    Earlier g b (x + tx T 0) (y + tx T 0) := by
  induction c with
  | single c => exact .single (D.chord c)
  | tail _ c ih => exact .tail ih (D.chord c)

theorem source (b) : Function.Periodic (src g b) T :=
  let ⟨_, he⟩ := D.tick
  he.symm ▸ per_int (D.h.poles b).q_period _

theorem drain (b) : Function.Periodic (sink g b) T :=
  let ⟨_, he⟩ := D.tick
  he.symm ▸ per_int (D.h.poles b).r_period _

theorem start (hu : OK g b u) : Start n p g b (turnSky u) :=
  (hu.air D.h.toBasic).start

variable [BasinAPI]

theorem cut (hu : OK g b u) (d) (hr : r ∈ collar) :
    cross g b d (u.shift T) r = cross g b d u r + T := by
  have h := D.start hu
  rcases side d b with rfl | rfl
  · rw [cross_home, turn_shift, D.neg.echo.pass_eq h hr, neg_add, neg_neg, cross_home]
  · rw [cross_away, turn_shift, D.neg.echo.awayPass_eq h hr, neg_add, neg_neg, cross_away]

theorem viz (hu : OK g b u) (d t) :
    sky g b d (u.shift T) (t + T) = (sky g b d u t).shift T := by
  have h := D.start hu
  rcases side d b with rfl | rfl
  · rw [sky_home, sky_home, turn_shift, neg_add, D.neg.echo.home_eq, turn_shift, neg_neg]
  · rw [sky_away, sky_away, turn_shift, neg_add, D.neg.echo.away_eq h, turn_shift, neg_neg]

theorem last (b t) : finalDir g b (t+T) = (finalDir g b t).shift T := by
  have e : (sheet g b).phase (-t + -T) = (sheet g b).phase (-t) := by
    ext1
    rw [← shift_phase, ← D.neg.echo.sheet_eq]
  simp +unfoldPartialApp only [finalDir, neg_add, D.neg.drain b (-t), e, Sky.shift,
    ← tx_add, add_zero]

theorem safe (hu : Safe g b u) : Safe g b (u.shift T) where
  toOK := hu.toOK.shift T
  self_ne := by
    rw [selfLabel, turn_shift, Sky.phase_shift, Sky.t_shift, neg_add, D.neg.source b]
    have e := D.neg.echo.label_eq b (turnSky u)
    exact e.trans_ne hu.self_ne
  away_ne := by
    rw [turn_shift, Sky.t_shift, neg_add, D.neg.source, D.neg.echo.awayLabel_eq (D.start hu.toOK)]
    exact hu.away_ne
  avoids t := by
    obtain ⟨t, rfl⟩ : ∃ s, t = s+T := ⟨t-T, by ring⟩
    rw [D.cut hu.toOK _ radius_mem, D.viz hu.toOK, D.last]
    simpa [Sky.shift] using hu.avoids t

theorem meet {c} (hu : OK g b u) (hv : OK g c v) (h : Meet g b c d u v t) :
    Meet g b c d (u.shift T) (v.shift T) (t+T) where
  left := by rw [D.cut hu d radius_mem]; simpa using h.left
  right := by rw [D.cut hv d radius_mem]; simpa using h.right
  eq := by rw [D.viz hu, D.viz hv]; simp [Sky.shift, h.eq]

end Day

/-! ## Node frame -/

open Stab.Port.Node hiding shift

section
variable {l m : Met} {a a' : Node}

/-- Node data agree locally (including metric). -/
structure Twin (l m : Met) (a a' : Node) : Prop where
  data : a.2 = a'.2
  metric : l a.event = m a'.event

namespace Twin
variable (H : Twin l m a a')
include H

theorem pole_eq : a.pole l = a'.pole m := by rw [pole, pole, H.metric, Node.p, H.data]; rfl

theorem ref_eq : a.reference l = a'.reference m := by
  rw [reference, reference, H.pole_eq, H.data]

theorem valid (ha : a.Valid l) : a'.Valid m :=
  ⟨by rw [Node.p, ← H.data]; exact ha.p_ne, H.ref_eq.symm.trans_ne ha.reference_ne⟩

theorem mat_eq : a.mat l 0 = a'.mat m 0 := by
  simp [mat, rot, H.metric, H.pole_eq, H.ref_eq]

theorem mom : (a.spot l 0).2 = (a'.spot m 0).2 := by simp [Node.spot, momentum, H.mat_eq]

end Twin
end

/-- Unnormalized pole. -/
def tip (m : Met) (a : Node) : V 3 := -((Node.base (m a.event))ᵀ *ᵥ a.p)

theorem tip_ne {m : Met} {a : Node} (hs : Sliced (m a.event)) (ha : a.p ≠ 0) :
    tip m a ≠ 0 := by
  unfold tip
  open _root_.Matrix in exact neg_ne_zero.mpr (mulVec_ne_zero
    (mulVec_injective_iff_det_ne.mpr (by simpa using Node.base_det hs)) ha)

theorem launch_eq {a : Node} (hs : Sliced (gout b g a.event))
    (ha : a.Valid (gout b g)) :
    launch g b a = (a.event, (rad (tip (gout b g) a))⁻¹ • a.p) := by
  let m : Met := fun _ => gout b g a.event
  have t : Twin (gout b g) m a a := ⟨rfl, rfl⟩
  have h : a.Good m := ⟨t.valid ha, .of_forall fun _ => ⟨contDiffAt_const, hs⟩⟩
  exact Prod.ext (launch_event ..) (t.mom.trans (congrArg Prod.snd h.spot_zero_eq))

namespace Day
variable {T : ℝ} (D : Day n p g T)
include D

theorem twin (b a) : Twin (gout b g) (gout b g) a (a.shift T) :=
  ⟨rfl, (D.metric b a.event).symm⟩

theorem fire (b a) : launch g b (a.shift T) = (launch g b a).shift T :=
  Prod.ext (by simp [Sky.shift]; rfl) (D.twin b a).mom.symm

variable [BasinAPI]

theorem node {a} (ha : SafeNode g b a) : SafeNode g b (a.shift T) :=
  ⟨(D.twin b a).valid ha.valid, by rw [D.fire]; exact D.safe ha.safe⟩

theorem law : EchoLaw g T where
  cross hu d _ := D.cut hu d
  sky hu d t _ := D.viz hu d t
  safe := D.safe
  earlier := D.earlier
  node := D.node
  launch _ := D.fire ..

end Day

theorem all_laws [ArenaAPI] [BasinAPI] [ChangeAPI] (h : Course n p g) : Laws g p where
  vertical := Track.vertical
  profile hu := (hu.air h.toBasic).profile
  final := h.final
  echo k := (day h k).law
  contact hu hv := (hu.air h.toBasic).contact (hv.air h.toBasic)
  unique hu hv he hm ht := dilate_of_dir hu.ne hv.ne
    ((hu.air h.toBasic).linked (hv.air h.toBasic) he hm ht).dir
  high j hj _ _ hu := (hu.air h.toBasic).higher j hj

theorem sliced_disk (h : Course.Basic n p g) (b) (hx : x ∈ disk) : Sliced (gout b g x) :=
  (out_in ..).sliced (h.sliced (taus_disk.mpr hx))

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.space {x : V 4} {x' : Hy (V 4)} (hx : Near (𝓝 x) x') :
    Near (𝓝 (sp x)) (sp x') :=
  hx.map ((spCLM 3).continuous.tendsto x)

end Flight
namespace Flight

/-! ## Stability of chords -/

namespace Halcyon
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} (H : Halcyon k n p f g)
include H
variable {b : Bool} {x y : V 4} {x' y' : Hy (V 4)}

theorem sliced (b) (hx : x ∈ disk) : Sliced (gout b g x) := sliced_disk H.basic b hx

theorem gout_near (b) (hx : x ∈ disk) (hx' : Near (𝓝 x) x') :
    Near (𝓝 (gout b g x)) (gout b f x') := by
  have hxτ := hx'.map (tausCLM.continuous.tendsto x)
  have hm := (H.strong.metric b _ (disk_subset (taus_disk.mpr hx))).near hxτ
  have hc : Continuous (fun m : Mat 4 4 => pull m tausMat) := by unfold pull; fun_prop
  simp only [gout_eq]
  exact hm.map (hc.tendsto _)

theorem time (hx : x ∈ disk) (ht : (Cone.ofSlice (gout b g x)).time y)
    (hx' : Near (𝓝 x) x') (hy' : Near (𝓝 y) y') :
    Ev ((Cone.ofSlice (gout b f x')).time y') := by
  have hc : Continuous (fun z : Mat 4 4 × V 4 => bil z.1 z.2 z.2) := by unfold bil; fun_prop
  exact ((((H.gout_near b hx hx').prodMk hy').map (hc.tendsto _)).ev_lt (.const _) ht.1).and
    ((Near.const _).ev_lt (hy'.apply 0) ht.2)

omit H in
theorem segment_limit (hx' : Near (𝓝 x) x') (hy' : Near (𝓝 y) y') {z : Hy (V 4)}
    (hz : Ev (z ∈ segment ℝ x' y')) : ∃ w ∈ segment ℝ x y, Near (𝓝 w) z := by
  simp only [segment_eq_image'] at *
  obtain ⟨r, hr⟩ := ev_exists.mp hz
  obtain ⟨s, hs, hs'⟩ := isCompact_Icc.exists_near (hr.mono And.left)
  exact ⟨_, ⟨s, hs, rfl⟩, (hx'.add (hs'.smul (hy'.sub hx'))).congr (hr.mono And.right)⟩

variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI]

theorem chord_of (hx : Track g b (sp x)) (hy : Track g b (sp y))
    {a} (ht : ∀ z ∈ segment ℝ x y, (Cone.ofSlice (gout b g z)).time a)
    (hx' : Near (𝓝 x) x') (hy' : Near (𝓝 y) y') {a' : Hy (V 4)} (ha' : Near (𝓝 a) a')
    (he : Ev (∃ r : ℝ, 0 < r ∧ y' - x' = r • a')) :
    Ev (Chord f b x' y') := by
  have h : Ev (∀ z ∈ segment ℝ x' y', (Cone.ofSlice (gout b f z)).time (y'-x')) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨w, hw, hz⟩ := segment_limit hx' hy' hz
    have hw' := convex_disk.segment_subset (hx.inside H.basic) (hy.inside H.basic) hw
    filter_upwards [H.time hw' (ht w hw) hz ha', he] with i ha ⟨r, hr, he⟩
    rw [he]
    refine ⟨?_, mul_pos hr ha.2⟩
    rw [bil_smul_left, bil_smul_right]
    exact mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg hr ha.1)
  filter_upwards [H.track hx hx'.space, H.track hy hy'.space, h] with i hx hy h
  exact ⟨hx, hy, sub_pos.mp (h _ (left_mem_segment ..)).2, h⟩

theorem chord (c : Chord g b x y) (hx : Near (𝓝 x) x') (hy : Near (𝓝 y) y') :
    Ev (Chord f b x' y') :=
  H.chord_of c.track c.track' c.timelike hx hy (hy.sub hx)
    (.of_forall ⟨1, one_pos, (one_smul ..).symm⟩)

theorem earlier (c : Earlier g b x y) (hx : Near (𝓝 x) x') (hy : Near (𝓝 y) y') :
    Ev (Earlier f b x' y') := by
  induction c generalizing y' with
  | single c => exact (H.chord c hx hy).mono Chord.earlier
  | tail _ c ih =>
    filter_upwards [ih (.const _), H.chord c (.const _) hy] with i h hy
    exact .tail h hy

theorem tiptoe (hx : Track g b (sp x)) (hx' : Near (𝓝 x) x') (hy' : Near (𝓝 x) y')
    {a} (ht : (Cone.ofSlice (gout b g x)).time a) {a' : Hy (V 4)} (ha' : Near (𝓝 a) a')
    (he : Ev (∃ r : ℝ, 0 < r ∧ y' - x' = r • a')) :
    Ev (Chord f b x' y') :=
  H.chord_of hx hx (by simpa using ht) hx' hy' ha' he

end Halcyon

/-! ## Stability of the frame -/

structure Pointed (k n p : ℕ) (f : Hy Fabric) (g : Fabric)
    (b : Bool) (v : Hy Node) (a : Node) : Prop extends Halcyon k n p f g where
  line : Track g b (sp a.event)
  ne : a.p ≠ 0
  hv : Near (𝓝 a) v

namespace Pointed
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric}
  {b : Bool} {v : Hy Node} {a : Node} (H : Pointed k n p f g b v a)
include H

theorem disk : a.event ∈ Flight.disk := H.line.inside H.basic

theorem sliced : Sliced (gout b g a.event) := H.toHalcyon.sliced b H.disk

theorem tip_near : Near (𝓝 (tip (gout b g) a)) (tip (gout b f) v) := by
  have hc : Continuous (fun z : Mat 3 3 × V 3 => -(z.1ᵀ *ᵥ z.2)) := by fun_prop
  exact (((H.gout_near b H.disk H.hv.fst).map
    (Node.cd_base H.sliced).continuousAt).prodMk H.hv.snd.fst).map (hc.tendsto _)

theorem tip_ne : tip (gout b g) a ≠ 0 := Flight.tip_ne H.sliced H.ne

theorem pole : Near (𝓝 (a.pole (gout b g))) (v.pole (gout b f)) :=
  H.tip_near.map (contDiffAt_dir (k := 1) H.tip_ne).continuousAt

theorem reference : Near (𝓝 (a.reference (gout b g))) (v.reference (gout b f)) := by
  have hc : Continuous (fun z : V 3 × V 3 => z.2 - (z.1 ⬝ᵥ z.2) • z.1) := by fun_prop
  exact (H.pole.prodMk H.hv.snd.snd).map (hc.tendsto _)

theorem valid (ha : a.Valid (gout b g)) : Ev (v.Valid (gout b f)) := by
  filter_upwards [H.hv.snd.fst.ev_ne (.const 0) H.ne,
    H.reference.ev_ne (.const 0) ha.reference_ne] with i h k using ⟨h, k⟩

variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI] [DynamicsAPI]

theorem go (ha : a.Valid (gout b g)) : Near (𝓝 (launch g b a)) (launch f b v) := by
  rw [launch_eq H.sliced ha]
  apply (H.hv.fst.prodMk (((H.tip_near.map (continuous_rad.tendsto _)).inv
    (rad_pos_iff.mpr H.tip_ne).ne').smul H.hv.snd.fst)).congr
  filter_upwards [H.valid ha, H.target, H.track H.line H.hv.fst.space] with i ha h hx
  exact (launch_eq (sliced_disk h.toBasic b (hx.inside h.toBasic)) ha).symm

end Pointed

namespace Halcyon
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} (H : Halcyon k n p f g)
include H
variable {b : Bool} {a : Node} {v : Hy Node}

theorem pointed (ha : SafeNode g b a) (hv : Near (𝓝 a) v) :
    Pointed k n p f g b v a :=
  ⟨H, ha.track, ha.valid.p_ne, hv⟩

variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI] [DynamicsAPI]

theorem go (ha : SafeNode g b a) (hv : Near (𝓝 a) v) :
    Near (𝓝 (launch g b a)) (launch f b v) :=
  (H.pointed ha hv).go ha.valid

theorem node (ha : SafeNode g b a) (hv : Near (𝓝 a) v) : Ev (SafeNode f b v) := by
  filter_upwards [(H.pointed ha hv).valid ha.valid, H.safe ha.safe (H.go ha hv)]
    with i h k using ⟨h, k⟩

end Halcyon
end Flight
end PRS
end

/-!
# Clearance

Stability of non-contact under varying course and varying launch; compactness of
contact times; impermissibility of contacts at large offsets; short timelike separations.
PRS IV.
-/

section
namespace PRS
open Stab.Port Geometry Cyl Ultra
open Geometry.Sheet hiding shift
open Bichar hiding shift
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Flight

/-! ## Contact times -/

section
variable {n p : ℕ} {g : Fabric} {b d : Bool} {u v : Sky} {t s r : ℝ}

theorem Air.mix [BasinAPI] (V' : Air n p g (!b) v) (h : Meet g b (!b) (!b) u v t) :
    Mix g b (turnSky u) (turnSky v) (-t) :=
  ⟨reached h.left, V'.homeGoes h.right,
   by simpa only [bud_seat, bud_wall] using! h.shrink⟩

theorem Air.locate [ArenaAPI] [BasinAPI] [ChangeAPI] {c} (U : Air n p g b u) (V' : Air n p g c v)
    (he : b = c → Earlier g b u.1 v.1)
    (h : Meet g b c d u v t) :
    (d = b ∧ t < u.t) ∨ (d = c ∧ t < v.t) := by
  rcases side c b with rfl | rfl
  · have := U.origin V' (he rfl) h
    subst d
    exact .inr ⟨rfl, (U.contact V' (he rfl) h).between.2⟩
  rcases side d b with h' | rfl
  · subst d
    left
    apply And.intro rfl
    have UU : Air n p g (!(!b)) u := by simpa
    exact neg_lt_neg_iff.mp ((UU.mix (by simpa using h.symm)).later V'.cast UU.cast)
  · exact .inr ⟨rfl, neg_lt_neg_iff.mp ((V'.mix h).later U.cast V'.cast)⟩

end

def DisjointRay (g : Fabric) (b c : Bool) (u v : Sky) : Prop :=
  ∀ d t, ¬ Meet g b c d u v t

theorem DisjointRay.symm {g b c u v} (h : DisjointRay g b c u v) :
    DisjointRay g c b v u :=
  fun _ _ h' => h _ _ h'.symm

theorem ext_tx {x y : V 4} (h : x 0 = y 0) (k : sp x = sp y) : x = y := by
  rw [← tx_sp x, h, k, tx_sp]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.le_unlimited {a} {x y : Hy ℝ}
    (hx : Near (𝓝 a) x) (hy : Near atTop y) : Ev (x ≤ y) := by
  filter_upwards [hx.ev (ge_mem_nhds (lt_add_one a)), hy.eventually_ge_atTop (a+1)]
    with i hx hy using hx.trans hy

namespace Wake
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} {b c d : Bool}
  {u v : Sky} {u' v' : Hy Sky} {t : Hy ℝ}
  (U : Wake k n p f g b u' u) (W : Wake k n p f g c v' v)
include U W
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI] [ArenaAPI]

theorem meet (he : Ev (b = c → Earlier f b u'.1 v'.1))
    (h : Ev (Meet f b c d u' v' t)) :
    ∃ s, Near (𝓝 s) t ∧ Meet g b c d u v s := by
  have hb : Ev (t ≤ max u'.t v'.t) := by
    filter_upwards [U.ev_fly, W.ev_fly, he, h] with i U W he h
    exact le_max_iff.mpr ((U.locate W he h).imp (fun h => h.2.le) (fun h => h.2.le))
  obtain ⟨s, hs⟩ := (U.rim d).sandwich (U.hv.sky_t.max W.hv.sky_t) (h.mono Meet.left) hb
  have l := (U.rim d).le hs (h.mono Meet.left)
  have r := (W.rim d).le hs (h.mono Meet.right)
  exact ⟨s, hs, l, r, (U.sky_near l hs).fst.eq_of_eq (W.sky_near r hs).fst (h.mono Meet.eq)⟩

theorem disjoint (he : b = c → Earlier g b u.1 v.1)
    (h : DisjointRay g b c u v) :
    Ev (DisjointRay f b c u' v') := by
  have he' : Ev (b = c → Earlier f b u'.1 v'.1) :=
    ev_imp.mpr fun hb => U.earlier (he (eventually_const.mp hb)) U.hv.fst W.hv.fst
  refine eventually_all.mpr fun d => ev_forall.mpr fun t => ev_not.mpr fun ht => ?_
  obtain ⟨s, _, hs⟩ := U.meet W he' ht
  exact h d s hs

/-! ## No distant contacts -/

variable [DynamicsAPI]

theorem far (hu : Safe g b u) (hv : Safe g c v)
    {j : Hy ℤ} (hj : Near atTop j)
    (he : Ev (b = c → Earlier f b u'.1 (v'.1 + tx (shift (j*p)) 0))) :
    Ev (DisjointRay f b c u' (v'.shift (shift (j*p)))) := by
  let T : Hy ℝ := shift (j*p)
  have hT : Near atTop T := shift_unlimited U.model.pos hj
  refine eventually_all.mpr fun d => ev_forall.mpr fun t => ev_not.mpr fun ht => ?_
  have hr : Ev (cross f c d v' radius ≤ t - T) := by
    filter_upwards [W.target, W.ev_fly, ht] with i h w ht
    rw [le_sub_iff_add_le, ← (day h j).cut w.toOK d radius_mem]
    exact ht.right
  have hun : Near atTop t :=
    tendsto_atTop_mono' _ (hr.mono fun h => le_sub_iff_add_le.mp h)
      ((W.rim d).add_atTop hT)
  have hlt : Ev (u'.t ≤ t) := U.hv.sky_t.le_unlimited hun
  have hl : Ev (d = c ∧ t - T ≤ v'.t) := by
    filter_upwards [U.ev_fly, W.ev_fly, he, ht, hlt] with i u w he ht hlt
    rcases u.locate ((w.toOK.shift T).air w.toBasic) he ht with h | h
    · exact (hlt.not_gt h.2).elim
    · exact ⟨h.1, sub_le_iff_le_add.mpr h.2.le⟩
  obtain rfl : d = c := eventually_const.mp (hl.mono And.left)
  obtain ⟨s, hs⟩ := (W.rim d).sandwich W.hv.sky_t hr (hl.mono And.right)
  have l := (W.rim d).le hs hr
  refine hv.avoids s l (ext_tx ?_ ((W.sky_near l hs).fst.space.eq_of_eq
    (U.ends_pos hu d hun (show Aligned p t s from ⟨j, hs⟩)) ?_))
  · exact sky_t ..
  filter_upwards [U.target, W.ev_fly, ht] with i h w ht
  have e := (day h j).viz w.toOK d (t - T)
  rw [sub_add_cancel] at e
  rw [ht.eq, e]
  simp [Sky.shift]

end Wake

/-! ## Chronological separation -/

theorem time_scale {G : Mat 4 4} {v} (h : (Cone.ofSlice G).time v) {r : ℝ} (hr : 0 < r) :
    (Cone.ofSlice G).time (r • v) :=
  ⟨by rw [bil_smul_left, bil_smul_right]
      exact mul_neg_of_pos_of_neg hr (mul_neg_of_pos_of_neg hr h.1),
   mul_pos hr h.2⟩

theorem Track.height {g b} {x y : V 4} (hx : Track g b (sp x))
    (he : sp x = sp y) (ht : x 0 < y 0) : Chord g b x y where
  track := hx
  track' := he ▸ hx
  lt := ht
  timelike := by
    rw [segment_eq_image']
    rintro _ ⟨s, -, rfl⟩
    have hy : Track g b (sp (x + s • (y-x))) := by
      simpa [sp_smul, sp_add, sp_sub, ← he]
    have e : y-x = (y 0 - x 0) • tx 1 0 := ext_tx (by simp) (by simp [sp_smul, sp_sub, he])
    have h := time_scale hy.vertical (sub_pos.mpr ht)
    rwa [← e] at h

theorem Earlier.later {g b} {x y : V 4} {s t : ℝ}
    (h : Earlier g b x (y + tx s 0)) (hst : s ≤ t) :
    Earlier g b x (y + tx t 0) := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact h
  exact h.trans (h.track'.height (by simp) (by simpa)).earlier

theorem echo_mono (p : ℕ) {j j' : ℤ} (h : j ≤ j') : shift (j*p) ≤ shift (j'*p) :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast mul_le_mul_of_nonneg_right h (Int.natCast_nonneg p))
    (Real.log_nonneg (by norm_num))

theorem int_choice {j : Hy ℤ} {a} (ha : Ev (a ≤ j)) :
    (∃ b ≥ a, Ev (j = b)) ∨ Near atTop j := by
  by_cases h : ∃ b, Ev (j ≤ b)
  · obtain ⟨_, hb⟩ := h
    have k := ha.and hb
    obtain ⟨c, hc, hc'⟩ := isCompact_Icc.exists_near k
    exact .inl ⟨c, hc.1, hc'.ev (show (· = c) ∈ 𝓝 c by rw [nhds_discrete]; exact Eq.refl c)⟩
  exact .inr (tendsto_atTop.2 fun b => (ev_not.mpr (fun hb => h ⟨b, hb⟩)).mono
    (fun h => le_of_not_ge h))

structure Split (g : Fabric) (b c : Bool) (u v : Sky) : Prop where
  ne : b = c → u.t ≠ v.t
  disjoint : DisjointRay g b c u v

theorem Split.symm {g b c u v} (h : Split g b c u v) : Split g c b v u :=
  ⟨fun e => (h.ne e.symm).symm, h.disjoint.symm⟩

theorem shift_sky (u : Sky) (S T) : (u.shift S).shift T = u.shift (S + T) :=
  Sky.ext_t (by simp [add_assoc]) (by simp)

theorem sky_dist (u v : Sky) (T) : dist (u.shift T) (v.shift T) = dist u v := by
  simp [Sky.shift, Prod.dist_eq]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.sky_shift {u : Sky} {u' : Hy Sky}
    (h : Near (𝓝 u) u') (T) : Near (𝓝 (u.shift T)) (u'.shift T) :=
  (h.fst.add (.const _)).prodMk h.snd

theorem Day.split [BasinAPI] {n p g T b c u v} (D : Day n p g T)
    (hu : OK g b u) (hv : OK g c v) (h : Split g b c u v) :
    Split g b c (u.shift T) (v.shift T) where
  ne e := by simpa using h.ne e
  disjoint d t hm := by
    have k := D.neg.meet (hu.shift T) (hv.shift T) hm
    simp only [shift_sky, add_neg_cancel, skyShift_zero] at k
    exact h.disjoint d _ k

namespace Wake
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} {b c d : Bool}
  {u v : Sky} {u' v' : Hy Sky} {t : Hy ℝ}
  (U : Wake k n p f g b u' u) (W : Wake k n p f g c v' v)
include U W

omit W in
theorem shift_sky_wake (T) : Wake k n p f g b (u'.shift T) (u.shift T) :=
  U.wake (U.ok.shift T) (U.hv.sky_shift T)

variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI] [ArenaAPI]

theorem split (he : b = c → Earlier g b u.1 v.1) (h : DisjointRay g b c u v) :
    Ev (Split f b c u' v') := by
  have hn : Ev (b = c → u'.t ≠ v'.t) :=
    ev_imp.mpr fun hb => U.hv.sky_t.ev_ne W.hv.sky_t (he (eventually_const.mp hb)).lt.ne
  filter_upwards [hn, U.disjoint W he h] with i hn hd using ⟨hn, hd⟩

variable [DynamicsAPI]

theorem wrap (hu : Safe g b u) (hv : Safe g c v) {a : ℤ}
    (he : b = c → Earlier g b u.1 (v.1 + tx (shift (a*p)) 0))
    (hd : ∀ j ≥ a, DisjointRay g b c u (v.shift (shift (j*p)))) :
    Ev (∀ j ≥ a, Split f b c u' (v'.shift (shift (j*p)))) := by
  refine ev_forall.mpr fun j => ev_imp.mpr fun hj => ?_
  rcases int_choice hj with ⟨j, hj, h⟩ | h
  · have k := U.split (W.shift_sky_wake (shift (j*p)))
      (fun e => (he e).later (echo_mono _ hj)) (hd j hj)
    filter_upwards [k, h] with i k h
    rwa [h]
  have e' : Ev (b = c → Earlier f b u'.1 (v'.1 + tx (shift (j*p)) 0)) := by
    refine ev_imp.mpr fun e => ?_
    have k := U.earlier (he (eventually_const.mp e)) U.hv.fst (W.hv.fst.add (.const _))
    filter_upwards [k, hj] with i k hj using k.later (echo_mono _ hj)
  filter_upwards [e', U.far W hu hv h e'] with i he hd using ⟨fun e => (he e).lt.ne, hd⟩

end Wake

/-! ## Room -/

def takeoff (g : Fabric) (a : UnitID → Node) (i : UnitID) : Sky :=
  launch g i.origin (a i)

def Close (g : Fabric) (a : UnitID → Node) (δ : ℝ) (i : UnitID) (u : Sky) : Prop :=
  dist u (takeoff g a i) ≤ δ

def Test (g' g : Fabric) (p : ℕ) (a : UnitID → Node) (δ : ℝ) (i j : UnitID) : Prop :=
  ∀ ⦃u v⦄, Close g a δ i u → Close g a δ j v →
    (i ≠ j → Split g' i.origin j.origin u v) ∧
    (∀ k : ℤ, 1 ≤ k → Split g' i.origin j.origin u (v.shift (shift (k*p))))

structure Box (n m p : ℕ) (g' g : Fabric) (a : UnitID → Node) (δ : ℝ) : Prop where
  model : Course n p g
  course : Course n p g'
  rep : Repeat m p a
  pos : 0 < δ
  safes {i} : i ∈ UnitID.roster m p → ∀ u, Close g a δ i u → Safe g' i.origin u
  pairs {i j} : i ∈ UnitID.roster m p → j ∈ UnitID.roster m p → Test g' g p a δ i j

variable {n p m : ℕ} {g g' : Fabric} {a : UnitID → Node} {δ : ℝ}
  {i j : UnitID} {u v : Sky}

theorem Repeat.takeoff (hr : Repeat m p a) (h : Course n p g) (hi : i.Active m) (k : ℤ) :
    takeoff g a (i.shift (k*p)) = (takeoff g a i).shift (shift (k*p)) := by
  rw [Flight.takeoff, hr hi, (day h k).fire]; rfl

namespace Box
variable (B : Box n m p g' g a δ)
include B

theorem reduce (hi : i.Active m) (hu : Close g a δ i u) :
    ∃ j ∈ UnitID.roster m p, ∃ k : ℤ, i = j.shift (k*p) ∧
      ∃ v, u = v.shift (shift (k*p)) ∧ Close g a δ j v := by
  obtain ⟨j, hj, k, rfl⟩ : ∃ j ∈ UnitID.roster m p, ∃ k : ℤ, i = j.shift (k*p) :=
    ⟨i.reduce p, UnitID.mem_roster.mpr ⟨hi, i.reduce_home B.model.pos⟩, _, (i.shift_reduce p).symm⟩
  let v := u.shift (-shift (k*p))
  have e : u = v.shift (shift (k*p)) := by simp [v, shift_sky]
  rw [Close, B.rep.takeoff B.model (show j.Active m from hi), e, sky_dist] at hu
  exact ⟨j, hj, k, rfl, v, e, hu⟩

variable [BasinAPI]

theorem safe (hi : i.Active m) (hu : Close g a δ i u) :
    Safe g' i.origin u := by
  obtain ⟨j, hj, k, rfl, v, rfl, hv⟩ := B.reduce hi hu
  exact (day B.course k).safe (B.safes hj v hv)

theorem lift (hi : i ∈ UnitID.roster m p) (hj : j ∈ UnitID.roster m p)
    (hu : Close g a δ i u) (hv : Close g a δ j v)
    {k l : ℤ} (hne : i.shift (k*p) ≠ j.shift (l*p)) (hkl : k ≤ l) :
    Split g' i.origin j.origin (u.shift (shift (k*p))) (v.shift (shift (l*p))) := by
  have uok := (B.safes hi u hu).toOK
  have vok := (B.safes hj v hv).toOK
  obtain ⟨h0, h1⟩ := B.pairs hi hj hu hv
  rcases hkl.eq_or_lt with rfl | hlt
  · exact (day B.course k).split uok vok (h0 (by rintro rfl; exact hne rfl))
  · have h := (day B.course k).split uok (vok.shift _) (h1 (l-k) (by omega))
    rwa [shift_sky, ← Cyl.shift_add, sub_mul, sub_add_cancel] at h

theorem split (hi : i.Active m) (hj : j.Active m) (hne : i ≠ j)
    (hu : Close g a δ i u) (hv : Close g a δ j v) :
    Split g' i.origin j.origin u v := by
  obtain ⟨ii, hi', k, rfl, u', rfl, hu'⟩ := B.reduce hi hu
  obtain ⟨jj, hj', l, rfl, v', rfl, hv'⟩ := B.reduce hj hv
  simp only [UnitID.shift_origin]
  rcases le_total k l with h | h
  · exact B.lift hi' hj' hu' hv' hne h
  · exact (B.lift hj' hi' hv' hu' hne.symm h).symm

theorem room : Room g' g m a δ where
  safe hi hu := B.safe hi hu.le
  separated hi hj hne hu hv := (B.split hi hj hne hu.le hv.le).disjoint
  misses {i j u} hi hj hne hu t ht := by
    let v : Sky := ((sky g' i.origin j.origin u t).1, (takeoff g a j).2)
    by_contra! h
    have hv : Close g a δ j v := by
      simpa [Close, v, Prod.dist_eq, takeoff, B.pos.le]
    have vt : v.t = t := sky_t ..
    have w := (B.safe hj hv).toOK.air B.course.toBasic
    exact (B.split hi hj hne hu.le hv).disjoint j.origin v.t
      ⟨by rwa [vt], (w.before radius_mem).le, by rw [sky_vertex, vt]⟩
  apart {i j} hi hj hne he := by
    by_contra! h
    let v : Sky := (tx (a i).time (sp (a j).event), (takeoff g a j).2)
    have hv : Close g a δ j v := by
      simp [Close, v, Prod.dist_eq, takeoff]
      rw [dist_pi_le_iff B.pos.le]
      intro k
      cases k using Fin.cases with
      | zero => exact h
      | succ k => simpa [sp] using B.pos.le
    have hu : Close g a δ i (takeoff g a i) := by simp [Close, B.pos.le]
    exact (B.split hi hj hne hu hv).ne he (launch_t ..)

end Box

theorem close_near {δ : Hy ℝ} (hδ : Near (𝓝 0) δ) {v : Hy Sky}
    (hv : Ev (Close g a δ i v)) : Near (𝓝 (takeoff g a i)) v :=
  tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg) hv hδ)

theorem Clear.first (hc : Clear m g a) (hi : i.Active m) (hj : j.Active m)
    (hlt : i < j) (he : i.origin = j.origin) :
    Earlier g i.origin (takeoff g a i).1 (takeoff g a j).1 := by
  simpa [takeoff] using hc.earlier hi hj he hlt

theorem tag_gap (hi : i.Home p) (hj : j.Home p) {l : ℤ} (hl : 1 ≤ l) :
    i.toTag < (j.shift (l*p)).toTag := by
  have h := mul_le_mul_of_nonneg_right hl (Int.natCast_nonneg p)
  rw [one_mul] at h
  exact Tag.lt_iff.mpr (.inl ((hi.2.trans_le h).trans_le (le_add_of_nonneg_left hj.1)))

namespace Halcyon
variable {k : ℕ} {f : Hy Fabric} (H : Halcyon k n p f g)
  (hr : Repeat m p a) (hc : Clear m g a)
include H hr hc
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI] [ArenaAPI] [DynamicsAPI]

theorem test {δ : Hy ℝ} (hδ : Near (𝓝 0) δ)
    (hi : i ∈ UnitID.roster m p) (hj : j ∈ UnitID.roster m p) :
    Ev (Test f g p a δ i j) := by
  obtain ⟨hi, hi'⟩ := UnitID.mem_roster.mp hi
  obtain ⟨hj, hj'⟩ := UnitID.mem_roster.mp hj
  refine ev_forall.mpr fun u => ev_forall.mpr fun v => ev_imp.mpr fun hu => ev_imp.mpr fun hv => ?_
  have su : Safe g i.origin (takeoff g a i) := (hc.node hi).safe
  have sv : Safe g j.origin (takeoff g a j) := (hc.node hj).safe
  have U := H.wake su.toOK (close_near hδ hu)
  have W := H.wake sv.toOK (close_near hδ hv)
  refine Ev.and (ev_imp.mpr fun hne => ?_) (U.wrap W su sv ?_ ?_)
  · rcases (eventually_const.mp hne).lt_or_gt with h | h
    · exact U.split W (hc.first hi hj h) (hc.disjoint hi hj h.ne)
    · exact (W.split U (hc.first hj hi h) (hc.disjoint hj hi h.ne)).mono Split.symm
  · intro he
    have h : i < j.shift (1*p) :=
      UnitID.lt_iff.mpr (.inr ⟨he, .inl (tag_gap hi' hj' le_rfl)⟩)
    have e := hc.first hi (by exact hj) h he
    rw [hr.takeoff H.model hj] at e
    exact e
  · intro l hl
    rw [← hr.takeoff H.model hj]
    exact hc.disjoint (j := j.shift (l*p)) hi hj
      (fun he => (tag_gap hi' hj' hl).ne (congrArg UnitID.toTag he))

theorem room : ∃ δ > 0, Ev (Room f g m a δ) := by
  have hh (δ : Hy ℝ) (hd : Near (𝓝[>] 0) δ) : Ev (Room f g m a δ) := by
    have hδ : Near (𝓝 0) δ := hd.mono_right nhdsWithin_le_nhds
    have h1 : Ev (∀ i ∈ UnitID.roster m p, ∀ u, Close g a δ i u → Safe f i.origin u) :=
      (eventually_all_finset _).mpr fun i hi => ev_forall.mpr fun _ => ev_imp.mpr fun hu =>
        H.safe (hc.node (UnitID.mem_roster.mp hi).1).safe (close_near hδ hu)
    have h2 : Ev (∀ i ∈ UnitID.roster m p, ∀ j ∈ UnitID.roster m p, Test f g p a δ i j) :=
      (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j hj =>
        H.test hr hc hδ hi hj
    filter_upwards [H.target, hd.ev self_mem_nhdsWithin, h1, h2] with i h hd h1 h2
    exact Box.room ⟨H.model, h, hr, hd, fun hi => h1 _ hi, fun hi hj => h2 _ hi _ hj⟩
  obtain ⟨s, hs, h⟩ := exists_set_of_near _ hh
  obtain ⟨δ, hδ, hδ'⟩ := Filter.nonempty_of_mem (inter_mem hs self_mem_nhdsWithin)
  exact ⟨δ, hδ', h.mono (fun h => h δ hδ)⟩

end Halcyon

end Flight
namespace Flight

/-! ## Short secants -/

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Endpoints and scaled displacement of a secant. -/
structure SpanD (K : Hy ℝ) (x y : Hy E) (a v : E) : Prop where
  left : Near (𝓝 a) x
  right : Near (𝓝 a) y
  scaled : Near (𝓝 v) (K • (y - x))

namespace SpanD
variable {K : Hy ℝ} {x y : Hy E} {a v : E}

theorem flat {f : Hy (E → F)} {g} (h : SpanD K x y a v)
    (hf : TendsCAt 1 uf (@f) g a) (hz : fderiv ℝ g a = 0) :
    Near (𝓝 0) (K • (f y - f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, δ * ‖v‖ < ε :=
    (frequently_gt_nhds 0 |>.and_eventually
      ((continuous_id.mul continuous_const).continuousAt.eventually
        (gt_mem_nhds (show id 0 * ‖v‖ < ε by simpa)))).exists
  filter_upwards [hf.uf_secant h.right h.left (M := δ) (by simpa [hz]),
    ((Near.const δ).mul h.scaled.norm).ev_lt (.const _) hδε] with i h h'
  apply lt_of_le_of_lt _ h'
  rw [dist_zero_right, norm_smul, norm_smul, mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using h) (norm_nonneg _)

theorem map {f : Hy (E → F)} {g} (h : SpanD K x y a v)
    (hf : TendsCAt 1 uf (@f) g a) :
    SpanD K (f x) (f y) (g a) (fderiv ℝ g a v) := by
  refine ⟨hf.near h.left, hf.near h.right, ?_⟩
  let D := fderiv ℝ g a
  have hd := (hf.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
  have hz := h.flat (hf.sub D.contDiff.contDiffAt.tendsCAt)
    ((hd.sub D.hasFDerivAt).fderiv.trans (sub_self _))
  change Near (𝓝 (D v)) _
  rw [← zero_add (D v)]
  apply (hz.add (h.scaled.map (D.continuous.tendsto _))).congr
  exact .of_forall (by intro i; rw [map_smul, map_sub, ← smul_add, sub_sub_sub_comm, sub_add_cancel])

theorem prod {x' y' : Hy F} {b w : F} (h : SpanD K x y a v) (k : SpanD K x' y' b w) :
    SpanD K (x, x') (y, y') (a, b) (v, w) :=
  ⟨h.left.prodMk k.left, h.right.prodMk k.right, h.scaled.prodMk k.scaled⟩

theorem refl (K : Hy ℝ) (hx : Near (𝓝 a) x) : SpanD K x x a 0 :=
  ⟨hx, hx, by simpa using (Near.const (0 : E))⟩

end SpanD
end

namespace SpanD
variable {K x y : Hy ℝ} {a v : ℝ}

theorem split (h : SpanD K x y a v) (hk : Ev (0 ≤ K)) {z : Hy ℝ}
    (hz : Ev (z ∈ Ioo x y)) :
    (∃ w, SpanD K x z a w) ∧ (∃ w, SpanD K y z a w) := by
  have hz' : Near (𝓝 a) z :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h.left h.right
      (hz.mono fun h => h.1.le) (hz.mono fun h => h.2.le)
  have hb : Ev (K * (z-x) ∈ Icc 0 (K * (y-x))) := by
    filter_upwards [hk, hz] with i hk hz
    exact ⟨mul_nonneg hk (sub_nonneg.mpr hz.1.le),
      mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2.le _) hk⟩
  obtain ⟨w, hw⟩ := (Near.const 0).sandwich h.scaled (hb.mono And.left) (hb.mono And.right)
  refine ⟨⟨w, h.left, hz', hw⟩, ⟨w-v, h.right, hz', (hw.sub h.scaled).congr ?_⟩⟩
  exact .of_forall (by intro i; simp [← mul_sub])

end SpanD

namespace Wake
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric}
  {b d : Bool} {u : Sky} {v : Hy Sky} {s : ℝ} {t : Hy ℝ} (U : Wake k n p f g b v u)
include U
variable [BasinAPI] [ChangeAPI]

theorem vizC (hs : cross g b d u radius ≤ s) :
    TendsCAt 1 uf (fun _ => viz f b d) (viz g b d) (u, s) :=
  (U.strong.skyC U.fly hs).of_le (by exact_mod_cast U.strong.one)

theorem slide {K : Hy ℝ} {r} (h : SpanD K v.t t u.t r) :
    ∃ w : V 4, u.cov (gout b g) ⬝ᵥ w = 0 ∧
      Near (𝓝 w) (K • ((sky f b b v t).1 - v.1)) := by
  have hs := (U.fly.before radius_mem).le
  have hz := (((SpanD.refl _ U.hv).prod h).map (U.vizC hs)).scaled.fst
  refine ⟨_, ?_, hz.congr (.of_forall (by intro i; simp [viz, sky_vertex]))⟩
  simpa [sky_vertex] using U.fly.dot hs (0, r)

variable [RayAPI] [LabelAPI] [LensAPI] [TransferAPI] [GentleTransferAPI] [ArenaAPI]

theorem brief {K : Hy ℝ} {w : Hy Sky} (hw : Near (𝓝 u) w)
    (hc : Ev (Earlier f b v.1 w.1)) (hk : Ev (0 ≤ K))
    {a} (ha : (Cone.ofSlice (gout b g u.1)).time a) (hs : Near (𝓝 a) (K • (w.1 - v.1))) :
    Ev (DisjointRay f b b v w) := by
  have W := U.wake U.ok hw
  refine eventually_all.mpr fun d => ev_forall.mpr fun t => ev_not.mpr fun hm => ?_
  obtain rfl : b = d := eventually_const.mp (by
    filter_upwards [U.ev_fly, W.ev_fly, hc, hm] with i U W hc hm using (U.origin W hc hm).symm)
  have hb : Ev (t ∈ Ioo v.t w.t) := by
    filter_upwards [U.ev_fly, W.ev_fly, hc, hm] with i U W hc hm using (U.contact W hc hm).between
  have span : SpanD K v.t w.t u.t (a 0) := ⟨U.hv.sky_t, hw.sky_t, hs.apply 0⟩
  obtain ⟨⟨_, hl⟩, _, hr⟩ := span.split hk hb
  obtain ⟨l, hl, hl'⟩ := U.slide hl
  obtain ⟨r, hr, hr'⟩ := W.slide hr
  have e : a = l - r :=
    hs.eq_of_eq (hl'.sub hr') (hm.mono fun hm => by rw [hm.eq, ← smul_sub]; congr 1; abel)
  have hp := cov_time (U.sliced _ (U.ok.track.inside U.basic)) U.ok.ne ha
  rw [e, dotProduct_sub, hl, hr, sub_self] at hp
  exact lt_irrefl _ hp

end Wake

namespace Halcyon
variable {k n p : ℕ} {f : Hy Fabric} {g : Fabric} (H : Halcyon k n p f g)
include H
variable [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
  [ChangeAPI] [LensAPI] [LabelAPI] [ArenaAPI]

theorem short {b u} {v w : Hy Sky} {a} {a' : Hy (V 4)} (hu : OK g b u)
    (hv : Near (𝓝 u) v) (hw : Near (𝓝 u) w)
    (ht : (Cone.ofSlice (gout b g u.1)).time a) (ha : Near (𝓝 a) a')
    (he : Ev (∃ r : ℝ, 0 < r ∧ w.1 - v.1 = r • a')) :
    Ev (Earlier f b v.1 w.1 ∧ DisjointRay f b b v w) := by
  have hc := (H.tiptoe hu.track hv.fst hw.fst ht ha he).mono Chord.earlier
  obtain ⟨r, hr⟩ := ev_exists.mp he
  have hk : Ev (0 ≤ r⁻¹) := hr.mono fun h => (inv_pos.mpr h.1).le
  refine hc.and ((H.wake hu hv).brief hw hc hk ht (ha.congr ?_))
  exact hr.mono fun h => by rw [h.2, inv_smul_smul₀ h.1.ne']

variable [DynamicsAPI] [GentleHighAPI]

theorem steady : Steady n p k f g where
  course := H.target
  track := H.track
  earlier := H.earlier
  safe hu hv := H.safe hu hv
  node := H.node
  go := H.go
  skyC hu _ _ := H.strong.skyC (hu.air H.basic)
  crossC hu d _ := H.strong.crossC (hu.air H.basic) d
  cost := H.cost
  slow hu hv hw hw' := H.slow hu hv hw hw'
  sink hu hv := H.ends_slice hu hv
  room hr hc := H.room hr hc
  short := H.short

end Halcyon

theorem Drift.ready {k n p} {f : Hy Fabric} {g} (h : Drift k p f g)
    (hk : 5 ≤ k) (hg : Course n p g) (hc : IsCd k g) : Halcyon k n p f g :=
  ⟨⟨hk, hg.toBasic, hc, h.echo, h.tendsto⟩, hg⟩

theorem makeFlight [BasinAPI] [RayAPI] [TransferAPI] [GentleTransferAPI]
    [ChangeAPI] [LensAPI] [LabelAPI] [ArenaAPI] [DynamicsAPI] [GentleHighAPI] :
    API where
  laws := all_laws
  steady d hk hg hc := (d.ready hk hg hc).steady
  agree := Profile.keep

end Flight
end PRS
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Flight.makeFlight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
