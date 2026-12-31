module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Local
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyNoTop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSlab
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBad -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Compare -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

-- internal

/-!
# Local homogeneous equations and escape

Applications include collar agreement and propagation of a vanishing
constraint. For local use there is no need to assume actual periodicity.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive
set_option autoImplicit false

open scoped Price

open Wave Set Filter Topology

namespace ER

variable {E : Type}

/-- Bad set: closure of non-vanishing set restricted to D. -/
def bad [Zero E] (u : X 4 → E) (D : Set (X 4)) :=
  closure (D ∩ {x | u x ≠ 0})

section
variable [Zero E] {u : X 4 → E} {D : Set (X 4)} {x : X 4}

lemma bad_closed : IsClosed (bad u D) := /-impl-/ isClosed_closure

lemma bad_subset (h : IsClosed D) : bad u D ⊆ D := /-impl-/
  closure_minimal inter_subset_left h

lemma not_bad : x ∉ bad u D ↔ u =ᶠ[𝓝[D] x] 0 := /-impl-/ by
  rw [bad, mem_closure_iff_frequently, not_frequently,
    EventuallyEq, eventually_nhdsWithin_iff]
  simp

lemma zero_not_bad (hx : x ∈ D) (hn : x ∉ bad u D) : u x = 0 := /-impl-/
  (not_bad.mp hn).eq_of_nhdsWithin hx

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : X 4 → E} {g h : TenF} {D S : Set (X 4)} {x : X 4}

/-- Local homogeneous condition in metric g. -/
structure HomOn (g : TenF) (u : X 4 → E) (D : Set (X 4)) : Prop where
  temporal : ∀ x ∈ D, Temporal (tensor g x)
  quiet : Energy.Quiet (wpOf ∘ tensor g) u (pd 0 u) D

lemma HomOn.mono (h : HomOn g u D) (hs : S ⊆ D) :
    HomOn g u S := /-impl-/
  ⟨fun x hx => h.temporal x (hs hx), h.quiet.mono hs⟩

/-- Regularity for a local linear comparison. -/
structure Frozen.RegOn (s : Frozen) (g : TenF) (D : Set (X 4)) : Prop where
  temporal : ∀ x ∈ D, Temporal (tensor g x)
  field : COn 2 g D
  aux : COn 2 s.a D
  lam : COn 1 s.lam D
  f : COn 1 s.f D

namespace Frozen.RegOn

variable {s : Frozen} (hr : RegOn s g D)
include hr

lemma mono (hs : S ⊆ D) : RegOn s g S := /-impl-/
  ⟨fun x hx => hr.temporal x (hs hx), fun x hx => hr.field x (hs hx),
   fun x hx => hr.aux x (hs hx), fun x hx => hr.lam x (hs hx), fun x hx => hr.f x (hs hx)⟩

private lemma data : COn 1 s.data D := /-impl-/
  fun x hx => data_cAt (hr.aux x hx) (hr.lam x hx) (hr.f x hx)

lemma sub_hom (hh : COn 2 h D) (ht : ∀ x ∈ D, Temporal (tensor h x))
    (he : EqOn (s.F g) (s.F h) D) :
    HomOn g (g - h) D := /-impl-/ by
  refine ⟨hr.temporal, ?_⟩
  have reg x (hx : x ∈ D) := Frozen.qeq_reg (hr.data x hx) (hr.temporal x hx)
  exact Energy.quiet_sub (Q := s.qeq) hr.field hh (fun x hx => (reg x hx).wp)
    (fun x hx => (hr.temporal x hx).wpOf_good)
    (fun x hx => (reg x hx).low _ rfl)
    (fun x hx => ((s.F_eq_acc (hr.temporal x hx) (hr.field x hx)).symm.trans (he hx)).trans
      (s.F_eq_acc (ht x hx) (hh x hx)))

private lemma linear {ι : Type} [Fintype ι] {w : X 4 → ι → ℝ}
    (A : LinearEq ι) (hp : A.prin = wpOf ∘ tensor g)
    (hw : COn 2 w D) (ha : COn 0 A D)
    (he : ∀ x ∈ D, pds [0, 0] w x - (A x).acc w x = 0) :
    HomOn g w D := /-impl-/ by
  refine ⟨hr.temporal, ?_⟩
  rw [← hp]
  refine Energy.Quiet.of_linear ?_
    (fun x hx => (ha x hx).continuousAt.snd.continuousWithinAt)
    hw (fun x hx => sub_eq_zero.mp (he x hx))
  rw [hp]
  refine ⟨fun x hx => ?_, fun x hx => (hr.temporal x hx).wpOf_good⟩
  exact ((wp_cAt (hr.temporal x hx)).lower le_top).comp x
    ((hr.field x hx).lower (by decide))

lemma lin_hom (hh : COn 2 h D) (he : ∀ x ∈ D, s.linF g h x = 0) : HomOn g h D := /-impl-/ by
  refine hr.linear (s.eWave g) rfl hh (fun x hx => ?_) (fun x hx => ?_)
  · exact eWave_cAt (hr.field x hx) (hr.temporal x hx)
      ((hr.data x hx).lower (by decide))
  · exact (s.linF_eq_acc (hr.temporal x hx) (hh x hx)).symm.trans (he x hx)

lemma c_hom {v : VecF} (hv : COn 2 v D) (he : ∀ x ∈ D, s.cF g v x = 0) : HomOn g v D := /-impl-/ by
  refine hr.linear (s.cWave g) rfl hv (fun x hx => ?_) (fun x hx => ?_)
  · exact cWave_cAt ((hr.field x hx).lower (by decide)) (hr.temporal x hx)
      ((hr.aux x hx).lower (by decide))
  · exact (s.cF_eq_acc (hr.temporal x hx) (hv x hx)).symm.trans (he x hx)

lemma x_hom {v : VecF} (hv : COn 2 v D) (he : ∀ x ∈ D, s.xF g v x = 0) : HomOn g v D := /-impl-/ by
  refine hr.linear (s.xWave g) rfl hv (fun x hx => ?_) (fun x hx => ?_)
  · exact xWave_cAt (hr.field x hx) (hr.temporal x hx) ((hr.aux x hx).lower (by decide))
  · exact (s.xF_eq_acc (hr.temporal x hx) (hv x hx)).symm.trans (he x hx)

end Frozen.RegOn

/-! ## Descent and bottom -/

private lemma clock {A : Mat 4} (h : Temporal A)
    {f : X 4 → ℝ} (hf : ClockAt A f x) : ClockAt (wpOf A).metric f x := /-impl-/ by
  exact ⟨hf.1, h.wpOf_isTime.mpr hf.2⟩

private lemma past {A : Mat 4} (h : Temporal A)
    (hp : PastFace A D x) : PastFace (wpOf A).metric D x := /-impl-/ by
  obtain ⟨F, hF, hD⟩ := hp
  exact ⟨F, fun f hf => clock h (hF f hf), hD⟩

variable [FiniteDimensional ℝ E]

lemma HomOn.descends_local (hx : x ∈ D) (hbad : x ∈ bad u D)
    (hs : S ∈ 𝓝[D] x) (h : HomOn g u S) (hp : PastFace (tensor g x) D x) :
    Descends (tensor g x) (bad u D) x := /-impl-/ by
  have hg := h.temporal _ (mem_of_mem_nhdsWithin hx hs)
  have hd : Descends ((wpOf ∘ tensor g) x).metric (bad u D) x := by
    refine Energy.descends_wave hx (past hg hp) ⟨S, hs, h.quiet⟩ ?_ ?_
    · intro he
      exact not_bad.mpr (he.mono fun _ he => congrFun he none) hbad
    · filter_upwards [self_mem_nhdsWithin, hs, hp.local_thick hg] with y hy hys ht
      intro hb
      have v := pd_eq_boundary ht (not_bad.mp hb) 0
        ((h.quiet.disp _ hys).lower (by decide)) contDiffAt_const
      exact ⟨zero_not_bad hy hb, v.trans (pd_const _ _)⟩
  exact fun F hF => hd F (fun f hf => clock hg (hF f hf))

lemma HomOn.descends (h : HomOn g u D) (hx : x ∈ D) (hbad : x ∈ bad u D)
    (hp : PastFace (tensor g x) D x) :
    Descends (tensor g x) (bad u D) x := /-impl-/
  h.descends_local hx hbad self_mem_nhdsWithin hp

lemma HomOn.bottom_local (hx : x ∈ D) (hs : S ∈ 𝓝[D] x) (h : HomOn g u S)
    (hp : ∃ s : Set (X 4), PastFace (tensor g x) s x ∧
      ∀ᶠ y in 𝓝 x, y ∈ D ↔ y ∈ s ∧ x 0 ≤ y 0)
    (hz : ∀ᶠ y in 𝓝[D] x, y 0 = x 0 → jet u (pd 0 u) y = 0) :
    x ∉ bad u D := /-impl-/ by
  have hg := h.temporal _ (mem_of_mem_nhdsWithin hx hs)
  obtain ⟨s, hp, he⟩ := hp
  have q := Energy.bottom_wave (p := wpOf ∘ tensor g) (u := u) (v := pd 0 u) hx
    ⟨s, past hg hp, he⟩ ⟨S, hs, h.quiet⟩ hz
  exact not_bad.mpr (q.mono fun _ hy => congrFun hy none)

end ER

namespace Cyl

/-! ## Spacelike faces and overlap -/

variable {x : X 4} {A : Mat 4} {D : Set (X 4)} {f : X 4 → ℝ}

lemma time_clock (h : Temporal A) : ClockAt A (fun y => y 0) x := /-impl-/ by
  have hd : (fun i => pd i (fun y : X 4 => y 0) x) = dtCov := by
    funext i
    rw [pd_apply i (f := fun y => y) differentiableAt_id 0, pd_id, axis_pi]
    simp only [dtCov, Pi.single_apply, eq_comm]
  refine ⟨CAt.pi_iff.mp (contDiffAt_id : CAt 1 (fun y => y) x) 0, ?_⟩
  rw [hd]
  exact h.isTime

lemma clock_sub_const (hf : ClockAt A f x) (c : ℝ) :
    ClockAt A (fun y => f y - c) x := /-impl-/ by
  refine ⟨hf.1.sub contDiffAt_const, ?_⟩
  simp only [pd_sub _ hf.1.diff1 (differentiableAt_const _), pd_const, sub_zero]
  exact hf.2

lemma past_single (hf : ClockAt A f x) (c : ℝ)
    (he : ∀ᶠ y in 𝓝 x, y ∈ D ↔ f y ≤ c) : PastFace A D x := /-impl-/ by
  refine ⟨{fun y => f y - c}, ?_, ?_⟩
  · simpa using clock_sub_const hf c
  · simpa using he

lemma past_upper (hp : PastFace A D x) (h : Temporal A) (b : ℝ) :
    PastFace A (D ∩ {y | y 0 ≤ b}) x := /-impl-/ by
  classical
  obtain ⟨F, hF, he⟩ := hp
  refine ⟨insert (fun y => y 0 - b) F, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact clock_sub_const (time_clock h) b
    · exact hF f hf
  · filter_upwards [he] with y hy
    simp [hy, and_comm]

lemma switch_cross_clock {g : GField} {s : Side} (sw : SwitchTime g s x) (hx : 0 < rad x) :
    ClockAt (g x) (fun y => cross s y 0) x := /-impl-/ by
  have hd : CAt 1 (cross s) x := cross_cAt hx
  refine ⟨CAt.pi_iff.mp hd 0, ?_⟩
  simp only [pd_apply _ hd.diff1]
  exact sw

lemma switch_r_clock {g : GField} {s : Side} (sw : SwitchTime g s x)
    (hx : 0 < rad x) (hg : Temporal (g x)) :
    ClockAt (g x) (r s) x := /-impl-/
  ⟨r_cAt hx, sw.time_r hx hg⟩

lemma over_r (hx : x ∈ over) (s : Side) : r s x ∈ Icc (0.5 : ℝ) 1 := /-impl-/ by
  cases s
  · exact hx
  · simp only [r, mem_Icc]
    exact ⟨by price [hx.2], by price [hx.1]⟩

lemma past_over {g : GField} {s : Side} (sw : SwitchTime g s x)
    (hg : Temporal (g x)) (hx : x ∈ over) (hr : 0.5 < r s x) :
    PastFace (g x) over x := /-impl-/ by
  have hc := switch_r_clock sw (over_rad hx).1 hg
  refine past_single hc 1 ?_
  filter_upwards [hc.1.continuousAt.eventually (lt_mem_nhds hr)] with y hy
  refine ⟨fun h => (over_r h s).2, fun h => ?_⟩
  change 0.5 < _ at hy
  cases s
  · exact ⟨hy.le, h⟩
  · simp only [r] at h hy
    exact ⟨by price, by price⟩

lemma past_tube {g : GField} (hx : x ∈ tube 1) (hg : Temporal (g x))
    (sw : rad x = 1 → SwitchTime g .inner x) : PastFace (g x) (tube 1) x := /-impl-/ by
  change rad x ≤ 1 at hx
  rcases lt_or_eq_of_le hx with hx | hx
  · exact PastFace.of_mem (mem_interior_iff_mem_nhds.mp (by rw [tube_interior]; exact hx))
  · exact past_single (switch_r_clock (sw hx) (by rw [hx]; norm_num) hg) 1
      (Eventually.of_forall fun _ => Iff.rfl)

end Cyl

namespace ER.HomOn
open Cyl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {u : X 4 → E} {g : TenF}

/-- Propagate from a subcollar through a past half-infinite overlap.
Both clocks are temporal; the other clock is coercive going to the past.
No periodicity needed. Works for either side. -/
lemma collar_past {b : ℝ} (h : HomOn g u (over ∩ {y | y 0 ≤ b}))
    (s : Side) (sw : ∀ x ∈ over, x 0 ≤ b → SwitchTime (tensor g) s x)
    (hz : ∃ a > 0.5, ∀ x ∈ over, x 0 ≤ b → r s x < a → u x = 0) :
    ∀ x ∈ over, x 0 ≤ b → u x = 0 := /-impl-/ by
  obtain ⟨a, ha, hz⟩ := hz
  let D : Set (X 4) := over ∩ {y | y 0 ≤ b}
  let f := fun x => cross s x 0
  have hsub : bad u D ⊆ D :=
    bad_subset (over_closed.inter (isClosed_le (continuous_apply _) continuous_const))
  have clock {x} (hx : x ∈ D) : ClockAt (tensor g x) f x :=
    switch_cross_clock (sw x hx.1 hx.2) (over_rad hx.1).1
  have hr : bad u D ⊆ {y | a ≤ r s y} := by
    have hc : Continuous (r s) := by
      cases s
      · exact continuous_rad
      · exact continuous_const.sub continuous_rad
    refine closure_minimal ?_ (isClosed_le continuous_const hc)
    exact fun y hy => le_of_not_gt (fun hh => hy.2 (hz y hy.1.1 hy.1.2 hh))
  intro x hx hxb
  refine zero_not_bad (D := D) ⟨hx, hxb⟩ fun hb => ?_
  -- Minimize the other clock f on the bad set.
  have hc : ContinuousOn f (bad u D) := fun _ hy =>
    (clock (hsub hy)).1.continuousAt.continuousWithinAt
  have far : ∀ᶠ y in cocompact _ ⊓ 𝓟 (bad u D), f x ≤ f y := by
    apply (hasBasis_cocompact.inf_principal _).eventually_iff.mpr
    refine ⟨Cyl.slab (Icc (0.5 - f x) b), slab_compact isCompact_Icc, fun y hy => ?_⟩
    have hd := hsub hy.2
    rw [show f y = _ from cross_time s y]
    exact le_of_not_gt fun hh => hy.1 ⟨hd.1.2, by price +defeq only [hh, (over_r hd.1 s).1], hd.2⟩
  obtain ⟨y, hy, hm⟩ := hc.exists_isMinOn' bad_closed hb far
  have hd := hsub hy
  have ht := h.temporal y hd
  have hp := past_over (sw y hd.1 hd.2) ht hd.1 (ha.trans_le (hr hy))
  exact (h.descends hd hy (past_upper hp ht b)).noTop
    f (clock hd).1 (clock hd).2 hm.isLocalMinOn

lemma collar (h : HomOn g u over)
    (s : Side) (sw : ∀ x ∈ over, SwitchTime (tensor g) s x)
    (hz : ∃ a > 0.5, ∀ x ∈ over, r s x < a → u x = 0) :
    ∀ x ∈ over, u x = 0 := /-impl-/ by
  obtain ⟨a, ha, hz⟩ := hz
  intro x hx
  exact (h.mono inter_subset_left).collar_past s (fun y hy _ => sw y hy)
    ⟨a, ha, fun y hy _ => hz y hy⟩ x hx le_rfl

end ER.HomOn

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
