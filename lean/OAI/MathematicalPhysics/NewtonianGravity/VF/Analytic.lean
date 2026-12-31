module

public import OAI.MathematicalPhysics.NewtonianGravity.FlowDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Complex
public import Mathlib.Analysis.Asymptotics.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Gateaux
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Analytic bounds for small flows

We complexify the time by using it as a speed parameter, then flowing
for one unit of real time in the complexified vector field.
-/

public section
noncomputable section
open Set Filter Metric
open scoped Topology Asymptotics OAI.MathematicalPhysics.NewtonianGravity.FastNormed

namespace OAI.MathematicalPhysics.NewtonianGravity.VF

variable {E P ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

section Bound

variable (X : VF E) {x : E} {r s M : ℝ}

section Complex

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {v : E → E} (h : HolBound r v x M)

omit [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem timedSmooth (h : HolBound r v x M) :
    ContDiffOn ℂ 1 (fun z : ℂ × E => ((0 : ℂ), z.1 • v z.2)) (Prod.snd ⁻¹' ball x r) :=
  contDiffOn_const.prodMk (contDiffOn_fst.smul
    ((h.analytic.contDiffOn isOpen_ball.uniqueDiffOn).comp contDiffOn_snd (fun _ hz => hz)))

private def timed (h : HolBound r v x M) : VF (ℂ × E) where
  dom := Prod.snd ⁻¹' ball x r
  vec z := (0, z.1 • v z.2)
  isOpen := isOpen_ball.preimage continuous_snd
  contDiff := (timedSmooth h).restrict_scalars ℝ

/-- The time-one flow with complex speed exists if there's room to spare. -/
private theorem timed_flow {z : ℂ × E} {R T : ℝ}
    (hM : 0 ≤ M) (ht : ‖z.1‖ ≤ T) (hy : dist z.2 x ≤ R)
    (hr : R + T * M < r) :
    AnalyticAt ℂ ((timed h).flow 1) z ∧
      ‖((timed h).flow 1 z).2 - z.2‖ ≤ T * M := by
  let X := timed h
  have const (t : ℝ) : (X.flow t z).1 = z.1 :=
    X.eq_of_first_integral (fun _ _ => differentiableAt_fst) (by
      intro p _
      rw [fderiv_fst]
      rfl) t z
  have bound {t : ℝ} (ht' : t ∈ X.times z) : ‖X.vec (X.flow t z)‖ ≤ T * M := by
    change ‖((0 : ℂ), (X.flow t z).1 • v (X.flow t z).2)‖ ≤ _
    rw [const t]
    rw [Prod.norm_mk, norm_zero, norm_smul]
    est [ht, h.bound _ (X.flow_mem ht')]
  have hd {t : ℝ} (ht' : t ∈ X.times z) (ht1 : t ∈ uIcc 0 1) :
      dist (X.flow t z).2 z.2 ≤ T * M := by
    refine (show dist (X.flow t z).2 z.2 ≤ dist (X.flow t z) z from le_max_right _ _).trans ((X.dist_flow_le ht'
      (fun _ hu => bound (X.uIcc_subset_times ht' hu))).trans ?_)
    rw [uIcc_of_le zero_le_one] at ht1
    est [ht1.1, ht1.2, ht, hM]
  have hz : z ∈ X.dom := show dist z.2 x < r by est [hy, hr, ht, hM]
  have h1 : 1 ∈ X.times z := X.continue_of_bound hz
    ((isClosed_closedBall (x := z.2) (ε := T * M)).preimage (continuous_snd.comp continuous_snd))
    (fun p hp => show dist p.2.2 x < r from
      (dist_triangle _ z.2 _).trans_lt ((add_le_add hp hy).trans_lt (by rwa [add_comm])))
    (fun _ ht1 ht' => ⟨hd ht' ht1, bound ht'⟩)
  refine ⟨?_, by simpa only [dist_eq_norm] using hd h1 right_mem_uIcc⟩
  exact DifferentiableOn.analyticOnNhd_banach
    (X.differentiableOn_flow_complex ((timedSmooth h).differentiableOn one_ne_zero) 1)
      (X.isOpen_source _) _ h1

end Complex

open Cplx

/-- Agreement of the complex time-one formula with genuine real flow. -/
private theorem timed_real
    (hr : 0 < r) (hd : ball x r ⊆ X.dom) (hv : ABound r X.vec x M)
    {R T t : ℝ} {y : E}
    (hy : dist y x ≤ R) (ht : |t| ≤ T) (h : R + T * M < r) :
    t ∈ X.times y ∧
    ((timed hv.extend).flow 1 (t, ofReal y)).2 = ofReal (X.flow t y) := by
  have hM := hv.nonneg hr
  have hh : closedBall y (T * M) ⊆ ball x r :=
    fun p hp => (dist_triangle _ y _).trans_lt
      ((add_le_add hp hy).trans_lt (by rwa [add_comm]))
  have hl (s) (hs : s ∈ uIcc 0 1) :
      s * t ∈ X.times y ∧ X.flow (s * t) y ∈ ball x r := by
    rw [uIcc_of_le zero_le_one] at hs
    have hi : M * |s * t| ≤ T * M := by est [hs.1, hs.2, hM, ht]
    have g := X.flow_of_closedBall (hh.trans hd) (fun _ hp => hv.bound _ (hh hp)) hM hi
    exact ⟨g.1, hh (g.2.trans hi)⟩
  have hs : (timed hv.extend).SolvesOn
      (fun s => (t, ofReal (X.flow (s * t) y))) (uIcc 0 1) := by
    constructor
    · intro s hs
      change dist (ofReal _) (ofReal _) < r
      simpa [dist_eq_norm, ← ofReal_sub] using (mem_ball.mp (hl s hs).2)
    · intro s hs
      apply HasDerivAt.hasDerivWithinAt
      apply (hasDerivAt_const _ (t : ℂ)).prodMk
      change HasDerivAt _ ((t : ℂ) • extend X.vec (ofReal _)) s
      rw [extend_ofReal, Complex.coe_smul, ← ofReal_smul]
      apply ofRealL.hasFDerivAt.comp_hasDerivAt
      have hm : HasDerivAt (fun s => s * t) t s :=
        by simpa only [one_mul] using (hasDerivAt_id' s).mul_const t
      exact (X.hasDerivAt_flow (hl s hs).1).scomp s hm
  refine ⟨by simpa only [one_mul] using (hl _ right_mem_uIcc).1, ?_⟩
  rw [(hs.flow_end (by simp)).2, one_mul]

/-- If the launch and possible displacement sum to less than the analytic
radius of the field, get analytic bound on displacement. -/
theorem aBound_flow_comp {f : P → E} {t : P → ℝ} {z : P} {R T : ℝ}
    (hr : 0 < r) (hd : ball x r ⊆ X.dom) (hv : ABound r X.vec x M)
    (hf : ABound s (fun y => f y - x) z R) (ht : ABound s t z T)
    (h : R + T * M < r) :
    (∀ y ∈ ball z s, t y ∈ X.times (f y)) ∧
      ABound s (fun y => X.flow (t y) (f y) - f y) z (T * M) := by
  let g := timed hv.extend
  have hg y (hy : y ∈ ball z s) :
      t y ∈ X.times (f y) ∧
      (g.flow 1 (t y, ofReal (f y))).2 = ofReal (X.flow (t y) (f y)) :=
    X.timed_real hr hd hv (by rw [dist_eq_norm]; exact hf.bound y hy) (ht.bound y hy) h
  refine ⟨fun y hy => (hg y hy).1, ?_⟩
  let w (p : Cplx P) :=
    (realEquiv (extend t p), extend (fun y => f y - x) p + ofReal x)
  have hi p (hp : p ∈ ball (ofReal z) s) :=
    timed_flow hv.extend (z := w p) (hv.nonneg hr)
      (by simpa only [w, LinearIsometryEquiv.norm_map] using ht.extend.bound _ hp)
      (by simpa only [w, dist_eq_norm, add_sub_cancel_right] using hf.extend.bound _ hp) h
  refine ABound.of_hol (g := fun p => (g.flow 1 (w p)).2 - (w p).2)
    ⟨fun p hp => ?_, fun p hp => (hi p hp).2⟩ ?_
  · have wa : AnalyticAt ℂ w p :=
      ((realEquiv.analyticAt _).comp (ht.extend.analytic _ hp)).prod
        ((hf.extend.analytic _ hp).add analyticAt_const)
    let L := ContinuousLinearMap.snd ℂ ℂ (Cplx E)
    exact ((L.analyticAt _).comp ((hi p hp).1.comp wa)).sub ((L.analyticAt _).comp wa)
  · intro y hy
    have he : w (ofReal y) = ((t y : ℂ), ofReal (f y)) := by
      simp only [w, extend_ofReal, ofReal_sub, sub_add_cancel]
      rfl
    rw [he, (hg y hy).2, ofReal_sub]

theorem aBound_flow_const {t : ℝ}
    (hr : 0 < r) (hd : ball x r ⊆ X.dom) (hv : ABound r X.vec x M)
    (h : s + |t| * M < r) :
    (∀ y ∈ ball x s, t ∈ X.times y) ∧
      ABound s (fun y => X.flow t y - y) x (|t| * M) := by
  exact X.aBound_flow_comp hr hd hv ABound.sub_center (ABound.const t) h

theorem aBound_flow {t : ℝ}
    (hr : 0 < r) (hd : ball x r ⊆ X.dom) (hv : ABound r X.vec x M)
    (h : s + (|t| + s) * M < r) :
    (∀ z ∈ ball (t, x) s, z.1 ∈ X.times z.2) ∧
      ABound s (fun z => X.flow z.1 z.2 - z.2) (t, x) ((|t| + s) * M) := by
  have hsub := ABound.sub_center (x := (t, x)) (r := s)
  exact X.aBound_flow_comp hr hd hv hsub.snd
    (((ABound.const t).add hsub.fst).congr fun z _ => (add_sub_cancel _ _).symm) h

end Bound

variable (X : ι → VF E) {l : Filter ι} {x : ι → E} {r w : ι → ℝ}

omit [CompleteSpace E] in
private theorem getData (hd : ∀ᶠ z in near l x r, z.2 ∈ (X z.1).dom)
    (hv : AEst l x r (fun i => (X i).vec) w) :
    ∃ a > 0, ∃ C > 0, ∀ᶠ i in l, ball (x i) (a * r i) ⊆ (X i).dom ∧
      ABound (a * r i) (X i).vec (x i) (C * |w i|) := by
  obtain ⟨b, hb, hd⟩ := eventually_near.mp hd
  obtain ⟨a, ha, C, hC, hv'⟩ := hv.2
  refine ⟨min b a, lt_min hb ha, C, hC, ?_⟩
  filter_upwards [hv.1, hd, hv'] with i hr hi h
  exact ⟨fun _ hy => hi _ (ball_subset_ball (by est [hr]) hy),
    ABound.shrink h (by est [hr])⟩

omit [CompleteSpace E] in
private theorem pack {q : ι × P → Prop} {z : ι → P} {g : ι → P → E} {a C : ℝ}
    (hr : ∀ᶠ i in l, 0 < r i) (ha : 0 < a) (hC : 0 < C)
    (h : ∀ᶠ i in l, (∀ y ∈ ball (z i) (a * r i), q (i, y)) ∧
      ABound (a * r i) (g i) (z i) (C * |w i|)) :
    (∀ᶠ y in near l z r, q y) ∧ AEst l z r g w :=
  ⟨eventually_near.mpr ⟨a, ha, h.mono fun _ hi => hi.1⟩,
    hr, a, ha, C, hC, h.mono fun _ hi => hi.2⟩

theorem aEst_flow_const {t : ι → ℝ}
    (hd : ∀ᶠ z in near l x r, z.2 ∈ (X z.1).dom)
    (hv : AEst l x r (fun i => (X i).vec) w)
    (hw : (fun i => t i * w i) =o[l] r) :
    (∀ᶠ z in near l x r, t z.1 ∈ (X z.1).times z.2) ∧
      AEst l x r (fun i y => (X i).flow (t i) y - y) (fun i => t i * w i) := by
  obtain ⟨a, ha, C, hC, hd⟩ := getData X hd hv
  refine pack hv.1 (half_pos ha) hC ?_
  filter_upwards [hv.1, hd, hw.def (show 0 < a / 4 / C by est [ha, hC])] with i hr hi hw'
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_pos hr] at hw'
  rw [abs_mul, mul_left_comm]
  exact (X i).aBound_flow_const (mul_pos ha hr) hi.1 hi.2 (by est [hw', hr, ha, hC])

theorem aEst_flow_small
    (hd : ∀ᶠ z in near l x (fun _ => 1), z.2 ∈ (X z.1).dom)
    (hv : AEst l x (fun _ => 1) (fun i => (X i).vec) w)
    (hw : Tendsto w l (𝓝 0)) (t : ℝ) :
    (∀ᶠ z in near l (fun i => (t, x i)) (fun _ => 1),
      z.2.1 ∈ (X z.1).times z.2.2) ∧
    AEst l (fun i => (t, x i)) (fun _ => 1)
      (fun i z => (X i).flow z.1 z.2 - z.2) w := by
  obtain ⟨a, ha, C, hC, hd⟩ := getData X hd hv
  have hK : 0 < (|t| + a / 2) * C := by est [ha, hC]
  have hs : ∀ᶠ i in l, (|t| + a / 2) * (C * |w i|) < a / 2 :=
    ((hw.abs.const_mul C).const_mul _).eventually (gt_mem_nhds (by est [ha]))
  refine pack hv.1 (half_pos ha) hK ?_
  filter_upwards [hd, hs] with i hi hw'
  rw [mul_assoc, mul_one]
  exact (X i).aBound_flow (mul_pos ha one_pos) hi.1 hi.2 (by est [hw'])

theorem aEst_flow_zero
    (hd : ∀ᶠ z in near l x (fun _ => 1), z.2 ∈ (X z.1).dom)
    (hv : AEst l x (fun _ => 1) (fun i => (X i).vec) w)
    (hw : w =O[l] (fun _ => (1 : ℝ))) :
    (∀ᶠ z in near l (fun i => ((0 : ℝ), x i)) (fun _ => 1),
      z.2.1 ∈ (X z.1).times z.2.2) ∧
    AEst l (fun i => ((0 : ℝ), x i)) (fun _ => 1)
      (fun i z => (X i).flow z.1 z.2 - z.2) w := by
  obtain ⟨a, ha, C, hC, hd⟩ := getData X hd hv
  obtain ⟨K, hK, hw⟩ := hw.exists_pos
  obtain ⟨b, hb, hb'⟩ := exists_pos_mul_lt ha (1 + C * K)
  refine pack hv.1 hb (mul_pos hb hC) ?_
  filter_upwards [hd, hw.bound] with i hi hw'
  rw [Real.norm_eq_abs, norm_one, mul_one] at hw'
  have H : b + (|(0:ℝ)| + b) * (C * |w i|) < a * 1 := by est [hb, hb', hw', hC]
  rw [mul_assoc, mul_one]
  simpa only [abs_zero, zero_add] using (X i).aBound_flow (mul_pos ha one_pos) hi.1 hi.2 H

end OAI.MathematicalPhysics.NewtonianGravity.VF
