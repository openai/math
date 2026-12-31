module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# Divergences on the fill and a Poincaré inequality

For the fixed Schwarzschild positivity argument in the AdS reflecting
exterior construction. We won't need spherical calculus: we'll match
bulk divergences by comparing their normal fluxes algebraically at the
interface (boundary of the artificial fill).

We also prove a Poincaré inequality with bubble weight on this ball.
Use a Bochner identity on solutions and dualize; for this we can get
enough solutions on spaces of polynomial functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix TensorRing.Gen Ultra.Grow

open Filter MeasureTheory Topology Ultra
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Lean.Parser.Tactic in
/-- Component simp for tensor calculations. -/
scoped macro "m_simp" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" loc:(location)? : tactic =>
  `(tactic| simp (config := {failIfUnchanged := false}) only
     [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
      Pi.single_apply, dotProduct,
      Matrix.of_apply, Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.zero_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mulVec, mdot,
      Finset.sum_apply, smul_eq_mul, add_zero, zero_add, neg_zero, sub_zero,
      zero_sub, mul_zero, zero_mul, zero_div, $hs,*] $[$loc:location]?)

def bubble (x : X3) : ℝ := edge^2 - x ⬝ᵥ x

theorem edge_pos : 0 < edge := by unfold edge; positivity

variable {x : X3}

theorem bubble_nonneg (hx : x ∈ fill) : 0 ≤ bubble x :=
  sub_nonneg.mpr (by rw [← rad_sq]; exact pow_le_pow_left₀ (rad_nonneg _) hx _)

theorem bubble_zero (hx : rad x = edge) : bubble x = 0 := by
  rw [bubble, ← rad_sq, hx, sub_self]

theorem bubble_stencil :
    Stencil Set.univ bubble false (fun x i => -(2 * x i)) := by
  apply usingStencil Set.univ bubble
  · unfold bubble dotProduct
    stencil []
  intro h
  refine ⟨h.fine, ?_, by simp⟩
  intro x hx i
  rw [h.pd_eq hx i]
  m_simp []
  tensor_ring

section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : X3 → A}

theorem cont (hf : Fine Set.univ f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun _ => (hf _ trivial).continuousAt

theorem integ (hf : Fine Set.univ f) : IntegrableOn f fill :=
  (cont hf).continuousOn.integrableOn_compact fill_compact

theorem div_fine {F : X3 → X3} (hF : Fine Set.univ F) : Fine Set.univ (div3 F) := by
  unfold div3
  stencil [hF]

end

/-! ## Normal flux comparison -/

section

open Real.smoothTransition

private def rim (c : ℝ) (x : X3) : ℝ := Real.smoothTransition (1 + bubble x / c)

private theorem rim_out {c : ℝ} (hc : 0 < c) (hx : c ≤ -bubble x) : rim c x = 0 :=
  zero_of_nonpos (by rw [← le_neg_add_iff_add_le, div_le_iff₀ hc]; linarith)

private theorem bubble_out (hx : x ∉ {x | rad x ≤ edge + 1}) : 1 < -bubble x := by
  have h : edge + 1 < rad x := lt_of_not_ge hx
  rw [bubble, ← rad_sq]
  nlinarith [edge_pos]

private theorem rim_test {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    Stencil Set.univ (rim c) true
      (fun x i => -(2 * x i) / c * deriv Real.smoothTransition (1 + bubble x / c)) := by
  have h := (Stencil.const Set.univ 1).add (bubble_stencil.div_const c)
  have sm : Fine Set.univ (rim c) :=
    fun x hx => Real.smoothTransition.contDiff.contDiffAt.comp x (h.fine x hx)
  refine ⟨sm, fun x hx i => ?_, fun _ => .of_support sm (compact_rad_le (edge + 1))
    (Set.subset_univ _) (fun x hx => rim_out hc ?_)⟩
  · refine (pd_comp (g := Real.smoothTransition) ?_ (h.diff hx)).trans ?_
    · exact (Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.differentiableAt (by decide)
    rw [h.pd_eq hx i, zero_add, ← toSpanSingleton_deriv]
    rfl
  · exact hc'.trans (bubble_out hx).le

private theorem rim_lim {f : X3 → ℝ} (hf : Fine Set.univ f) :
    Tendsto (fun c => ∫ x, rim c x * f x) (𝓝[>] 0) (𝓝 (∫ x in fill, f x)) := by
  rw [← integral_indicator fill_compact.measurableSet]
  have K := compact_rad_le (edge+1)
  apply tendsto_integral_filter_of_dominated_convergence
    ({x | rad x ≤ edge+1}.indicator fun x => ‖f x‖)
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with _ hc using
      (((rim_test hc.1 hc.2).mul (Stencil.of_fine hf)).test.integrable).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with _ hc
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ {x | rad x ≤ edge+1}
    · rw [Set.indicator_of_mem hx, norm_mul, rim, Real.norm_of_nonneg (nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (le_one _)
    rw [Set.indicator_of_notMem hx, rim_out hc.1 (hc.2.trans (bubble_out hx).le), zero_mul, norm_zero]
  · exact (integrable_indicator_iff K.measurableSet).mpr
      ((cont hf).norm.continuousOn.integrableOn_compact K)
  · refine Eventually.of_forall fun x => tendsto_nhds_of_eventually_eq ?_
    by_cases hx : x ∈ fill
    · filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
      rw [Set.indicator_of_mem hx, rim, one_of_one_le (le_add_of_nonneg_right
        (div_nonneg (bubble_nonneg hx) hc.le)), one_mul]
    · have h : 0 < -bubble x := by
        rw [bubble, ← rad_sq, neg_pos, sub_neg, sq_lt_sq₀ edge_pos.le (rad_nonneg _)]
        exact lt_of_not_ge hx
      filter_upwards [Ioc_mem_nhdsGT h] with c hc
      rw [rim_out hc.1 hc.2, zero_mul, Set.indicator_of_notMem hx]

variable {F : X3 → X3}

private theorem strict_flux (hf : Fine Set.univ F) (pos : ∀ x, rad x = edge → 0 < x ⬝ᵥ F x) :
    0 ≤ ∫ x in fill, div3 F x := by
  have contFlux : Continuous (fun x => x ⬝ᵥ F x) := cont (by unfold dotProduct; stencil [hf])
  have K := (compact_rad_le (edge+1)).inter_right
    ((isClosed_le continuous_const rad_cont (f := fun _ => edge)).inter
      (isClosed_le contFlux (continuous_const (y := 0))))
  obtain ⟨a, ha, gap⟩ := K.exists_forall_le' (cont bubble_stencil.fine).neg.continuousOn
    (a := 0) (fun x hx => by
      rw [Pi.neg_apply, bubble, ← rad_sq, neg_pos, sub_neg, sq_lt_sq₀ edge_pos.le (rad_nonneg _)]
      exact lt_of_le_of_ne hx.2.1 (fun h => (pos x h.symm).not_ge hx.2.2))
  apply ge_of_tendsto (rim_lim (div_fine hf))
  filter_upwards [Ioc_mem_nhdsGT one_pos, Ioo_mem_nhdsGT ha] with c hc hc'
  have R := rim_test hc.1 hc.2
  have S := R.smul (Stencil.of_fine hf)
  rw [← integral_div S.test]
  refine integral_mono (test_div S.test).integrable
    (R.mul (Stencil.of_fine (div_fine hf))).test.integrable (fun x => ?_)
  dsimp only
  have eqn : div3 (fun x => rim c x • F x) x = rim c x * div3 F x -
      2 / c * (x ⬝ᵥ F x) * deriv Real.smoothTransition (1 + bubble x / c) := by
    unfold div3
    rw [S.eval (Set.mem_univ x)]
    m_simp []
    tensor_ring!
  rw [eqn]
  rcases le_total 0 (x ⬝ᵥ F x) with h|h
  · exact sub_le_self _ (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc.1.le) h)
      Real.smoothTransition.monotone.deriv_nonneg)
  have hd : deriv Real.smoothTransition (1 + bubble x / c) = 0 := by
    rcases lt_or_ge (rad x) edge with hx|hx
    · have pos : 1 < 1 + bubble x / c := by
        rw [lt_add_iff_pos_right, div_pos_iff_of_pos_right hc.1, bubble, sub_pos, ← rad_sq,
          sq_lt_sq₀ (rad_nonneg _) edge_pos.le]
        exact hx
      refine (EventuallyEq.deriv_eq (f := fun _ => 1) ?_).trans (deriv_const ..)
      filter_upwards [le_mem_nhds pos] with _ hy using one_of_one_le hy
    · have neg : 1 + bubble x / c < 0 := by
        rw [← lt_neg_add_iff_add_lt, div_lt_iff₀ hc.1, neg_add_eq_sub, zero_sub, neg_one_mul,
          ← neg_lt_neg_iff, neg_neg]
        by_cases hk : x ∈ {x | rad x ≤ edge+1}
        · exact hc'.2.trans_le (gap x ⟨hk, hx, h⟩)
        · exact hc.2.trans_lt (bubble_out hk)
      refine (EventuallyEq.deriv_eq (f := fun _ => 0) ?_).trans (deriv_const ..)
      filter_upwards [ge_mem_nhds neg] with _ hy using zero_of_nonpos hy
  rw [hd, mul_zero, sub_zero]

/-- A nonnegative normal flux implies nonnegative integrated divergence. -/
theorem flux (hf : Fine Set.univ F) (pos : ∀ x, rad x = edge → 0 ≤ x ⬝ᵥ F x) :
    0 ≤ ∫ x in fill, div3 F x := by
  have lim : Tendsto (fun c : ℝ => (∫ x in fill, div3 F x) +
      volume.real fill • (3*c)) (𝓝[>] 0) (𝓝 (∫ x in fill, div3 F x)) := by
    simpa using ((tendsto_const_nhds (x := ∫ x in fill, div3 F x)).add
      ((tendsto_const_nhds (x := volume.real fill)).smul
        ((tendsto_const_nhds (x := (3:ℝ))).mul
          (show Tendsto (fun x => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds))))
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  have S := (Stencil.of_fine hf).add ((Stencil.const _ c).smul (Stencil.coord _))
  rw [← setIntegral_const, ← integral_add (integ (div_fine hf))
    (integ (Fine.of contDiff_const))]
  have eqn (x) : div3 F x + 3*c = div3 (fun x => F x + c • x) x := by
    unfold div3
    rw [S.eval (Set.mem_univ x)]
    m_simp [↓reduceIte]
    tensor_ring!
  simp_rw [eqn]
  refine strict_flux S.fine fun x hx => ?_
  rw [dotProduct_add, dotProduct_smul, ← rad_sq, hx]
  exact add_pos_of_nonneg_of_pos (pos x hx) (mul_pos hc (pow_pos edge_pos _))

theorem flux_nonpos (hf : Fine Set.univ F) (neg : ∀ x, rad x = edge → x ⬝ᵥ F x ≤ 0) :
    (∫ x in fill, div3 F x) ≤ 0 := by
  have S := (Stencil.of_fine hf).neg
  have e (x) : -div3 F x = div3 (fun x => -F x) x := by
    unfold div3
    rw [S.eval (Set.mem_univ x)]
    exact (Finset.sum_neg_distrib ..).symm
  rw [← neg_nonneg, ← integral_neg]
  simp_rw [e]
  exact flux S.fine fun x hx => by rw [dotProduct_neg]; exact neg_nonneg.mpr (neg x hx)

theorem flux_zero (hf : Fine Set.univ F) (hz : ∀ x, rad x = edge → F x = 0) :
    (∫ x in fill, div3 F x) = 0 :=
  le_antisymm (flux_nonpos hf fun x hx => by rw [hz x hx, dotProduct_zero])
    (flux hf fun x hx => by rw [hz x hx, dotProduct_zero])

end

/-! ## Bubble-weighted Poincaré

The operator `op` is `div (bubble ∇)`. We use it on polynomial
spaces (implemented as powers of the space of affine functions).
First check it preserves them. -/

namespace Bubble

variable {u v : X3 → ℝ}

private def op (v : X3 → ℝ) : X3 → ℝ :=
  div3 (fun x => bubble x • D v x)

private def P : Submodule ℝ (X3 → ℝ) :=
  Submodule.span ℝ (insert 1 (Set.range fun (i : I3) (x : X3) => x i))

private theorem one_le_P : 1 ≤ P :=
  Submodule.one_le.mpr (Submodule.subset_span (.inl rfl))

private theorem nesting : Monotone fun n : ℕ => P ^ n := by
  apply monotone_nat_of_le_succ
  intro n
  show P ^ n ≤ P ^ (n+1)
  rw [pow_succ]
  intro u hu
  simpa only [mul_one] using Submodule.mul_mem_mul hu (Submodule.one_le.mp one_le_P)

private theorem consts {n : ℕ} (c : ℝ) : (fun _ => c) ∈ P ^ n :=
  nesting (Nat.zero_le n) (by beta_reduce; rw [pow_zero]; exact Submodule.mem_one.mpr ⟨c, rfl⟩)

private theorem coord (i : I3) : (fun x => x i) ∈ P :=
  Submodule.subset_span (.inr ⟨i, rfl⟩)

private structure Step (Q : Submodule ℝ (X3 → ℝ)) (u : X3 → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ u Set.univ
  partials : ∀ i, pd i u ∈ Q

private theorem Step.fine {Q} (hu : Step Q u) : Fine Set.univ u :=
  fun x hx => (hu.analytic x hx).contDiffAt

private theorem Step.add {Q} (hu : Step Q u) (hv : Step Q v) : Step Q (u+v) := by
  refine ⟨hu.analytic.add hv.analytic, fun i => ?_⟩
  rw [show pd i (u+v) = pd i u + pd i v from
    funext fun _ => pd_add (hu.fine.diff trivial) (hv.fine.diff trivial)]
  exact Q.add_mem (hu.partials _) (hv.partials _)

private theorem first (hu : u ∈ P) : Step 1 u := by
  have cst (c : ℝ) : Step 1 (fun _ => c) :=
    ⟨analyticOnNhd_const, fun _ => Submodule.mem_one.mpr ⟨0, funext fun _ => (pd_const c).symm⟩⟩
  induction hu using Submodule.span_induction with
  | mem x h =>
    rcases h with rfl|⟨i, rfl⟩
    · exact cst 1
    · exact ⟨(ContinuousLinearMap.proj i : X3 →L[ℝ] ℝ).analyticOnNhd _,
        fun j => Submodule.mem_one.mpr
          ⟨_, funext fun x => (((Stencil.coord _).get i).pd_eq (Set.mem_univ x) j).symm⟩⟩
  | zero => exact cst 0
  | add _ _ _ _ a b => exact a.add b
  | smul c x _ a =>
    refine ⟨(cst c).analytic.smul a.analytic, fun i => ?_⟩
    rw [show pd i (c • x) = c • pd i x from
      funext fun _ => pd_const_smul c]
    exact Submodule.smul_mem _ _ (a.partials _)

private theorem lower {n : ℕ} (hu : u ∈ P ^ (n+1)) : Step (P ^ n) u := by
  induction n generalizing u with
  | zero => rw [pow_zero]; rw [pow_one] at hu; exact first hu
  | succ n ih =>
    rw [pow_succ] at hu
    refine Submodule.mul_induction_on hu ?_ (fun _ _ => Step.add)
    intro v hv w hw
    have a := ih hv
    have b := first hw
    refine ⟨a.analytic.mul b.analytic, fun i => ?_⟩
    rw [show pd i (v*w) = pd i v * w + v * pd i w from
        funext fun _ => pd_mul (a.fine.diff trivial) (b.fine.diff trivial)]
    apply Submodule.add_mem
    · rw [pow_succ]; exact Submodule.mul_mem_mul (a.partials _) hw
    · simpa only [mul_one] using Submodule.mul_mem_mul hv (b.partials i)

private theorem stable {n : ℕ} (hu : u ∈ P ^ (n+1)) : op u ∈ P ^ (n+1) := by
  have b : bubble ∈ P ^ 2 := by
    have p (i) : (fun x => x i * x i) ∈ P ^ 2 := by
      rw [sq]; exact Submodule.mul_mem_mul (coord i) (coord i)
    convert Submodule.sub_mem _ (consts (edge^2))
      (Submodule.sum_mem _ (t := Finset.univ) (fun i _ => p i)) using 1
    ext x
    rw [Pi.sub_apply, Finset.sum_apply]
    rfl
  let F := fun x => bubble x • D u x
  have S := bubble_stencil.smul (Stencil.of_fine (lower hu).fine.der)
  have e : op u = ∑ i, pd i (fun x => F x i) := by
    ext x
    rw [op, div3, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [S.eval (Set.mem_univ x)]
    exact ((S.get i).pd_eq (Set.mem_univ x) i).symm
  rw [e]
  refine Submodule.sum_mem _ fun i _ => (lower ?_).partials i
  show bubble * pd i u ∈ _
  rw [show n+1+1=2+n by omega, pow_add]
  exact Submodule.mul_mem_mul b ((lower hu).partials i)

private theorem op_fine (hu : Fine Set.univ u) : Fine Set.univ (op u) :=
  div_fine (bubble_stencil.smul (Stencil.of_fine hu.der)).fine

private theorem mean (hu : Fine Set.univ u) : (∫ x in fill, op u x) = 0 := by
  refine flux_zero (bubble_stencil.smul (Stencil.of_fine hu.der)).fine ?_
  exact fun x hx => by rw [bubble_zero hx, zero_smul]

theorem core : {x | rad x < edge} ∈ 𝓝 (0 : X3) :=
  rad_cont.continuousAt.eventually (gt_mem_nhds (rad_zero.symm ▸ edge_pos))

theorem volume_pos : 0 < volume.real fill :=
  ENNReal.toReal_pos (volume.measure_pos_of_mem_nhds (s := fill) (mem_of_superset core
    (fun x h => show rad x ≤ edge from le_of_lt h))).ne' fill_compact.measure_lt_top.ne

private theorem kernel (hu : AnalyticOnNhd ℝ u Set.univ) (h : ∀ x, op u x = u 0) : u = 0 := by
  have S : Fine Set.univ u := fun x _ => (hu x trivial).contDiffAt
  have hz : u 0 = 0 := by
    have g := mean S
    simp_rw [h] at g
    rw [setIntegral_const, smul_eq_mul] at g
    exact (mul_eq_zero.mp g).resolve_left volume_pos.ne'
  replace h : ∀ x, op u x = 0 := fun x => (h x).trans hz
  have B := bubble_stencil.smul (Stencil.of_fine S.der)
  let F := fun x => u x • (bubble x • D u x)
  have C := (Stencil.of_fine S).smul (Stencil.of_fine B.fine)
  have e := flux_zero C.fine (fun x hx => by rw [bubble_zero hx, zero_smul, smul_zero])
  have d (x) : div3 F x = bubble x * (D u x ⬝ᵥ D u x) := by
    rw [← add_zero (bubble x * _), ← mul_zero (u x), ← h x]
    unfold F op div3
    rw [C.eval (Set.mem_univ x)]
    m_simp []
    tensor_ring!
  have dd : 0 ≤ᵐ[volume.restrict fill] div3 F :=
    (ae_restrict_mem fill_compact.measurableSet).mono fun x hx => by
      rw [d]
      exact mul_nonneg (bubble_nonneg hx) (dotX.nonneg _)
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp core
  have const : u =ᶠ[𝓝 0] 0 := by
    filter_upwards [Metric.ball_mem_nhds 0 hr] with x hx
    refine Eq.trans ?_ hz
    refine (convex_ball 0 r).is_const_of_fderivWithin_eq_zero
      (fun z _ => (S.diff trivial).differentiableWithinAt) ?_ hx (Metric.mem_ball_self hr)
    intro z hz
    have hv : div3 F z = 0 := by
      by_contra ne
      refine (integral_pos_iff_support_of_nonneg_ae dd (integ (div_fine C.fine))).mpr ?_ |>.ne' e
      rw [Measure.restrict_apply' fill_compact.measurableSet]
      exact volume.measure_pos_of_mem_nhds (x := z)
        (inter_mem ((cont (div_fine C.fine)).continuousAt.eventually_ne ne)
          (mem_of_superset (Metric.isOpen_ball.mem_nhds hz) (fun x hh =>
            show rad x ≤ edge from le_of_lt (sub hh))))
    have bp : 0 < bubble z := by
      rw [bubble, sub_pos, ← rad_sq, sq_lt_sq₀ (rad_nonneg _) edge_pos.le]
      exact sub hz
    rw [d, mul_eq_zero, or_iff_right bp.ne'] at hv
    have hn : D u z = 0 := norm_eq_zero.mp (by nlinarith [dotX.lower (D u z)])
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
    apply ContinuousLinearMap.ext
    intro v
    rw [fderiv_apply_eq_sum_pd]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show pd i u z = 0 from congrFun hn i, smul_zero]
  exact funext fun _ => hu.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ trivial const trivial

end Bubble

theorem D_mix {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {u v : X3 → A}
    (hu : Fine Set.univ u) (hv : Fine Set.univ v) (c : ℝ) :
    D (c • u + v) = c • D u + D v := by
  have S := ((Stencil.const _ c).smul (Stencil.of_fine hu)).add (Stencil.of_fine hv)
  ext x i
  refine (S.pd_eq (Set.mem_univ x) i).trans ?_
  rw [zero_smul, zero_add]
  rfl

theorem div_mix {F G : X3 → X3}
    (hf : Fine Set.univ F) (hg : Fine Set.univ G) (c : ℝ) :
    div3 (c • F + G) = c • div3 F + div3 G := by
  ext x
  unfold div3
  rw [D_mix hf hg]
  m_simp []
  tensor_ring!

namespace Bubble

variable {u v : X3 → ℝ}

private theorem op_mix (hu : Fine Set.univ u) (hv : Fine Set.univ v) (c : ℝ) :
    op (c • u + v) = c • op u + op v := by
  refine Eq.trans ?_ (div_mix (bubble_stencil.smul (Stencil.of_fine hu.der)).fine
    (bubble_stencil.smul (Stencil.of_fine hv.der)).fine c)
  apply congrArg div3
  ext x i
  rw [D_mix hu hv]
  m_simp []
  ring

private theorem solve {n : ℕ} (hu : u ∈ P ^ (n+1)) :
    ∃ v, Fine Set.univ v ∧ ∀ x, op v x - v 0 = u x := by
  let Q := P ^ (n+1)
  let : Module.Finite ℝ Q :=
    Module.Finite.iff_fg.mpr ((Submodule.fg_span ((Set.finite_range _).insert _)).pow _)
  let f (u : Q) : Q :=
    ⟨_, Q.sub_mem (stable u.2) (consts (u.val 0))⟩
  have hf : Line (fun _ => True) f := by
    intro c v w _ _
    apply Subtype.ext
    ext x
    show op (c • v.1 + w.1) x - (c • v.1 + w.1) 0 =
        c * (op v.1 x - v.1 0) + (op w.1 x - w.1 0)
    rw [op_mix (lower v.2).fine (lower w.2).fine]
    m_simp []
    ring
  let L : Q →ₗ[ℝ] Q :=
    ⟨⟨f, fun _ _ => hf.add trivial trivial⟩, fun c _ => hf.smul trivial c trivial⟩
  have surj : Function.Surjective L := by
    apply LinearMap.surjective_of_injective
    refine (injective_iff_map_eq_zero L).mpr fun v h => Subtype.ext ?_
    exact kernel (lower v.2).analytic fun x =>
      sub_eq_zero.mp (congrFun (congrArg Subtype.val h) x)
  obtain ⟨v, hv⟩ := surj ⟨u, hu⟩
  exact ⟨v.1, (lower v.2).fine, congrFun (congrArg Subtype.val hv)⟩

private theorem approximate (hu : Fine Set.univ u) (ε : ℝ) (he : 0 < ε) :
    ∃ v, Fine Set.univ v ∧ ∀ x ∈ fill, ‖op v x - v 0 - u x‖ < ε := by
  let A : Subalgebra ℝ C(X3, ℝ) :=
    { carrier := {f | ∃ n : ℕ, ⇑f ∈ P ^ n}
      mul_mem' := fun ⟨m, a⟩ ⟨n, b⟩ =>
        ⟨m+n, by rw [pow_add]; exact Submodule.mul_mem_mul a b⟩
      add_mem' := fun ⟨m, a⟩ ⟨n, b⟩ =>
        ⟨max m n, Submodule.add_mem _ (nesting (le_max_left ..) a) (nesting (le_max_right ..) b)⟩
      algebraMap_mem' := fun c => ⟨0, consts c⟩ }
  have sep : A.SeparatesPoints := by
    intro x y h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    let f : C(X3, ℝ) := ⟨_, continuous_apply i⟩
    have hf : f ∈ A := ⟨1, by rw [pow_one]; exact coord i⟩
    exact ⟨⇑f, ⟨f, hf, rfl⟩, hi⟩
  obtain ⟨f, ⟨n, hf⟩, approx⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      sep ⟨u, cont hu⟩ fill_compact he
  obtain ⟨v, hv, e⟩ := solve (nesting (Nat.le_succ n) hf)
  refine ⟨v, hv, fun x hx => ?_⟩
  rw [e]
  exact approx x hx

end Bubble

theorem D_last {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {v : X3 → A}
    (hv : Fine Set.univ v) (x i j k) :
    D (D (D v)) x i j k = D (D (D v)) x i k j := by
  have e (y) := D_comm (hv y trivial) j k
  have S := Stencil.of_fine hv.der.der
  calc
    _ = _ := (((S.get j).get k).pd_eq (Set.mem_univ x) i).symm
    _ = _ := congrArg (fun f => pd i f x) (funext e)
    _ = _ := ((S.get k).get j).pd_eq (Set.mem_univ x) i

/-- Poincaré deficit with the sign "nonpositive". -/
def excess (u : X3 → ℝ) (x : X3) : ℝ :=
  u x ^ 2 - bubble x / 2 * (D u x ⬝ᵥ D u x)

theorem excess_fine {u : X3 → ℝ} (hu : Fine Set.univ u) : Fine Set.univ (excess u) := by
  unfold excess dotProduct
  stencil [hu, bubble_stencil]

namespace Bubble

variable {u v : X3 → ℝ}

private theorem dual (hu : Fine Set.univ u) (hv : Fine Set.univ v) :
    (∫ x in fill, excess u x) ≤ ∫ x in fill, (op v x - u x)^2 := by
  -- A divergence certificate (weighted Bochner plus duality).
  have eqn (x) : op v x =
      bubble x * (∑ i, D (D v) x i i) - 2 * (x ⬝ᵥ D v x) := by
    rw [op, div3, (bubble_stencil.smul (Stencil.of_fine hv.der)).eval (Set.mem_univ x)]
    m_simp []
    tensor_ring!
  let F (x : X3) : X3 :=
    bubble x •
      (((bubble x / 2 * ∑ i, D (D v) x i i) - 2 * (x ⬝ᵥ D v x) - 2 * u x) • D v x -
        (bubble x / 2) • (fun i => D (D v) x i ⬝ᵥ D v x))
  apply usingStencil Set.univ F
  · unfold F dotProduct
    stencil [hu, hv, bubble_stencil]
  intro h
  rw [← add_zero (∫ x in fill, excess u x),
    ← flux_zero h.fine (by intro x hx; unfold F; rw [bubble_zero hx, zero_smul]),
    ← integral_add (integ (excess_fine hu)) (integ (div_fine h.fine))]
  refine setIntegral_mono_on
    ((integ (excess_fine hu)).add (integ (div_fine h.fine))) (integ ?_)
    fill_compact.measurableSet ?_
  · stencil [hu, op_fine hv]
  intro x hx
  let w := D u x + (2:ℝ) • D v x
  suffices (op v x - u x)^2 - (excess u x + div3 F x) =
      bubble x / 2 * (w ⬝ᵥ w) +
      bubble x ^ 2 / 2 *
        ((∑ i, D (D v) x i i)^2 + mdot (D (D v) x) (D (D v) x)) by
    refine sub_nonneg.mp (this.symm ▸ add_nonneg
      (mul_nonneg (div_nonneg (bubble_nonneg hx) (by norm_num)) (dotX.nonneg w))
      (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
        (add_nonneg (sq_nonneg _) (dotM.nonneg _))))
  rw [eqn, excess, div3, h.eval (Set.mem_univ x)]
  m_simp [w]
  tensor_ring! [D_comm (hv x trivial), D_last hv x,
    fun i j k => congrFun (D_comm (hv.der x trivial) i j) k]

/-- Weighted Poincaré on the fill. -/
theorem poincare (hu : Fine Set.univ u) (zero : (∫ x in fill, u x) = 0) :
    (∫ x in fill, excess u x) ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ => volume.real fill • ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := volume.real fill)).smul
      ((show Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).pow 2)
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨v, hv, e⟩ := approximate hu ε hε
  refine (dual hu hv).trans ?_
  have S : Fine Set.univ (fun x => op v x - u x) := by stencil [hu, op_fine hv]
  calc
    _ ≤ ∫ x in fill, ε ^ 2 + (2*v 0) * (op v x - u x) := by
      refine setIntegral_mono_on (integ ?_) (integ ?_) fill_compact.measurableSet ?_
      · stencil [S]
      · stencil [S]
      · intro x hx
        have h : (op v x - v 0 - u x)^2 < ε^2 :=
          sq_lt_sq.mpr ((e x hx).trans_le (le_abs_self ε))
        linarith only [h, sq_nonneg (v 0)]
    _ = _ := by
      rw [integral_add (integ (Fine.of contDiff_const)) ((integ S).const_mul _),
        setIntegral_const, integral_const_mul, integral_sub (integ (op_fine hv)) (integ hu),
        mean hv, zero, sub_zero, mul_zero, add_zero]

end Bubble

/-! ## Certificates for the integrated inequalities

We start from an integral upper bound on a smooth compactly supported
density. We can correct the density, preserving this bound, by
adding

* divergences (separate in fill and exterior; check normal flux only);
* Poincaré excesses.

Then we prove positivity on the `Pool` L² filter of `Slab`. This turns
L² error estimates throughout the argument into pointwise little-oh
arithmetic. We'll extract all the consequences we need in the case
of equality (to infinitesimal error).

Here `Cap f c` means density f integrates to at most c. `Yield t a P`
is pointwise positivity of a at scale t, with equality forcing P.
`Audit` certifies a lower bound this way.
-/

structure Cap (f : X3 → ℝ) (c : ℝ) : Prop where
  integ : Integrable f
  le : (∫ x, f x) ≤ c

open scoped Classical in
def split (f g : X3 → ℝ) : X3 → ℝ := fill.piecewise f g

theorem split_in (f g : X3 → ℝ) (hx : x ∈ fill) : split f g x = f x := ite_eq_left hx
theorem split_out (f g : X3 → ℝ) (hx : x ∉ fill) : split f g x = g x := ite_eq_right hx

namespace Cap

variable {f g : X3 → ℝ} {c d : ℝ}

theorem of_integrable (h : Integrable f) : Cap f (∫ x, f x) := ⟨h, le_rfl⟩

theorem add (h : Cap f c) (k : Cap g d) : Cap (fun x => f x + g x) (c+d) :=
  ⟨h.integ.add k.integ, (integral_add h.integ k.integ).le.trans (add_le_add h.le k.le)⟩

theorem plus (h : Cap f c) (k : Cap g 0) : Cap (fun x => f x + g x) c := by
  simpa only [add_zero] using h.add k

theorem scale_zero (h : Cap f 0) (hc : 0 ≤ c) : Cap (fun x => c * f x) 0 :=
  ⟨h.integ.const_mul _, (integral_const_mul _ _).le.trans (mul_nonpos_of_nonneg_of_nonpos hc h.le)⟩

open scoped Classical in
theorem inner (h : Fine Set.univ f) (k : (∫ x in fill, f x) ≤ 0) :
    Cap (fill.indicator f) 0 := by
  have m := fill_compact.measurableSet
  exact ⟨(integrable_indicator_iff m).mpr (Mass.integ h), (integral_indicator m).le.trans k⟩

open scoped Classical in
theorem bubble (h : Fine Set.univ f) (k : (∫ x in fill, f x) = 0) :
    Cap (fill.indicator (excess f)) 0 :=
  inner (excess_fine h) (Bubble.poincare h k)

theorem current {F G : X3 → X3}
    (hf : Fine Set.univ F) (hg : Test Set.univ G)
    (h : ∀ x, rad x = edge → x ⬝ᵥ F x ≤ x ⬝ᵥ G x) :
    Cap (split (div3 F) (div3 G)) 0 := by
  have S := (Stencil.of_fine hf).sub (Stencil.of_fine hg.fine)
  have neg := flux_nonpos S.fine (fun x hx => by rw [dotProduct_sub]; exact sub_nonpos.mpr (h x hx))
  have a : Cap (div3 G) 0 := ⟨(test_div hg).integrable, (integral_div hg).le⟩
  convert a.plus (inner (div_fine S.fine) neg) using 1
  ext x
  by_cases hx : x ∈ fill
  · rw [split_in _ _ hx, Set.indicator_of_mem hx]
    unfold div3
    rw [S.eval (Set.mem_univ x)]
    m_simp []
    tensor_ring!
  · rw [split_out _ _ hx, Set.indicator_of_notMem hx, add_zero]

end Cap

structure Yield (t a : Hy ℝ) (P : Prop) : Prop where
  lower : ∃ e : Hy ℝ, (e ≺₀ t^2) ∧ Ev (e ≤ a)
  rigid : (a ≺₀ t^2) → P

namespace Yield

variable {a b t : Hy ℝ} {P Q : Prop}

theorem of_nonneg (ha : Ev (0 ≤ a)) (r : (a ≺₀ t^2) → P) : Yield t a P :=
  ⟨⟨0, .zero, ha⟩, r⟩

private theorem squeeze {m : Hy ℝ} (e : Ev (a ≤ m ∧ m ≤ b)) (ha : a ≺₀ t) (hb : b ≺₀ t) :
    m ≺₀ t := by
  intro c hc
  filter_upwards [e, ha hc, hb hc] with i h l u
  exact abs_le.mpr ⟨(abs_le.mp l).1.trans h.1, h.2.trans (abs_le.mp u).2⟩

/-- Allow arbitrary pointwise error little-oh at the squared scale. -/
theorem of_error (b e : Hy ℝ) (le : Ev (b + e ≤ a)) (he : e ≺₀ t^2)
    (h : Yield t b P) : Yield t a P := by
  obtain ⟨c, hc, hcb⟩ := h.lower
  refine ⟨⟨c+e, hc.add he, ?_⟩, fun ha => h.rigid (squeeze ?_ hc (ha.sub he))⟩
  · filter_upwards [le, hcb] with i l u using (add_le_add_left u _).trans l
  · filter_upwards [le, hcb] with i l u using ⟨u, le_sub_iff_add_le.mpr l⟩

theorem and_add (h : Yield t a P) (k : Yield t b Q) : Yield t (a+b) (P ∧ Q) := by
  obtain ⟨d, hd, ldb⟩ := k.lower
  have left : Yield t (a+b) P := .of_error a d
    (ldb.mono fun l => add_le_add_right l _) hd h
  obtain ⟨c, hc, lca⟩ := h.lower
  have right : Yield t (a+b) Q := .of_error b c
    (lca.mono fun l => (add_le_add_right l _).trans (add_comm _ _).le) hc k
  exact ⟨left.lower, fun e => ⟨left.rigid e, right.rigid e⟩⟩

theorem of_diff (b : Hy ℝ) (err : a-b ≺₀ t^2) (h : Yield t b P) : Yield t a P :=
  of_error b _ (.of_forall (add_sub_cancel _ _).le) err h

theorem of_le (b : Hy ℝ) (le : Ev (b ≤ a)) (h : Yield t b P) : Yield t a P :=
  of_error b 0 (by simpa using le) .zero h

private theorem debt (h : Yield t a P) : |a| - a ≺₀ t^2 := by
  obtain ⟨c, hc, l⟩ := h.lower
  have h : Ev (0 ≤ |a| - a ∧ |a| - a ≤ 2 * |c|) := by
    filter_upwards [l] with i hi
    refine ⟨sub_nonneg.mpr (le_abs_self _), sub_le_iff_le_add.mpr (abs_le.mpr ⟨?_, ?_⟩)⟩
    · linarith [neg_abs_le (@c i)]
    · linarith [abs_nonneg (@c i)]
  exact squeeze h .zero (by ugrow [hc])

end Yield

def Audit (c : Hy ℝ) (P : Hy X3 → Hy ℝ → Prop) : Prop :=
  ∃ f : Hy (X3 → ℝ), Ev (Cap f c) ∧ Pool (fun x t => Yield t (f x) (P x t))

namespace Audit

variable {c d : Hy ℝ} {P Q : Hy X3 → Hy ℝ → Prop}

theorem add (h : Audit c P) (k : Audit d Q) :
    Audit (c+d) (fun x t => P x t ∧ Q x t) := by
  obtain ⟨f, i, h⟩ := h
  obtain ⟨g, j, k⟩ := k
  refine ⟨fun x => f x + g x, ?_, ?_⟩
  · filter_upwards [i, j] with _ a b using a.add b
  · pool_with [h, k]
    exact fun _ _ a b => a.and_add b

theorem settle (h : Audit c P) (hc : max c 0 ≺ 1) : Pool P := by
  obtain ⟨f, i, h⟩ := h
  have debt : (∫ x, |f x| - f x) ≺₀ 1 :=
    Pool.integral_little (h.mono fun x t v => by simpa only [one_mul] using v.debt)
  have s : (∫ x, |f x|) ≺₀ 1 := by
    apply Yield.squeeze _ .zero (debt.add hc.little)
    filter_upwards [i] with i cap
    rw [integral_sub cap.integ.abs cap.integ]
    exact ⟨integral_nonneg (fun _ => abs_nonneg _),
      (sub_add_cancel _ _).symm.le.trans (add_le_add_right (cap.le.trans (le_max_left ..)) _)⟩
  have l := Pool.of_lone (f := fun x => |f x|) (i.mono fun cap => cap.integ.abs)
    (.of_forall (fun _ => abs_nonneg _))
  pool_with [h, l]
  intro x t v b
  apply v.rigid
  ugrow [s, b]

end Audit

/-! ### Vector controls on fill -/

def surplus (u : X3 → X3) (x : X3) : ℝ :=
  (u x ⬝ᵥ u x) - bubble x / 2 * mdot (D u x) (D u x)

theorem cap_surplus {u : X3 → X3} (hu : Fine Set.univ u) (m : (∫ x in fill, u x) = 0) :
    Cap (fill.indicator (surplus u)) 0 := by
  refine Cap.inner ?_ ?_
  · unfold surplus mdot dotProduct
    stencil [hu, bubble_stencil]
  have e (x) : surplus u x = ∑ i, excess (fun x => u x i) x := by
    have d (i) := ((Stencil.of_fine hu).get i).eval (Set.mem_univ x)
    unfold excess
    simp_rw [d]
    m_simp [surplus]
    tensor_ring!
  simp_rw [e]
  let hi (i) := ((Stencil.of_fine hu).get i).fine
  rw [integral_finsetSum _ (fun i _ => integ (excess_fine (hi i)))]
  apply Finset.sum_nonpos
  intro i _
  refine Bubble.poincare (hi i) ?_
  let L : X3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change (∫ x in fill, L (u x)) = 0
  rw [L.integral_comp_comm (integ hu), m, map_zero]

theorem fill_bound {x : Hy X3} (hx : Ev (x ∈ fill)) :
    (‖x‖ ≲ 1) ∧ (bubble x ≲ 1) ∧ (R x ≐ 1) := by
  have l : Ev (rad x ≤ edge) := hx
  have b := rad_bound x
  have h : rad x ≲ 1 := (.of_le b.2.2 l : rad x ≲ edge).trans (.const _)
  have n := b.1.2.trans h
  refine ⟨n, ?_, ⟨?_, ?_⟩⟩
  · unfold bubble dotProduct
    slab_bound [n]
  · exact b.2.1.1.trans ((Bound.rfl (x := 1)).add h)
  · exact .of_le (.of_forall zero_le_one) (.of_forall (one_le_R _))

theorem vector_tiny {u : Hy (X3 → X3)} (hu : Ev (Fine Set.univ u))
    (m : Ev ((∫ x in fill, u x) = 0))
    (h : Pool fun x t => Ev (x ∈ fill) → ‖D u x‖ ≺₀ t) :
    Pool fun x t => Ev (x ∈ fill) → ‖u x‖ ≺₀ t := by
  refine Audit.settle (c := 0) ⟨fill.indicator (surplus u), ?_, ?_⟩ ?_
  · filter_upwards [hu, m] with i a b using cap_surplus a b
  · pool_with [h]
    intro x t d
    by_cases hx : Ev (x ∈ fill)
    · refine Yield.of_error (u x ⬝ᵥ u x)
        (-(bubble x / 2 * mdot (D u x) (D u x))) ?_ ?_ ?_
      · filter_upwards [hx] with _ hx
        rw [Set.indicator_of_mem hx]; exact le_rfl
      · unfold mdot
        slab_bound [d hx, (fill_bound hx).2.1]
      · refine Yield.of_nonneg (.of_forall (dotX.nonneg _)) fun z _ => ?_
        ugrow [dotX.size (u x), z]
    · refine Yield.of_nonneg ?_ fun _ hz => (hx hz).elim
      filter_upwards [Ultrafilter.eventually_not.mpr hx] with i h
      rw [Set.indicator_of_notMem h]
  · simp only [max_self]
    ugrow []

section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

def bulk (u : X3 → A) := (volume.real fill)⁻¹ • ∫ x in fill, u x

theorem bulk_mean {u : X3 → A} (hu : Fine Set.univ u) :
    (∫ x in fill, u x - bulk u) = 0 := by
  rw [integral_sub (integ hu) (integ (Fine.of contDiff_const)), setIntegral_const, bulk,
    smul_smul, mul_inv_cancel₀ Bubble.volume_pos.ne', one_smul, sub_self]

omit [CompleteSpace A] in
theorem bulk_bound {u : Hy (X3 → A)} (h : Pool fun x t => Ev (x ∈ fill) → ‖u x‖ ≲ t) :
    ‖bulk u‖ ≲ 1 := by
  have k : ‖∫ x, fill.indicator u x‖ ≲ 1 := by
    apply Pool.norm_integral
    pool_with [h, Pool.compact fill_compact]
    intro x t b s
    rcases caseEv (x ∈ fill) with hx|hx
    · slab_bound [b hx, s hx, hx.mono (fun hx => Set.indicator_of_mem hx u)]
    · slab_bound [hx.mono (fun hx => Set.indicator_of_notMem hx u)]
  simp_rw [integral_indicator fill_compact.measurableSet] at k
  unfold bulk
  slab_bound [k]

omit [CompleteSpace A] in
theorem probe_tiny {u : Hy (X3 → A)} (h : Pool fun x t => Ev (x ∈ fill) → ‖u x‖ ≺₀ t) :
    ‖∫ x in probeBall, u x‖ ≺₀ 1 := by
  suffices ‖∫ x, probeBall.indicator u x‖ ≺₀ 1 by
    simpa only [integral_indicator probeBall_compact.measurableSet]
  apply Pool.norm_integral_little
  pool_with [h, Pool.compact probeBall_compact]
  intro x t b s
  rcases caseEv (x ∈ probeBall) with hx|hx
  · slab_bound [b (hx.mono (fun h => probe_sub_fill h)), s hx,
      hx.mono (fun hx => Set.indicator_of_mem hx u)]
  · slab_bound [hx.mono (fun hx => Set.indicator_of_notMem hx u)]

end

theorem vector_flat {u : Hy (X3 → X3)} (hu : Ev (Fine Set.univ u))
    (h : Pool fun x t => Ev (x ∈ fill) → ‖D u x‖ ≺₀ t) :
    Pool fun x t => Ev (x ∈ fill) → ‖u x - bulk u‖ ≺₀ t := by
  refine vector_tiny (u := fun x => u x - bulk u) ?_ (hu.mono fun h => bulk_mean h) ?_
  · filter_upwards [hu] with i hi
    stencil [hi]
  · pool_with [h]
    intro x t hh hx
    have e : Ev (D (fun x => u x - bulk u) x = D u x) := by
      filter_upwards [hu] with i hi
      rw [((Stencil.of_fine hi).sub (Stencil.const _ (bulk (@u i)))).eval (Set.mem_univ _)]
      simp only [sub_zero]
    slab_bound [hh hx, e]

/-! ## Remote cutoff

The gauging fields may be shifted by constants. Cut these off at
infinite radius; crucially their Hessian contribution is then small.
-/

theorem tail : Pool (fun x t =>
    (1 / R x ^ 2 ≲ t) ∧ ((1 ≺ R x) → (1 / R x ^ 2 ≺₀ t))) := by
  let f (x : X3) := (1 + ‖x‖) ^ (-(7/2) : ℝ)
  have hf : Integrable f := integrable_one_add_norm (by
    change (Module.finrank ℝ (Fin 3 → ℝ) : ℝ) < _
    rw [Module.finrank_fintype_fun_eq_card]
    norm_num)
  pool_with [Pool.of_lone (f := f) (.of_forall hf) (.of_forall (fun x => Real.rpow_nonneg
    (by positivity) _))]
  intro x t h
  have e : Ev (f x ^ 2 = ((1 + ‖x‖) ^ 7)⁻¹) := by
    refine .of_forall ?_
    intro i
    unfold f
    rw [← Real.rpow_mul_natCast (by positivity), show -(7/2:ℝ) * (2:ℕ) = -((7:ℕ):ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
  constructor
  · ugrow [rad_bound x, h, e]
  · intro l
    ugrow [rad_bound x, h, e, l]

private theorem remote_scale : ∃ c : Hy ℝ, Ev (0 < c) ∧ (c ≺ 1) := by
  let n : Hy ℝ := (UIdx.index : ℝ) + 1
  have h : 1 ≺ n := by
    rintro ⟨k, _, le⟩
    obtain ⟨m, hm⟩ := exists_nat_gt k
    obtain ⟨i, hi, g⟩ := (le.and (ev_index m)).exists
    have h : (m:ℝ) ≤ UIdx.index := by exact_mod_cast g
    dsimp [n] at hi
    rw [abs_one, mul_one] at hi
    linarith [(abs_le.mp hi).2]
  exact ⟨n⁻¹, .of_forall (by intro i; unfold n; positivity), by ugrow [h]⟩

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : X3 → A}

private theorem shrink (c : ℝ) (hf : Test Set.univ f) :
    Stencil Set.univ (fun x => f (c • x)) false (fun x => c • D f (c • x)) := by
  have S : Stencil Set.univ (fun x : X3 => c • x) false
      (fun x i => (0:ℝ) • x + c • Pi.single i 1) :=
    (Stencil.const _ c).smul (Stencil.coord _)
  refine ⟨fun x hx => hf.smooth.contDiffAt.comp x (S.fine x hx), fun x hx i => ?_, by simp⟩
  refine (pd_comp (hf.diff _) (S.diff hx)).trans ?_
  rw [S.pd_eq hx, zero_smul, zero_add, map_smul]
  rfl

theorem fixed_test (hf : Test Set.univ f) (x : Hy X3) : (R x)^2 * ‖f x‖ ≲ 1 := by
  have h : Test Set.univ (fun x => R x ^ 2 • f x) := by stencil [smooth_R, hf]
  obtain ⟨c, hc⟩ := h.cpt.exists_bound_of_continuous h.smooth.continuous
  refine bound_one_iff.mpr ⟨c, .of_forall ?_⟩
  intro i
  simpa only [norm_smul, Real.norm_eq_abs, abs_mul, abs_norm] using hc (@x i)

end

theorem remote : ∃ χ : Hy (X3 → ℝ),
    Ev (Test Set.univ χ) ∧
    Ev (∀ x ∈ fill, χ =ᶠ[𝓝 x] 1) ∧
    Pool (fun x t => (χ x ≲ t * R x ^ 2) ∧
      (‖D χ x‖ ≲ t * R x) ∧ (‖D (D χ) x‖ ≺₀ t)) := by
  obtain ⟨c, pos, tiny⟩ := remote_scale
  let f := rim 1
  have hf : Test Set.univ f := (rim_test one_pos le_rfl).test
  refine ⟨fun x => f (c • x), ?_, ?_, ?_⟩
  · filter_upwards [pos] with i hi
    exact ⟨contDiff_iff_contDiffAt.mpr (fun x => (shrink c hf).fine x trivial),
      hf.cpt.comp_homeomorph (Homeomorph.smulOfNeZero c hi.ne'), Set.subset_univ _⟩
  · filter_upwards [tiny.lt] with i hi
    rw [abs_one] at hi
    intro x hx
    have hc : Continuous (fun y : X3 => bubble (c • y)) :=
      (cont bubble_stencil.fine).comp (continuous_id.const_smul c)
    have p : 0 < bubble (c • x) := by
      rw [bubble, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ←mul_assoc, ←sq]
      rw [sub_pos]
      calc
        _ ≤ c^2 * edge^2 := mul_le_mul_of_nonneg_left
            (sub_nonneg.mp (bubble_nonneg hx)) (sq_nonneg _)
        _ < _ := mul_lt_of_lt_one_left (pow_pos edge_pos _)
            (by nlinarith [sq_abs c, abs_nonneg c])
    filter_upwards [hc.continuousAt.eventually (le_mem_nhds p)] with y hy
    exact Real.smoothTransition.one_of_one_le (le_add_of_nonneg_right (div_nonneg hy zero_le_one))
  · pool_with [tail]
    intro x t h
    have df (c : ℝ) := funext (fun x => (shrink c hf).eval (Set.mem_univ x))
    have dd (c : ℝ) (x) : D (fun x => c • D f (c • x)) x =
        c • c • D (D f) (c • x) := by
      rw [((Stencil.const Set.univ c).smul (shrink c hf.der)).eval (Set.mem_univ x)]
      funext i
      rw [zero_smul, zero_add]
      rfl
    have b := rad_bound (c • x)
    simp_rw [df, dd]
    refine ⟨?_, ?_, ?_⟩
    · slab_bound [rad_bound x, h.1, b, fixed_test hf (c • x)]
    · slab_bound [h.1, b, fixed_test hf.der (c • x), tiny, rad_bound x]
    · by_cases l : R x ≲ 1
      · slab_bound [h.1, b, fixed_test hf.der.der (c • x), tiny, rad_bound x, l]
      · slab_bound [h.2 l, b, fixed_test hf.der.der (c • x), tiny, rad_bound x]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Mass
