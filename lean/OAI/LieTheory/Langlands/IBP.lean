module

public import OAI.LieTheory.Langlands.Itr
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import OAI.NumberTheory.Langlands.CompactLieBasic

/-!
# Integration by parts

+ Right Haar: integrate by parts against a left-invariant derivative.
+ Left Haar: likewise, right-invariant.
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Filter Topology

namespace OAI.LieTheory.Langlands

open Langlands NumberTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m : WithTop ℕ∞}

open LieAlg _root_.MeasureTheory

variable [IsMatrixLie G]

lemma IsC.hasDerivAt_exp {f : G → E} (hf : IsC n f) (hn : n ≠ 0)
    (X : LieAlg G) (g : G) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (g * exp (s • X))) (Langlands.leftDeriv X f (g * exp (t • X))) t := by
  have h := (hf.isCAt (g * exp (t • X))).hasDerivAt hn X
  rw [← sub_self t] at h
  simpa only [mul_assoc, ← exp_add_smul, add_sub_cancel] using h.comp_sub_const t t

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G}

lemma integral_leftDeriv_eq_zero [SFinite μ] [μ.IsMulRightInvariant] [CompleteSpace E]
    {f : G → E} (hf : IsC 1 f) (hi : Integrable f μ)
    (X : LieAlg G) (hd : Integrable (leftDeriv X f) μ) :
    ∫ g, leftDeriv X f g ∂μ = 0 := by
  have hc : Continuous (leftDeriv X f) :=
    (hf.leftDeriv (m := 0) (by simp) X).continuous
  let k (s : ℝ) (g : G) := leftDeriv X f (g * exp (s • X))
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hk : Continuous (Function.uncurry k) :=
    hc.comp (continuous_snd.mul (continuous_exp.comp
      (continuous_fst.smul continuous_const)))
  have hir : Integrable (Function.uncurry k) (ν.prod μ) := by
    refine (integrable_prod_iff hk.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun s => hd.comp_mul_right (exp (s • X)), ?_⟩
    change Integrable (fun s => ∫ g, ‖leftDeriv X f (g * exp (s • X))‖ ∂μ) ν
    simp_rw [integral_mul_right_eq_self (fun y => ‖leftDeriv X f y‖)]
    exact integrable_const _
  have hu (g : G) : (∫ s, k s g ∂ν) = f (g * exp X) - f g := by
    have hc' : Continuous (fun s => k s g) :=
      hk.comp (continuous_id.prodMk continuous_const)
    unfold ν k
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hf.hasDerivAt_exp one_ne_zero X g s) (hc'.intervalIntegrable ..),
      one_smul, zero_smul, exp_zero, mul_one]
  have H := integral_integral_swap hir
  simp_rw [hu] at H
  unfold k at H
  simp_rw [integral_mul_right_eq_self] at H
  rw [integral_sub (hi.comp_mul_right _) hi, integral_mul_right_eq_self, sub_self,
    integral_const] at H
  simpa [ν] using H

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E] {k : G → A} {f : G → E}

omit [MeasurableSpace G] [BorelSpace G] in
lemma leftDeriv_smul (hk : IsC 1 k) (hf : IsC 1 f) (X : LieAlg G) (g : G) :
    leftDeriv X (fun x => k x • f x) g =
      k g • leftDeriv X f g + leftDeriv X k g • f g := by
  have h := ((hk.isCAt g).hasDerivAt one_ne_zero X).smul ((hf.isCAt g).hasDerivAt one_ne_zero X)
  simpa using (((hk.smul hf).isCAt g).hasDerivAt one_ne_zero X).unique h

variable [IsFiniteMeasureOnCompacts μ] [CompleteSpace E]

lemma integral_smul_leftDeriv [μ.IsMulRightInvariant]
    (hk : IsC 1 k) (hkc : HasCompactSupport k) (hf : IsC 1 f)
    (X : LieAlg G) :
    ∫ g, k g • leftDeriv X f g ∂μ = -∫ g, leftDeriv X k g • f g ∂μ := by
  have hx : Integrable (fun g => k g • leftDeriv X f g) μ :=
    (hk.continuous.smul (hf.leftDeriv (m := 0) (by simp) X).continuous).integrable_of_hasCompactSupport
      hkc.smul_right
  have hy : Integrable (fun g => leftDeriv X k g • f g) μ :=
    ((hk.leftDeriv (m := 0) (by simp) X).continuous.smul hf.continuous).integrable_of_hasCompactSupport
      (hkc.leftDeriv X).smul_right
  rw [eq_neg_iff_add_eq_zero, ← integral_add hx hy]
  simp_rw [← leftDeriv_smul hk hf]
  refine integral_leftDeriv_eq_zero (hk.smul hf)
    ((hk.smul hf).continuous.integrable_of_hasCompactSupport hkc.smul_right) _ ?_
  rw [funext (leftDeriv_smul hk hf X)]
  exact hx.add hy

lemma integral_smul_leftItr [μ.IsMulRightInvariant] (xs : List (LieAlg G))
    (hk : IsC xs.length k) (hkc : HasCompactSupport k) (hf : IsC xs.length f) :
    ∫ g, k g • leftItr xs f g ∂μ =
      (-1 : ℝ)^xs.length • ∫ g, leftItr xs.reverse k g • f g ∂μ := by
  induction xs generalizing k with
  | nil => simp [leftItr_nil]
  | cons X xs ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hk hf
    rw [leftItr_cons, integral_smul_leftDeriv (hk.of_le (by simp)) hkc
      (hf.leftItr _ (by rw [add_comm])), ih (hk.leftDeriv le_rfl X)
        (hkc.leftDeriv X) (hf.of_le (by simp)), List.reverse_cons, leftItr_append,
      leftItr_cons, leftItr_nil, List.length_cons, pow_succ', mul_smul, neg_one_smul]

lemma integral_smul_rightItr [μ.IsMulLeftInvariant] (xs : List (LieAlg G))
    (hk : IsC xs.length k) (hkc : HasCompactSupport k) (hf : IsC xs.length f) :
    ∫ g, k g • rightItr xs f g ∂μ =
      (-1 : ℝ)^xs.length • ∫ g, rightItr xs.reverse k g • f g ∂μ := by
  have he (u : G → E) : (∫ g, u g ∂μ.inv) = ∫ g, u g⁻¹ ∂μ :=
    (MeasurableEquiv.inv G).measurableEmbedding.integral_map u
  have h := integral_smul_leftItr (μ := μ.inv) (xs.map (-·))
    (k := fun g => k g⁻¹) (f := fun g => f g⁻¹)
    (by rw [List.length_map]; exact hk.comp_inv)
    (hkc.comp_homeomorph (Homeomorph.inv G))
    (by rw [List.length_map]; exact hf.comp_inv)
  rw [he, he] at h
  simp_rw [rightItr_eq_leftItr_comp_inv]
  simpa using h

end OAI.LieTheory.Langlands
