module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Interval moments by weighted Gram matrices

On a nondegenerate interval [a,b]:
if weight and rows are continuous, weight nonnegative on [a,b],
and rows linearly independent there on the positive-weight set,
then we can prescribe moments on these rows by density equal to
weight times an appropriate linear combination of rows.

In particular, given finitely many distinct powers, there is a
smooth function (signs allowed) vanishing outside any nonempty
open subinterval realizing any list of moments.
-/

namespace OAI.Analysis

@[expose] public noncomputable section

namespace MomentProblem

open _root_.MeasureTheory Set
open scoped ContDiff

variable {ι : Type} [Fintype ι] {a b : ℝ}

/-- Solving for the coefficients of an interval moment test. -/
theorem exists_gram (h : a < b)
    {weight : ℝ → ℝ} (hw : Continuous weight) (hw₀ : ∀ x ∈ Icc a b, 0 ≤ weight x)
    {row : ι → ℝ → ℝ} (hr : ∀ i, Continuous (row i))
    (hi : ∀ c : ι → ℝ, (∀ x ∈ Icc a b, 0 < weight x → ∑ i, c i * row i x = 0) → c = 0)
    (v : ι → ℝ) :
    ∃ c : ι → ℝ, ∀ i, (∫ x in a..b, weight x * (∑ j, c j * row j x) * row i x) = v i := by
  let f (c : ι → ℝ) x := ∑ i, c i * row i x
  have hf c : Continuous (f c) := by unfold f; fun_prop
  have h₁ i c : IntervalIntegrable (fun x => row i x * (weight x * f c x)) volume a b :=
    ((hr i).mul (hw.mul (hf c))).intervalIntegrable ..
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun c i := ∫ x in a..b, row i x * (weight x * f c x)
      map_add' _ _ := by
        ext
        rw [Pi.add_apply, ← intervalIntegral.integral_add (h₁ _ _) (h₁ _ _)]
        simp only [f, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' t _ := by
        ext
        rw [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        simp only [f, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_left_comm _ t] }
  suffices Function.Injective L by
    obtain ⟨c, hc⟩ := LinearMap.surjective_of_injective this v
    exact ⟨c, fun i => by simp_rw [mul_comm _ (row i _)]; exact congrFun hc i⟩
  refine (injective_iff_map_eq_zero L).mpr fun c hc => hi c fun x hx hxw => ?_
  have hz : ∫ y in a..b, weight y * (f c y * f c y) = 0 := by
    simp_rw [mul_left_comm (weight _), f, Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum fun i _ => (h₁ i c).const_mul (c i)]
    simp_rw [intervalIntegral.integral_const_mul]
    change ∑ i, c i * L c i = 0
    simp [hc]
  by_contra hn
  exact hz.not_gt (intervalIntegral.integral_pos h
    (hw.mul ((hf c).mul (hf c))).continuousOn
    (fun y hy => mul_nonneg (hw₀ y (Ioc_subset_Icc_self hy)) (mul_self_nonneg _))
    ⟨x, hx, mul_pos hxw (mul_self_pos.mpr hn)⟩)

variable {n : ι → ℕ}

open Polynomial in
/-- Uniqueness of monomial coefficients. -/
theorem coeff_zero (hn : Function.Injective n) {c : ι → ℝ} {s : Set ℝ} (hs : s.Infinite)
    (h : ∀ x ∈ s, ∑ i, c i * x ^ n i = 0) (i : ι) : c i = 0 := by
  classical
  let p := ∑ i, monomial (n i) (c i)
  have hp : p = 0 := by
    refine eq_zero_of_infinite_isRoot p (hs.mono fun x hx => ?_)
    change p.eval x = 0
    simpa [p, eval_finsetSum, eval_monomial] using h x hx
  simpa [p, finsetSum_coeff, coeff_monomial, hn.eq_iff] using
    congrArg (fun q => coeff q (n i)) hp

/-- Prescribe monomial moments by a smooth bump. -/
theorem exists_poly (hn : Function.Injective n)
    {l r : ℝ} (h : l < r) (hl : a ≤ l) (hr : r ≤ b) (v : ι → ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Function.support f ⊆ Ioo l r ∧
      ∀ i, (∫ x in a..b, f x * x ^ n i) = v i := by
  let w x := Real.smoothTransition (x - l) * Real.smoothTransition (r - x)
  have hw : ContDiff ℝ ∞ w := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hw₀ x : 0 ≤ w x :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hs x : 0 < w x ↔ x ∈ Ioo l r := by
    rw [(hw₀ x).lt_iff_ne, ne_comm, mem_Ioo]
    simp [w]
  obtain ⟨c, hc⟩ := exists_gram (hl.trans_lt (h.trans_le hr)) hw.continuous (fun x _ => hw₀ x)
    (row := fun i x => x ^ n i) (by fun_prop)
    (fun c hc => funext (coeff_zero hn (Ioo_infinite h)
      (fun x hx => hc x ⟨hl.trans hx.1.le, hx.2.le.trans hr⟩ ((hs x).mpr hx))))
    v
  exact ⟨_, hw.mul (by fun_prop), fun x hx =>
    (hs x).mp (lt_of_le_of_ne' (hw₀ x) (left_ne_zero_of_mul hx)), hc⟩

end MomentProblem

end

end OAI.Analysis
