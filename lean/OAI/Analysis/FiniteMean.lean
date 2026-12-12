module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Finite complex means and mean squares

The uniform mean and mean square are independent of the choice of a
`Fintype` instance. Centering a vector subtracts the squared norm of its
mean from the mean square. On a product, adding two vectors in disjoint
coordinates adds their mean squares when the second vector has mean zero.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis.FiniteMean

open scoped BigOperators RealInnerProductSpace

variable {X Y : Type*}

def mean (q : X → ℂ) : ℂ :=
  (Nat.card X : ℂ)⁻¹ * ∑' x, q x

def meanSq (q : X → ℂ) : ℝ :=
  (Nat.card X : ℝ)⁻¹ * ∑' x, ‖q x‖ ^ 2

theorem mean_eq [Fintype X] (q : X → ℂ) :
    mean q = 𝔼 x, q x := by
  simp [mean, tsum_fintype, Finset.expect, NNRat.smul_def, Nat.card_eq_fintype_card]

theorem meanSq_eq [Fintype X] (q : X → ℂ) :
    meanSq q = 𝔼 x, ‖q x‖ ^ 2 := by
  simp [meanSq, tsum_fintype, Finset.expect, NNRat.smul_def, Nat.card_eq_fintype_card]

theorem mean_equiv (e : X ≃ Y) (q : Y → ℂ) :
    mean (fun x => q (e x)) = mean q := by
  rw [mean, mean, Nat.card_congr e, e.tsum_eq q]

theorem meanSq_equiv (e : X ≃ Y) (q : Y → ℂ) :
    meanSq (fun x => q (e x)) = meanSq q := by
  rw [meanSq, meanSq, Nat.card_congr e, e.tsum_eq (fun y => ‖q y‖ ^ 2)]

theorem meanSq_nonneg (q : X → ℂ) : 0 ≤ meanSq q := by
  unfold meanSq
  positivity

theorem mean_zero : mean (fun _ : X => 0) = 0 := by simp [mean]
theorem meanSq_zero : meanSq (fun _ : X => 0) = 0 := by simp [meanSq]

theorem mean_neg (q : X → ℂ) : mean (fun x => -q x) = -mean q := by
  rw [mean, mean, tsum_neg, mul_neg]

theorem meanSq_neg (q : X → ℂ) : meanSq (fun x => -q x) = meanSq q := by simp [meanSq]

theorem mean_mul (a : ℂ) (q : X → ℂ) :
    mean (fun x => a * q x) = a * mean q := by
  rw [mean, mean, tsum_mul_left, mul_left_comm]

theorem meanSq_mul (a : ℂ) (q : X → ℂ) :
    meanSq (fun x => a * q x) = ‖a‖ ^ 2 * meanSq q := by
  simp only [meanSq, norm_mul, mul_pow, tsum_mul_left]
  ring

variable [Finite X] [Finite Y]

theorem analytic_mean {s : Set ℂ} {q : ℂ → X → ℂ}
    (h : ∀ i, AnalyticOnNhd ℂ (fun z => q z i) s) :
    AnalyticOnNhd ℂ (fun z => mean (q z)) s := by
  let := Fintype.ofFinite X
  simp only [mean, tsum_fintype]
  exact analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum _ fun i _ => h i)

theorem continuous_meanSq {T : Type*} [TopologicalSpace T] {q : T → X → ℂ}
    (h : ∀ i, Continuous (fun z => q z i)) :
    Continuous (fun z => meanSq (q z)) := by
  let := Fintype.ofFinite X
  simp only [meanSq, tsum_fintype]
  fun_prop

theorem mean_add (p q : X → ℂ) :
    mean (fun x => p x + q x) = mean p + mean q := by
  let := Fintype.ofFinite X
  simp only [mean_eq, Finset.expect_add_distrib]

theorem mean_sub (p q : X → ℂ) :
    mean (fun x => p x - q x) = mean p - mean q := by
  simp only [sub_eq_add_neg, mean_add, mean_neg]

theorem meanSq_add (p q : X → ℂ) :
    meanSq (fun x => p x + q x) ≤ 2 * (meanSq p + meanSq q) := by
  let := Fintype.ofFinite X
  rw [meanSq_eq, meanSq_eq, meanSq_eq, ← Finset.expect_add_distrib, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro x _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans ?_
  nlinarith [sq_nonneg (‖p x‖ - ‖q x‖)]

theorem meanSq_sub (p q : X → ℂ) :
    meanSq (fun x => p x - q x) ≤ 2 * (meanSq p + meanSq q) := by
  simpa only [meanSq_neg, sub_eq_add_neg] using meanSq_add p (fun x => -q x)

theorem mean_prod (q : X × Y → ℂ) :
    mean q = mean (fun x => mean (fun y => q (x,y))) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [mean_eq]
  rw [← Finset.univ_product_univ, Finset.expect_product]

variable [Nonempty X]

theorem mean_const (a : ℂ) : mean (fun _ : X => a) = a := by
  let := Fintype.ofFinite X
  rw [mean_eq, Fintype.expect_const]

theorem meanSq_const (a : ℂ) : meanSq (fun _ : X => a) = ‖a‖ ^ 2 := by
  let := Fintype.ofFinite X
  rw [meanSq_eq, Fintype.expect_const]

theorem meanSq_le {q : X → ℂ} {C : ℝ} (h : ∀ x, ‖q x‖ ≤ C) :
    meanSq q ≤ C ^ 2 := by
  let := Fintype.ofFinite X
  rw [meanSq_eq]
  exact Finset.expect_le Finset.univ_nonempty fun x _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h x) _

theorem meanSq_const_add (a : ℂ) (q : X → ℂ) :
    meanSq (fun x => a + q x) = ‖a‖ ^ 2 + 2 * ⟪a, mean q⟫ + meanSq q := by
  let := Fintype.ofFinite X
  have inner_mean : 𝔼 x, ⟪a, q x⟫ = ⟪a, mean q⟫ := by
    rw [mean_eq]
    exact (map_expect ((innerₛₗ ℝ a).restrictScalars NNRat) q _).symm
  rw [meanSq_eq, meanSq_eq]
  simp only [norm_add_sq_real, Finset.expect_add_distrib, ← Finset.mul_expect,
    inner_mean, Fintype.expect_const]

theorem mean_center (q : X → ℂ) : mean (fun x => q x - mean q) = 0 := by
  rw [mean_sub, mean_const, sub_self]

theorem meanSq_center (q : X → ℂ) :
    ‖mean q‖ ^ 2 + meanSq (fun x => q x - mean q) = meanSq q := by
  simpa [mean_center] using (meanSq_const_add (mean q) (fun x => q x - mean q)).symm

theorem meanSq_center_le (q : X → ℂ) : meanSq (fun x => q x - mean q) ≤ meanSq q :=
  (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (meanSq_center q)

variable [Nonempty Y]

theorem mean_prod_add (p : X → ℂ) (q : Y → ℂ) :
    mean (fun xy : X × Y => p xy.1 + q xy.2) = mean p + mean q := by
  rw [mean_prod]
  simp only [mean_add, mean_const]

theorem meanSq_prod_add (p : X → ℂ) {q : Y → ℂ} (h : mean q = 0) :
    meanSq (fun xy : X × Y => p xy.1 + q xy.2) = meanSq p + meanSq q := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [meanSq_eq, ← Finset.univ_product_univ, Finset.expect_product]
  have inner_sum x : 𝔼 y, ‖p x + q y‖ ^ 2 = ‖p x‖ ^ 2 + meanSq q := by
    simpa only [h, inner_zero_right, mul_zero, add_zero, meanSq_eq]
      using meanSq_const_add (p x) q
  simp only [inner_sum, Finset.expect_add_distrib, Fintype.expect_const, ← meanSq_eq]

end OAI.Analysis.FiniteMean
