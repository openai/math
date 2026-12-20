module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Euler characteristics

Short elementary lemma for applying the divisor long exact sequence.
We use real-valued Euler characteristics.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.RRAux

open Module Filter

universe u v w

variable (K : Type*) [DivisionRing K]
variable (U : ℕ → Type u) (V : ℕ → Type v) (W : ℕ → Type w)
variable [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
variable [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
variable [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]

/-- Euler characteristic of a graded vector space. -/
def euler : ℝ := ∑ᶠ i : ℕ, (-1 : ℝ) ^ i * (finrank K (U i) : ℝ)

theorem euler_sum (n : ℕ) (hn : ∀ i ≥ n, Subsingleton (U i)) :
    euler K U = ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * (finrank K (U i) : ℝ) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply Finset.mem_range.mpr
  by_contra! he
  have := hn i he
  exact hi (by dsimp only; rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero])

theorem euler_concentrated (q : ℕ) (h : ∀ i, i ≠ q → Subsingleton (U i)) :
    euler K U = (-1 : ℝ) ^ q * (finrank K (U q) : ℝ) := by
  refine finsum_eq_single _ q ?_
  intro i hi
  have := h i hi
  rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

theorem abs_euler_concentrated (q : ℕ) (h : ∀ i, i ≠ q → Subsingleton (U i)) :
    |euler K U| = finrank K (U q) := by
  rw [euler_concentrated _ _ _ h, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (Nat.cast_nonneg _)]

theorem euler_zero (h : ∀ i, Subsingleton (U i)) : euler K U = 0 := by
  rw [euler_sum _ _ 0 (fun i _ => h i)]
  simp

variable {K U V W}

theorem euler_equiv (e : ∀ i, U i ≃ₗ[K] V i) : euler K U = euler K V := by
  unfold euler
  congr 1
  funext i
  rw [(e i).finrank_eq]

variable [∀ i, FiniteDimensional K (U i)]
variable [∀ i, FiniteDimensional K (V i)]
variable [∀ i, FiniteDimensional K (W i)]

/-- Euler additivity from long exact sequence. -/
theorem euler_add
    (hu : ∀ᶠ i in atTop, Subsingleton (U i))
    (hv : ∀ᶠ i in atTop, Subsingleton (V i))
    (hw : ∀ᶠ i in atTop, Subsingleton (W i))
    (f : ∀ i, U i →ₗ[K] V i) (g : ∀ i, V i →ₗ[K] W i) (h : ∀ i, W i →ₗ[K] U (i+1))
    (h0 : Function.Injective (f 0))
    (hfg : ∀ i, Function.Exact (f i) (g i))
    (hgh : ∀ i, Function.Exact (g i) (h i))
    (hhf : ∀ i, Function.Exact (h i) (f (i+1))) :
    euler K V = euler K U + euler K W := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hu.and (hv.and hw))
  let r (i : ℕ) := (-1 : ℝ) ^ i * (finrank K (LinearMap.ker (f i)) : ℝ)
  have rn : r n = 0 := by
    have := (hn n le_rfl).1
    dsimp only [r]
    rw [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  have r0 : r 0 = 0 := by
    dsimp only [r]
    rw [LinearMap.ker_eq_bot.mpr h0]
    simp
  rw [euler_sum K V n (fun i hi => (hn i hi).2.1),
    euler_sum K U n (fun i hi => (hn i hi).1),
    euler_sum K W n (fun i hi => (hn i hi).2.2),
    ← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have ht : (∑ i ∈ Finset.range n, (r (i+1) - r i)) = 0 := by
    rw [Finset.sum_range_sub, rn, r0, sub_self]
  refine (Finset.sum_congr rfl ?_).trans ht
  intro i _
  dsimp only [r]
  rw [← (f i).finrank_range_add_finrank_ker, ← (g i).finrank_range_add_finrank_ker,
    ← (h i).finrank_range_add_finrank_ker, (hfg i).linearMap_ker_eq,
    (hgh i).linearMap_ker_eq, (hhf i).linearMap_ker_eq, pow_succ]
  simp only [Nat.cast_add]
  ring

end OAI.NumberTheory.BSD.RADCOM.RRAux
