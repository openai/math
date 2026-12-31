module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
# Alternating sum
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {N : ℕ} {x y : ℕ → A}

/-- Alternating sum of a finite sequence (totalized). -/
def altSum (x : ℕ → A) : A := ∑ᶠ i, (-1 : ℤ) ^ i • x i

lemma altSum_congr (h : ∀ i, x i = y i) : altSum x = altSum y :=
  congrArg _ (funext h)

lemma altSum_range (h : ∀ i ≥ N, x i = 0) :
    altSum x = ∑ i ∈ Finset.range N, (-1 : ℤ) ^ i • x i := by
  refine finsum_eq_sum_of_support_subset _ fun i hi => Finset.mem_range.mpr (lt_of_not_ge ?_)
  exact fun ge => hi (by dsimp only; rw [h i ge, smul_zero])

lemma altSum_single (h : ∀ i, x (i+1) = 0) : altSum x = x 0 := by
  rw [altSum_range (N := 1)]
  · simp
  · rintro (_|i) hi
    · cases hi
    · exact h i

lemma map_altSum {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (f : F) (h : ∀ i ≥ N, x i = 0) :
    f (altSum x) = altSum (fun i => f (x i)) := by
  rw [altSum_range h, altSum_range (N := N), map_sum]
  · simp_rw [map_zsmul]
  · intro i hi
    rw [h i hi, map_zero]

lemma altSum_exact {z : ℕ → A}
    (hx : ∀ i ≥ N, x i = 0) (hy : ∀ i ≥ N, y i = 0) (hz : ∀ i ≥ N, z i = 0)
    (w : ℕ → A) (w₀ : w 0 = 0) (wN : w N = 0)
    (h : ∀ i, x i + z i = y i + w i + w (i+1)) :
    altSum y = altSum x + altSum z := by
  let S (x : ℕ → A) (n : ℕ) := ∑ i ∈ Finset.range n, (-1 : ℤ) ^ i • x i
  have recS x n : S x (n+1) = S x n + (-1 : ℤ) ^ n • x n := Finset.sum_range_succ ..
  have e n : S y n = S x n + S z n + (-1 : ℤ) ^ n • w n := by
    induction n with
    | zero => simp [S, w₀]
    | succ n ih =>
      rw [recS, recS, recS, pow_succ, mul_neg_one, neg_smul, ih]
      rw [add_add_add_comm]
      rw [← smul_add, h, smul_add, smul_add]
      abel
  rw [altSum_range hy, altSum_range hx, altSum_range hz]
  simpa only [wN, smul_zero, add_zero] using e N

end OAI.NumberTheory.Langlands.AG
