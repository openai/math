module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Semiring amplification

For the direct sum identity of Paper 1 `realization:F:sum`: binomial trick,
in the spirit of the method of types, for a multiplicative value on a semiring.
We only need some possibly much *weaker* subadditivity on individual approximants;
multiplicativity upgrades it to exact subadditivity. And just the normalization
on naturals plus monotonicity gives the other direction, also by amplification.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open scoped ENNReal
open Filter

/-- Properties and normalization of a multiplicative valuation candidate. -/
structure MultiplicativePrice {S : Type*} [CommSemiring S] (v : S → ℝ≥0∞) : Prop where
  mul (a b) : v (a * b) = v a * v b
  natCast (n : ℕ) : v n = n
  mono (a b) : v a ≤ v (a + b)

namespace MultiplicativePrice


private lemma le_of_amplify {a b : ℝ≥0∞}
    (h : ∀ n : ℕ, a ^ (n + 1) ≤ ((n : ℝ≥0∞) + 2) * b ^ (n + 1)) : a ≤ b := by
  by_contra! hb
  have bf : b ≠ ⊤ := (hb.trans_le le_top).ne
  have af : a ≠ ⊤ := by
    simpa using ne_top_of_le_ne_top (by finiteness) (h 0)
  have hba : b.toReal < a.toReal := (ENNReal.toReal_lt_toReal bf af).mpr hb
  have ha := lt_of_le_of_lt ENNReal.toReal_nonneg hba
  let r := b.toReal / a.toReal
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < 1 := (div_lt_one ha).mpr hba
  have ht : Tendsto (fun n : ℕ => ((n : ℝ)+2) * r ^ (n+1)) atTop (nhds 0) := by
    simpa [add_mul, pow_succ, mul_assoc] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 1 hr hr').add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul 2)).mul_const r
  apply (show (0:ℝ) < 1 from zero_lt_one).not_ge
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  dsimp [r]
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  simpa [ENNReal.toReal_add] using ENNReal.toReal_mono (by finiteness) (h n)

variable {S : Type*} [CommSemiring S] {v : S → ℝ≥0∞}

theorem pow (h : MultiplicativePrice v) (x : S) (n : ℕ) : v (x ^ n) = v x ^ n := by
  induction n with
  | zero => simpa using h.natCast 1
  | succ n ih => rw [pow_succ, pow_succ, h.mul, ih]

/-- Lot sizes are measured in the same units (`v n = n`). -/
theorem add_le (h : MultiplicativePrice v) (x y : S) :
    v x + v y ≤ v (x + y) := by
  refine le_of_amplify fun n => ?_
  rw [add_pow, ← h.pow]
  apply (Finset.sum_le_card_nsmul _ _ (v ((x+y)^(n+1))) ?_).trans
  · simp [nsmul_eq_mul, add_assoc, one_add_one_eq_two]
  intro j hj
  rw [← h.pow, ← h.pow, ← h.natCast, ← h.mul, ← h.mul, add_pow,
    ← Finset.add_sum_erase _ _ hj]
  exact h.mono _ _

/-- A (soft) subadditive approximant, in possibly another unit exponent. -/
theorem approx_le (h : MultiplicativePrice v) (c : S → ℝ≥0∞) (p : ℝ) (hp : 0 < p)
    (cv : ∀ x, c x ≤ v x ^ p) (cm : ∀ x y, c x * c y ≤ c (x * y))
    (ca : ∀ x y, c (x + y) ≤ c x + c y)
    (x y : S) : c (x + y) ≤ (v x + v y) ^ p := by
  refine le_of_amplify fun n => ?_
  have cp (z : S) : c z ^ (n+1) ≤ c (z^(n+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ z]
      exact (mul_le_mul_left ih _).trans (cm _ _)
  have vz : v 0 = 0 := by simpa using h.natCast 0
  have cs (s : Finset ℕ) (f : ℕ → S) : c (∑ i ∈ s, f i) ≤ ∑ i ∈ s, c (f i) := by
    induction s using Finset.induction_on with
    | empty => simpa [vz, hp] using cv 0
    | insert _ _ ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ca _ _).trans (by gcongr)
  apply (cp _).trans
  rw [add_pow]
  rw [← ENNReal.rpow_mul_natCast, mul_comm p, ENNReal.rpow_natCast_mul]
  apply (cs _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ (((v x + v y)^(n+1))^p) ?_).trans
  · simp [nsmul_eq_mul, add_assoc, one_add_one_eq_two]
  intro j hj
  apply (cv _).trans
  apply ENNReal.rpow_le_rpow _ hp.le
  rw [h.mul, h.natCast, h.mul, h.pow, h.pow, add_pow]
  rw [← Finset.add_sum_erase _ _ hj]
  exact le_self_add

end MultiplicativePrice
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork
