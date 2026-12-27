module

public import Mathlib.Algebra.Order.Field.Rat

/-!
# Single smoothing scalar at a moment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

/-- The scalar at moment index `t` (weight `t+1` specialization),
for smoothing parameter `c`. -/
def sieve (t c : ℕ) : ℚ :=
  (c : ℚ)^2 - ((c : ℚ)⁻¹)^t

lemma sieve_pos (t : ℕ) {c : ℕ} (hc : 1 < c) : 0 < sieve t c := by
  have c1 : (1 : ℚ) < c := by exact_mod_cast hc
  have c0 := zero_lt_one.trans c1
  exact sub_pos.mpr ((pow_le_one₀ (inv_pos.mpr c0).le (inv_le_one_of_one_le₀ c1.le)).trans_lt
    (one_lt_pow₀ c1 (by decide)))

lemma sieve_ne_zero (t : ℕ) {c : ℕ} (hc : 1 < c) : sieve t c ≠ 0 :=
  (sieve_pos t hc).ne'
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
