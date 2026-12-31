module

public import OAI.NumberTheory.Langlands.TruncatedValuationCardinality
public import OAI.NumberTheory.Langlands.LocalFieldModulus

/-!
# Modulus as cardinality
-/

public section

namespace OAI.NumberTheory.Langlands.integers

open scoped NNReal

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

theorem card_quotient_span_modulus {x : integers K} (hx : (x : K) ≠ 0) :
    (Nat.card (integers K ⧸ Ideal.span {x}) : ℝ) = (modulus K x : ℝ)⁻¹ := by
  have h := mem_integers_iff.mp x.prop
  rw [← coe_ordInt hx, WithTop.coe_nonneg] at h
  lift ordInt (x : K) to ℕ using h with n hn
  have ho : ord K x = n := by rw [← coe_ordInt hx, ← hn]; norm_cast
  rw [card_quotient_span ho, coe_modulus_eq_zpow hx, ← hn, zpow_neg, zpow_natCast,
    inv_inv, Nat.cast_pow]

variable (K)

theorem card_quotient_span_p_pow (n : ℕ) :
    Nat.card (integers K ⧸ Ideal.span {((resChar K).val : integers K) ^ n}) =
      (resChar K).val ^ (n * absDegree K) := by
  apply Nat.cast_injective (R := ℝ)
  have hn : ((resChar K).val : K) ^ n ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (resChar K).prop.ne_zero)
  rw [card_quotient_span_modulus hn, coe_modulus]
  change ((‖((resChar K).val : K) ^ n‖) ^ _)⁻¹ = _
  rw [norm_pow, norm_resChar, ← pow_mul, inv_pow, inv_inv, Nat.cast_pow]

end OAI.NumberTheory.Langlands.integers
