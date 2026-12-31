module

public import OAI.ArithmeticGeometry.Langlands.PadicBanachLog

/-!
# A factorization of log(1+x)
-/

open IsUltrametricDist

namespace OAI.ArithmeticGeometry.Langlands

open RingTheory.Langlands

variable (p : ℕ) [Fact p.Prime]
variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A]
variable [IsUltrametricDist A]

public lemma exists_pLog_factor {x : A} (hx : ‖x‖ < pExpRadius p) :
    ∃ y : A, ‖x * y‖ < 1 ∧ pLog (1 + x) = x * (1 + x * y) := by
  let c (n : ℕ) : ℚ_[p] := -(((n + 1 + 1 : ℕ) : ℚ_[p])⁻¹)
  let f (n : ℕ) := c n • (-x) ^ n
  have hr := pExpRadius_pos p
  have ht := (div_lt_one hr).mpr hx
  have ht0 : 0 ≤ ‖x‖ / pExpRadius p := by positivity
  have hc (n) : ‖c n‖ ≤ (pExpRadius p)⁻¹ ^ (n + 1) := by
    dsimp [c]
    rw [norm_neg]
    exact pExpRadius_succ p (n + 1)
  have hs : Summable f := by
    apply (summable_nat_add_iff 1).mp
    apply ((summable_nat_add_iff 1).mpr
      ((summable_geometric_of_lt_one ht0 ht).mul_left (pExpRadius p)⁻¹)).of_norm_bounded
    intro n
    dsimp [f]
    rw [norm_smul]
    refine (mul_le_mul (hc (n + 1)) (norm_pow_le' (-x) (Nat.succ_pos n))
      (norm_nonneg _) (by positivity)).trans ?_
    rw [norm_neg, pow_succ', mul_assoc, ← mul_pow, inv_mul_eq_div _ ‖x‖]
  refine ⟨∑' n, f n, ?_, ?_⟩
  · rw [← (hs.hasSum.mul_left x).tsum_eq]
    refine lt_of_le_of_lt (norm_tsum_le_of_forall_le fun n ↦ ?_) ht
    rw [← norm_neg, ← neg_mul]
    dsimp [f]
    rw [mul_smul_comm, ← pow_succ', norm_smul]
    refine (mul_le_mul (hc n) (norm_pow_le' (-x) (Nat.succ_pos n))
      (norm_nonneg _) (by positivity)).trans ?_
    rw [norm_neg, ← mul_pow, inv_mul_eq_div]
    exact pow_le_of_le_one ht0 ht.le (Nat.succ_ne_zero _)
  · rw [mul_add, mul_one, ← sub_eq_iff_eq_add']
    have h := hasSum_pLog p (x := 1 + x)
      (by simpa using hx.trans (pExpRadius_lt_one p))
    have h' := (hasSum_nat_add_iff' 1).mpr h
    have h0 : pLogTerm (1 + x) 0 = x := by simp [pLogTerm_eq ℚ_[p]]
    rw [Finset.sum_range_one, h0] at h'
    apply h'.unique
    suffices (fun n ↦ pLogTerm (1 + x) (n + 1)) = fun n ↦ x * (x * f n) from
      this.symm ▸ (hs.hasSum.mul_left x).mul_left x
    funext n
    rw [pLogTerm_eq ℚ_[p]]
    dsimp [f, c]
    rw [mul_smul_comm, mul_smul_comm, neg_smul]
    simp [pow_succ']

end OAI.ArithmeticGeometry.Langlands
