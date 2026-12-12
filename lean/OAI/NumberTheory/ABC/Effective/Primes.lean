module

public import OAI.NumberTheory.ABC.Effective.Params
import OAI.NumberTheory.ABC.Effective.Bounds
import Mathlib.NumberTheory.Chebyshev

/-!
# Supply of auxiliary primes

Adapted from the argument at the end of §9 (conclusion of
one-target criterion); use Mathlib's elementary Chebyshev bound.
-/

namespace OAI.NumberTheory.ABC.Effective.Params

open Real

private lemma primes_up_to (x : ℝ) (h : 10000 ≤ x) :
    3 * x ^ 90 ≤ (Nat.primeCounting ⌊x ^ 100⌋₊ : ℝ) := by
  have hx : 1 ≤ x := le_trans (by norm_num) h
  have h100 : 1 < x ^ 100 := one_lt_pow₀ (lt_of_lt_of_le (by norm_num) h) (by decide)
  apply le_trans _ (Chebyshev.pi_ge' h100)
  rw [le_div_iff₀ (log_pos h100), log_pow, Nat.cast_ofNat]
  have hl := log_le_self (show 0 ≤ x from by linarith)
  have h1 : 3 * x ^ 90 * (100 * log x) ≤ 300 * x ^ 91 := by
    rw [show 300 * x ^ 91 = 3 * x ^ 90 * (100 * x) by ring]
    gcongr
  have h2 : log (x ^ 100 + 2) ≤ 3 + 100 * x := by
    calc
      _ ≤ log (3 * x ^ 100) := log_le_log (by positivity) (by linarith)
      _ ≤ _ := by
        rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat]
        linarith [log_le_self (show (0 : ℝ) ≤ 3 from by norm_num)]
  have h3 : (1/2 : ℝ) ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 from by norm_num)]
  have h4 : 10000 * x ^ 91 ≤ x ^ 100 := by
    rw [show x ^ 100 = x ^ 9 * x ^ 91 by ring]
    exact mul_le_mul_of_nonneg_right (h.trans (le_self_pow₀ hx (by decide))) (by positivity)
  linarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h100.le),
    show x ≤ x ^ 91 from le_self_pow₀ hx (by decide)]

/-- There are enough primes in the interval. -/
public theorem primes_card (P : Params) : P.H ^ 90 ≤ (P.primes.card : ℝ) := by
  have hsub : Nat.primesLE ⌊P.H ^ 100⌋₊ ⊆ Finset.range ⌈P.H ^ 50⌉₊ ∪ P.primes := by
    intro p hp
    rw [Finset.mem_union, Finset.mem_range]
    refine or_iff_not_imp_left.mpr fun h => ?_
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact P.mem_primes.mpr ⟨⟨Nat.ceil_le.mp (not_lt.mp h),
      (Nat.le_floor_iff (pow_nonneg P.H_pos.le _)).mp hle⟩, hpr⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
  rw [Finset.card_range, Nat.primesLE_card_eq_primeCounting] at hc
  replace hc := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_add] at hc
  have h : 10000 ≤ P.H :=
    (((le_trans (by norm_num) P.s_lo).trans P.s_le_k).trans P.k_le_X).trans P.X_le_H
  linarith [primes_up_to P.H h,
    Nat.ceil_lt_add_one (pow_nonneg P.H_pos.le 50),
    pow_le_pow_right₀ P.one_le_H (by decide : 50 ≤ 90),
    one_le_pow₀ (n := 90) P.one_le_H]

end OAI.NumberTheory.ABC.Effective.Params
