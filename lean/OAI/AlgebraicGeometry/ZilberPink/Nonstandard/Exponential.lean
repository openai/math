module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.StandardPart
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Exponential growth
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Nonstandard

open RealAPI

variable [M : World] [Arith M] {x y z : ★ ℝ}

theorem RealAPI.exp_nat_mul (n : ℕ) (x : ★ ℝ) : sExp ((n : ★ ℝ) * x) = sExp x ^ n := by
  induction n with
  | zero => simp [exp_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, exp_add, ih, pow_succ]

theorem RealAPI.log_le_self (hx : 0 < x) : sLog x ≤ x :=
  calc
    _ ≤ sLog x + 1 := le_add_of_nonneg_right zero_le_one
    _ ≤ sExp (sLog x) := add_one_le_exp _
    _ = x := exp_log hx

protected theorem Limited.exp (hx : Limited x) : Limited (sExp x) := by
  obtain ⟨n, hn⟩ := hx.exists_nat_gt
  suffices h : Limited (sExp 1) by
    refine (h.pow n).of_le (exp_pos _).le ?_
    rw [← exp_nat_mul, mul_one, exp_le_exp]
    exact hn.le
  have k := add_one_le_exp (M := M) (-(1/2))
  rw [exp_neg] at k
  have h : sExp (1/2 : ★ ℝ) ≤ 2 := by
    rw [← inv_le_inv₀ (by norm_num) (exp_pos _)]
    exact le_trans (by norm_num) k
  have l : Limited (sExp (1/2)) := (Limited.ofNat 2).of_le (exp_pos _).le h
  rw [show (1:★ ℝ) = 1/2 + 1/2 by norm_num, exp_add]
  exact l.mul l

open Filter in
private theorem exp_st_le (hx : Limited x) : Real.exp (st x) ≤ st (sExp x) := by
  apply le_of_tendsto (Real.tendsto_one_add_div_pow_exp (st x))
  obtain ⟨N, hN⟩ := hx.neg.exists_nat_gt
  filter_upwards [eventually_gt_atTop N] with n hn
  have hn0 : 0 < n := (Nat.zero_le _).trans_lt hn
  have hn' : (0:★ ℝ) < n := by exact_mod_cast hn0
  have hnt : ¬ Tiny n := not_tiny_of_st_ne_zero (by rw [st_natCast]; positivity)
  have hy := Limited.one.add (hx.div hnt)
  rw [← st_natCast n, ← hx.st_div hnt, ← st_one, ← Limited.one.st_add (hx.div hnt),
      ← hy.st_pow n]
  refine (hy.pow n).st_mono hx.exp ?_
  have hy0 : 0 ≤ 1 + x / (n : ★ ℝ) := by
    have h : -x < n := hN.trans (by exact_mod_cast hn)
    rw [← neg_le_iff_add_nonneg', le_div_iff₀ hn']
    linarith
  calc (1 + x / (n : ★ ℝ))^n
    _ ≤ sExp (x / (n : ★ ℝ)) ^ n := pow_le_pow_left₀ hy0 ((add_comm ..).trans_le (add_one_le_exp _)) _
    _ = sExp x := by rw [← exp_nat_mul, mul_div_cancel₀ _ hn'.ne']

theorem Limited.st_exp (hx : Limited x) : st (sExp x) = Real.exp (st x) := by
  refine le_antisymm ?_ (exp_st_le hx)
  have h := exp_st_le hx.neg
  rw [st_neg, Real.exp_neg, exp_neg, st_inv] at h
  exact (inv_le_inv₀ (Real.exp_pos _) ((Real.exp_pos _).trans_le (exp_st_le hx))).mp h

theorem limited_log (hx : 0 < st x) : Limited (sLog x) := by
  have hp := pos_of_st_pos hx
  have lx := limited_of_st_ne_zero hx.ne'
  have li := limited_inv (not_tiny_of_st_ne_zero hx.ne')
  have hlo := log_le_self (inv_pos.mpr hp)
  rw [log_inv] at hlo
  exact li.neg.between lx (neg_le.mp hlo) (log_le_self hp)

theorem st_log (hx : 0 < st x) : st (sLog x) = Real.log (st x) := by
  apply Real.exp_injective
  rw [Real.exp_log hx, ← (limited_log hx).st_exp, exp_log (pos_of_st_pos hx)]

theorem limited_rpow (hx : 0 < st x) (hy : Limited y) : Limited (x ^ y) := by
  rw [rpow_def_of_pos (pos_of_st_pos hx)]
  exact ((limited_log hx).mul hy).exp

theorem st_rpow (hx : 0 < st x) (hy : Limited y) : st (x ^ y) = st x ^ st y := by
  have l := limited_log hx
  rw [rpow_def_of_pos (pos_of_st_pos hx), (l.mul hy).st_exp, l.st_mul hy, st_log hx,
    Real.rpow_def_of_pos hx]

protected theorem Huge.log (hx : Huge x) : Huge (sLog x) := by
  intro n
  rw [← exp_lt_exp, exp_log hx.pos]
  exact (Limited.natCast n).exp.lt hx

protected theorem Huge.exp (hx : Huge x) : Huge (sExp x) :=
  hx.of_le ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

protected theorem Huge.rpow (hx : Huge x) (hy : ¬ Tiny y) (hy' : 0 ≤ y) : Huge (x ^ y) := by
  rw [rpow_def_of_pos hx.pos]
  exact (hx.log.mul_not_tiny hy hy').exp

theorem Huge.rpow_of_st (hx : Huge x) (hy : 0 < st y) : Huge (x ^ y) :=
  hx.rpow (not_tiny_of_st_ne_zero hy.ne') (pos_of_st_pos hy).le

theorem Huge.rpow_rat (hx : Huge x) {q : ℚ} (hq : 0 < q) : Huge (x ^ (q : ★ ℝ)) :=
  hx.rpow_of_st (by simpa)

protected theorem Huge.pow (hx : Huge x) {n : ℕ} (hn : n ≠ 0) : Huge (x ^ n) := by
  rw [← rpow_natCast]
  exact hx.rpow_of_st (by rw [st_natCast]; positivity)

protected theorem Tiny.rpow (hx : Tiny x) (hx' : 0 ≤ x) (hy : ¬ Tiny y) (hy' : 0 ≤ y) :
    Tiny (x ^ y) := by
  rcases hx'.eq_or_lt with h | h
  · have hy0 := Tiny.zero.lt_of_not_tiny hy hy'
    rw [← h, zero_rpow hy0.ne']; exact Tiny.zero
  have he := ((hx.inv h).rpow hy hy').inv
  rwa [← one_div x, div_rpow (M := M) zero_le_one hx', one_rpow, one_div, inv_inv] at he

theorem Tiny.rpow_of_st (hx : Tiny x) (hx' : 0 ≤ x) (hy : 0 < st y) : Tiny (x ^ y) :=
  hx.rpow hx' (not_tiny_of_st_ne_zero hy.ne') (pos_of_st_pos hy).le

protected theorem Limited.rpow (hx : Limited x) (hy : Limited y) (hx' : 0 ≤ x) (hy' : 0 ≤ y) :
    Limited (x ^ y) := by
  rcases le_total x 1 with h | h
  · exact Limited.one.of_le (rpow_nonneg hx' _) (by simpa [one_rpow] using rpow_le_rpow hx' h hy')
  · exact limited_rpow (by have := Limited.one.st_mono hx h; rw [st_one] at this; positivity) hy

protected theorem Huge.sqrt (hx : Huge x) : Huge (sSqrt x) := by
  rw [sqrt_eq_rpow]
  exact hx.rpow_of_st (by simp [one_div])

protected theorem Limited.sqrt (hx : Limited x) : Limited (sSqrt x) := by
  rcases le_total x 0 with h | h
  · simp [sqrt_eq_zero_of_nonpos h]
  · rw [sqrt_eq_rpow]
    exact hx.rpow (limited_of_st_ne_zero (by simp [one_div])) h (by positivity)

theorem Limited.st_sqrt (hx : Limited x) : st (sSqrt x) = Real.sqrt (st x) := by
  rcases le_total x 0 with h | h
  · rw [sqrt_eq_zero_of_nonpos h, st_zero,
      Real.sqrt_eq_zero_of_nonpos (by simpa using hx.st_mono .zero h)]
  · have he := hx.sqrt.st_pow 2
    rw [sq_sqrt h] at he
    rw [he, Real.sqrt_sq (st_nonneg (sqrt_nonneg _))]

protected theorem Tiny.sqrt (hx : Tiny x) : Tiny (sSqrt x) :=
  hx.limited.sqrt.st_zero_iff.mp (by rw [hx.limited.st_sqrt, hx.st_zero, Real.sqrt_zero])

theorem Huge.log_div_tiny (hx : Huge x) : Tiny (sLog x / x) := by
  let y := sSqrt x
  have hy : Huge y := hx.sqrt
  refine ((Limited.ofNat 2).div_huge hy).of_le (div_nonneg hx.log.nonneg hx.nonneg) ?_
  rw [← sq_sqrt hx.nonneg, sq]
  change sLog (y * y) / (y * y) ≤ 2 / y
  rw [log_mul hy.ne_zero hy.ne_zero, div_mul_eq_div_div,
    div_le_div_iff_of_pos_right hy.pos, div_le_iff₀ hy.pos, two_mul]
  exact add_le_add (log_le_self hy.pos) (log_le_self hy.pos)

end OAI.AlgebraicGeometry.ZilberPink.Nonstandard
