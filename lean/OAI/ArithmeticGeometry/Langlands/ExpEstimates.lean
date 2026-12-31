module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Estimates inside the p-adic exponential disk

We prove that both the factorial coefficients and the logarithmic coefficients
satisfy a uniform bound of the form `R^(-n)` for terms of degree `n+1`.
-/

@[expose] public noncomputable section

open NormedSpace IsUltrametricDist
open scoped ENNReal

namespace OAI.ArithmeticGeometry.Langlands

/-- The radius of the p-adic exponential series (for scalars). -/
def pExpRadius (p : ℕ) : ℝ := (p : ℝ) ^ (-1 / ((p : ℝ) - 1))

variable (p : ℕ) [Fact p.Prime]

private lemma hp : 1 < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

lemma pExpRadius_pos : 0 < pExpRadius p :=
  Real.rpow_pos_of_pos (zero_lt_one.trans (hp p)) _

lemma pExpRadius_lt_one : pExpRadius p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (hp p)
    (div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (hp p)))

lemma norm_padic_inv_natCast {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℚ_[p])⁻¹‖ = (p : ℝ) ^ (padicValNat p n) := by
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn),
    Padic.valuation_natCast, zpow_neg, zpow_natCast, inv_inv]

lemma pExpRadius_factorial (n : ℕ) :
    ‖((n + 1).factorial : ℚ_[p])⁻¹‖ ≤ (pExpRadius p)⁻¹ ^ n := by
  have hp0 := zero_lt_one.trans (hp p)
  rw [norm_padic_inv_natCast p (Nat.factorial_ne_zero _), ← Real.rpow_natCast,
    pExpRadius, ← Real.rpow_neg hp0.le, ← Real.rpow_mul_natCast hp0.le]
  apply Real.rpow_le_rpow_of_exponent_le (hp p).le
  rw [neg_div, neg_neg, one_div, inv_mul_eq_div]
  apply (le_div_iff₀ (sub_pos.mpr (hp p))).mpr
  rw [mul_comm, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (Fact.out : p.Prime).one_lt.le]
  exact_mod_cast Nat.le_of_lt_succ
    (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (Nat.succ_ne_zero n))

lemma pExpRadius_succ (n : ℕ) :
    ‖((n + 1 : ℕ) : ℚ_[p])⁻¹‖ ≤ (pExpRadius p)⁻¹ ^ n := by
  refine le_trans ?_ (pExpRadius_factorial p n)
  rw [norm_padic_inv_natCast p (Nat.succ_ne_zero _),
    norm_padic_inv_natCast p (Nat.factorial_ne_zero _)]
  apply pow_le_pow_right₀ (hp p).le
  rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
  exact Nat.le_add_right _ _

lemma norm_padic_inv_natCast_le (n : ℕ) :
    ‖(n : ℚ_[p])⁻¹‖ ≤ (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [norm_padic_inv_natCast p hn]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (pow_padicValNat_dvd (p := p))

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]

lemma pExpRadius_le :
    ENNReal.ofReal (pExpRadius p) ≤ (expSeries ℚ_[p] A).radius := by
  have hr := pExpRadius_pos p
  refine FormalMultilinearSeries.le_radius_of_bound _ (max ‖expSeries ℚ_[p] A 0‖ (pExpRadius p))
    (r := (pExpRadius p).toNNReal) ?_
  rintro (_ | n)
  · simpa only [pow_zero, mul_one] using le_max_left _ _
  refine le_max_of_le_right ?_
  rw [Real.coe_toNNReal _ hr.le, expSeries_eq_ofScalars]
  refine (mul_le_mul_of_nonneg_right
    ((FormalMultilinearSeries.ofScalars_norm_le _ _ _ (Nat.succ_pos n)).trans
      (pExpRadius_factorial p n)) (by positivity)).trans ?_
  rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, one_mul]

lemma mem_pExpRadius {x : A} (hx : ‖x‖ < pExpRadius p) :
    x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (pExpRadius_pos p) |>.mpr hx)
    (pExpRadius_le p)

namespace Sen

variable [IsUltrametricDist A]

omit [NormedAlgebra ℚ_[p] A] in
lemma norm_pow_sub_pow_le {x y : A} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (n : ℕ) : ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ r ^ n * ‖x - y‖ := by
  have hr := (norm_nonneg x).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ y, ← sub_add_sub_cancel _ (x ^ (n + 1) * y), ← mul_sub, ← sub_mul]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_pow_le' x (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg x) hx _))
        (norm_nonneg _))
    · rw [pow_succ r, mul_right_comm]
      exact (norm_mul_le _ _).trans (mul_le_mul ih hy (norm_nonneg _) (by positivity))

lemma norm_taylor_le {x y : A} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (hr : r < pExpRadius p)
    (c : ℕ → ℚ_[p]) (hc0 : c 0 = 1) (hc : ∀ n, ‖c n‖ ≤ (pExpRadius p)⁻¹ ^ n)
    {X Y : A} (hX : HasSum (fun n ↦ c n • x ^ (n + 1)) X)
    (hY : HasSum (fun n ↦ c n • y ^ (n + 1)) Y) :
    ‖X - Y - (x - y)‖ ≤ (r / pExpRadius p) * ‖x - y‖ := by
  have h := (hasSum_nat_add_iff' 1).mpr (hX.sub hY)
  simp only [Finset.sum_range_one, hc0, zero_add, pow_one, one_smul] at h
  rw [← h.tsum_eq]
  apply norm_tsum_le_of_forall_le
  intro n
  rw [← smul_sub, norm_smul]
  have hR := pExpRadius_pos p
  have hr0 := (norm_nonneg x).trans hx
  refine (mul_le_mul (hc _) (norm_pow_sub_pow_le hx hy _) (norm_nonneg _)
    (by positivity)).trans ?_
  rw [← mul_assoc, ← mul_pow, inv_mul_eq_div]
  gcongr
  exact pow_le_of_le_one (by positivity) ((div_lt_one hR).mpr hr).le (Nat.succ_ne_zero _)

omit [NormedAlgebra ℚ_[p] A] in
lemma norm_eq_of_linear {x y : A} {r : ℝ} (hr : r < pExpRadius p)
    (h : ‖x - y‖ ≤ (r / pExpRadius p) * ‖y‖) : ‖x‖ = ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa using h
  have h' := h.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hy)
    ((div_lt_one (pExpRadius_pos p)).mpr hr))
  rw [← sub_add_cancel x y, norm_add_eq_max_of_norm_ne_norm h'.ne, max_eq_right h'.le]

end Sen

variable [CompleteSpace A]

lemma hasSum_exp_sub_one {x : A} (hx : ‖x‖ < pExpRadius p) :
    HasSum (fun n ↦ ((n + 1).factorial : ℚ_[p])⁻¹ • x ^ (n + 1)) (exp x - 1) := by
  simpa using (hasSum_nat_add_iff' 1).mpr
    (expSeries_hasSum_exp_of_mem_ball' x (mem_pExpRadius p hx))

variable [IsUltrametricDist A]

lemma norm_exp_sub_exp_sub_le {x y : A} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (hr : r < pExpRadius p) :
    ‖exp x - exp y - (x - y)‖ ≤ (r / pExpRadius p) * ‖x - y‖ := by
  simpa only [sub_sub_sub_cancel_right] using Sen.norm_taylor_le p hx hy hr
    (fun n ↦ ((n + 1).factorial : ℚ_[p])⁻¹) (by simp) (pExpRadius_factorial p)
    (hasSum_exp_sub_one p (hx.trans_lt hr)) (hasSum_exp_sub_one p (hy.trans_lt hr))

lemma norm_exp_sub_one_sub_le {x : A} (hx : ‖x‖ < pExpRadius p) :
    ‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 / pExpRadius p := by
  simpa only [exp_zero, sub_zero, div_mul_eq_mul_div, sq] using
    norm_exp_sub_exp_sub_le p le_rfl (show ‖(0 : A)‖ ≤ ‖x‖ by simp) hx

lemma norm_exp_sub_exp {x y : A} (hx : ‖x‖ < pExpRadius p) (hy : ‖y‖ < pExpRadius p) :
    ‖exp x - exp y‖ = ‖x - y‖ :=
  Sen.norm_eq_of_linear p (max_lt hx hy)
    (norm_exp_sub_exp_sub_le p (le_max_left _ _) (le_max_right _ _) (max_lt hx hy))

lemma norm_exp_sub_one {x : A} (hx : ‖x‖ < pExpRadius p) : ‖exp x - 1‖ = ‖x‖ := by
  simpa only [exp_zero, sub_zero] using
    norm_exp_sub_exp p hx (y := 0) (by rw [norm_zero]; exact pExpRadius_pos p)

end OAI.ArithmeticGeometry.Langlands
