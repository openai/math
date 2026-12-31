module

public import OAI.RingTheory.Langlands.LogLimit

/-!
# Log and exp in a p-adic Banach algebra

For a unit in the open ball around 1 we have a continuous, functorial
logarithm. Commuting products go to sums. On the smaller exponential
disk this is an isometry and is inverse to `NormedSpace.exp`.

Use `mem_pExpRadius` to apply standard results, e.g.
`NormedSpace.exp_add_of_commute_of_mem_ball`.
-/

public noncomputable section

open Filter NormedSpace IsUltrametricDist
open scoped Topology

namespace OAI.ArithmeticGeometry.Langlands

open RingTheory.Langlands

variable {A : Type*} [NormedRing A]

namespace Sen
variable [IsUltrametricDist A]

lemma norm_mul_sub_one_le_max {x y : A} (hy : ‖y - 1‖ ≤ 1) :
    ‖x * y - 1‖ ≤ max ‖x - 1‖ ‖y - 1‖ := by
  have h : x * y - 1 = (x - 1) * (y - 1) + ((x - 1) + (y - 1)) := by
    rw [mul_sub, sub_mul, one_mul, mul_one]; abel
  rw [h]
  exact (norm_add_le_max _ _).trans (max_le
    ((norm_mul_le _ _).trans (le_max_of_le_left (mul_le_of_le_one_right (norm_nonneg _) hy)))
    (norm_add_le_max _ _))

lemma norm_mul_sub_one_lt_one {x y : A} (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) :
    ‖x * y - 1‖ < 1 :=
  (norm_mul_sub_one_le_max hy.le).trans_lt (max_lt hx hy)

lemma norm_pow_sub_one_le {x : A} (hx : ‖x - 1‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - 1‖ ≤ ‖x - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact (norm_mul_sub_one_le_max hx).trans (max_le ih le_rfl)

lemma norm_pow_sub_one_lt_one {x : A} (hx : ‖x - 1‖ < 1) (n : ℕ) :
    ‖x ^ n - 1‖ < 1 :=
  (norm_pow_sub_one_le hx.le n).trans_lt hx

end Sen

open Sen

variable (p : ℕ) [Fact p.Prime]
variable [NormedAlgebra ℚ_[p] A] [CompleteSpace A]
include p

private lemma p_pow_ne (k : ℕ) : ((p ^ k : ℕ) : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (pow_ne_zero k (Fact.out : p.Prime).ne_zero)

lemma tendsto_pow_p_pow {x : A} (hx : ‖x - 1‖ < 1) :
    Tendsto (fun k : ℕ ↦ x ^ (p ^ k)) atTop (𝓝 1) := by
  simpa only [smul_inv_smul₀ (p_pow_ne p _), sub_add_cancel, zero_smul, zero_add] using
    ((p_pow_tendsto p).smul (tendsto_pLog p hx)).add_const 1

variable [IsUltrametricDist A]

lemma pLog_mul_of_commute {x y : A} (h : Commute x y) (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) :
    pLog (x * y) = pLog x + pLog y := by
  apply tendsto_nhds_unique (tendsto_pLog p (norm_mul_sub_one_lt_one hx hy))
  have ht := ((tendsto_pLog p hx).mul (tendsto_pow_p_pow p hy)).add (tendsto_pLog p hy)
  rw [mul_one] at ht
  refine ht.congr (fun k ↦ ?_)
  rw [smul_mul_assoc, ← smul_add, sub_mul, one_mul, sub_add_sub_cancel, h.mul_pow]

lemma pLog_pow {x : A} (hx : ‖x - 1‖ < 1) (n : ℕ) :
    pLog (x ^ n) = n • pLog x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pLog_mul_of_commute p ((Commute.refl x).pow_left n)
      (norm_pow_sub_one_lt_one hx n) hx, ih, succ_nsmul]

omit [IsUltrametricDist A] in
private lemma neg_pLog_sum {x : A} (hx : ‖x - 1‖ < pExpRadius p) :
    HasSum (fun n ↦ ((n + 1 : ℕ) : ℚ_[p])⁻¹ • (1 - x) ^ (n + 1)) (-pLog x) := by
  simpa only [pLogTerm_eq ℚ_[p], neg_neg] using
    (hasSum_pLog p (hx.trans (pExpRadius_lt_one p))).neg

lemma norm_pLog_sub_pLog_sub_le {x y : A} {r : ℝ}
    (hx : ‖x - 1‖ ≤ r) (hy : ‖y - 1‖ ≤ r) (hr : r < pExpRadius p) :
    ‖pLog x - pLog y - (x - y)‖ ≤ (r / pExpRadius p) * ‖x - y‖ := by
  simpa only [neg_sub_neg, sub_sub_sub_cancel_left] using norm_taylor_le p
    (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev]) hr
    (fun n ↦ ((n + 1 : ℕ) : ℚ_[p])⁻¹) (by simp) (pExpRadius_succ p)
    (neg_pLog_sum p (hy.trans_lt hr)) (neg_pLog_sum p (hx.trans_lt hr))

lemma norm_pLog_sub_le {x : A} (hx : ‖x - 1‖ < pExpRadius p) :
    ‖pLog x - (x - 1)‖ ≤ ‖x - 1‖ ^ 2 / pExpRadius p := by
  simpa only [pLog_one, sub_zero, div_mul_eq_mul_div, sq] using
    norm_pLog_sub_pLog_sub_le p le_rfl (y := 1) (by simp) hx

lemma norm_pLog_sub_pLog {x y : A} (hx : ‖x - 1‖ < pExpRadius p)
    (hy : ‖y - 1‖ < pExpRadius p) :
    ‖pLog x - pLog y‖ = ‖x - y‖ :=
  norm_eq_of_linear p (max_lt hx hy)
    (norm_pLog_sub_pLog_sub_le p (le_max_left _ _) (le_max_right _ _) (max_lt hx hy))

lemma norm_pLog {x : A} (hx : ‖x - 1‖ < pExpRadius p) :
    ‖pLog x‖ = ‖x - 1‖ := by
  simpa only [pLog_one, sub_zero] using norm_pLog_sub_pLog p hx
    (y := 1) (by simpa using pExpRadius_pos p)

lemma pExp_nsmul {x : A} (hx : ‖x‖ < pExpRadius p) (n : ℕ) :
    exp (n • x) = exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : Commute (n • x) x := by rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm]
    rw [succ_nsmul, exp_add_of_commute_of_mem_ball hc
      (mem_pExpRadius p ((norm_nsmul_le x n).trans_lt hx)) (mem_pExpRadius p hx), ih, pow_succ]

lemma pLog_exp {x : A} (hx : ‖x‖ < pExpRadius p) : pLog (exp x) = x := by
  have he : ‖exp x - 1‖ < 1 := by
    rw [norm_exp_sub_one p hx]
    exact hx.trans (pExpRadius_lt_one p)
  apply tendsto_nhds_unique (tendsto_pLog p he)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := (p_pow_tendsto p).norm.mul_const (‖x‖ ^ 2 / pExpRadius p)
  rw [norm_zero, zero_mul] at ht
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ht
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (p_pow_ne p k))
  rw [← norm_smul, smul_sub, smul_inv_smul₀ (p_pow_ne p k), ← pExp_nsmul p hx,
    ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, ← sq, ← mul_pow, ← norm_smul,
    Nat.cast_smul_eq_nsmul]
  exact norm_exp_sub_one_sub_le p ((norm_nsmul_le x _).trans_lt hx)

lemma exp_pLog {x : A} (hx : ‖x - 1‖ < pExpRadius p) : exp (pLog x) = x := by
  have hl : ‖pLog x‖ < pExpRadius p := by rwa [norm_pLog p hx]
  have he : ‖exp (pLog x) - 1‖ < pExpRadius p := by rwa [norm_exp_sub_one p hl]
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_pLog_sub_pLog p he hx, pLog_exp p hl,
    sub_self, norm_zero]

lemma pLog_mul {B : Type*} [NormedCommRing B] [NormedAlgebra ℚ_[p] B]
    [CompleteSpace B] [IsUltrametricDist B] {x y : B}
    (hx : ‖x - 1‖ < 1) (hy : ‖y - 1‖ < 1) :
    pLog (x * y) = pLog x + pLog y :=
  pLog_mul_of_commute p (Commute.all _ _) hx hy

lemma pLog_eq_zero_iff {x : A} (hx : ‖x - 1‖ < 1) :
    pLog x = 0 ↔ ∃ n : ℕ, x ^ (p ^ n) = 1 := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := ((tendsto_pow_p_pow p hx).eventually
      (Metric.ball_mem_nhds _ (pExpRadius_pos p))).exists
    rw [dist_eq_norm] at hn
    exact ⟨n, by rw [← exp_pLog p hn, pLog_pow p hx, h, smul_zero, exp_zero]⟩
  · rintro ⟨n, hn⟩
    have h : ((p ^ n : ℕ) : ℚ_[p]) • pLog x = 0 := by
      rw [Nat.cast_smul_eq_nsmul, ← pLog_pow p hx, hn, pLog_one]
    exact (smul_eq_zero.mp h).resolve_left (p_pow_ne p n)

lemma inv_le_pExpRadius : (p : ℝ)⁻¹ ≤ pExpRadius p := by
  have hp : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  rw [← Real.rpow_neg_one, pExpRadius]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  rw [le_div_iff₀ (by linarith : 0 < (p : ℝ) - 1)]
  linarith

end OAI.ArithmeticGeometry.Langlands
