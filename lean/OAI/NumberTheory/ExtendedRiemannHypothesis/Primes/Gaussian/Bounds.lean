module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Kernel

/-!
# Exponential rates for the Gaussian argument

`T` is the logarithm of the prime scale; variance is `c*T`.
We work uniformly for `t` close to `T`, within relative `2*δ`.

With variance parameter `c` sufficiently small compared to `δ^2`
and rectangle height sufficiently large compared to `1/√c`, we can
truncate **both** in prime-log space (outside a very narrow window)
and in frequency space (even at fixed height). Both tail estimates
are arranged so we can use absolute convergence on the line at 2.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

/-- A common (loose) rate for errors before summing over primes or contour pieces. -/
def err (δ T : ℝ) : ℝ := Real.exp ((-1 / 2 + 3 * δ) * T)

lemma err_nonneg (δ T : ℝ) : 0 ≤ err δ T := (Real.exp_pos _).le

structure Window (δ c T t : ℝ) : Prop where
  pos : 0 < δ
  small : δ < 1 / 1000
  cpos : 0 < c
  narrow : c ≤ δ ^ 2 / 10 ^ 12
  large : 2 ≤ c * T
  near : |t - T| ≤ 2 * δ * T

namespace Window

variable {δ c T t : ℝ} (h : Window δ c T t)
include h

lemma Tpos : 0 < T :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h.large) h.cpos.le

lemma tpos : 0 < t := by
  nlinarith [h.small, h.Tpos, (abs_le.mp h.near).1]

lemma t_le : t ≤ 3 / 2 * T := by
  nlinarith [h.small, h.Tpos, (abs_le.mp h.near).2]

lemma thin : c ≤ δ := by nlinarith [h.narrow, h.pos, h.small]

lemma var_pos : 0 < c * T := mul_pos h.cpos h.Tpos

lemma density_tail (x : ℝ) (hx : δ * T / 20000 ≤ |x - t|) :
    density (c * T) (x - t) ≤ Real.exp (-x) * err δ T := by
  have hd : 0 ≤ δ * T := mul_nonneg h.pos.le h.Tpos.le
  have ha : 32 * c * T ^ 2 ≤ (x - t) ^ 2 := calc
    _ ≤ (δ * T / 20000) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right h.narrow (sq_nonneg T),
        mul_nonneg h.cpos.le (sq_nonneg T)]
    _ ≤ _ := by simpa using pow_le_pow_left₀ (by positivity) hx 2
  refine (density_le_exp (by linarith [h.large]) _).trans ?_
  rw [err, ← Real.exp_add, Real.exp_le_exp,
    div_le_iff₀ (mul_pos (by norm_num) h.var_pos)]
  have hc : c ≤ 1 := by linarith [h.thin, h.small]
  linarith only [ha, sq_nonneg (x - t - 2 * c * T),
    mul_le_mul_of_nonneg_left h.t_le h.var_pos.le,
    mul_le_mul_of_nonneg_right hc (mul_nonneg h.cpos.le (sq_nonneg T)),
    mul_nonneg hd h.var_pos.le, mul_nonneg h.cpos.le (sq_nonneg T)]

lemma left {z : ℂ} (hz : z.re ∈ Icc (1 / 2) (1 / 2 + δ)) :
    ‖kernel (c * T) t z‖ ≤ err δ T := by
  have hs : (z.re - 1) ^ 2 - z.im ^ 2 ≤ 1 := by
    nlinarith [hz.1, hz.2, h.small, sq_nonneg z.im]
  rw [norm_kernel, err, Real.exp_le_exp]
  linarith only [
    mul_le_mul_of_nonneg_left hs h.var_pos.le,
    mul_le_mul_of_nonneg_right h.thin h.Tpos.le,
    mul_le_mul_of_nonneg_right hz.2 h.tpos.le,
    mul_le_mul_of_nonneg_left h.t_le h.pos.le, (abs_le.mp h.near).1]

lemma high {z : ℂ} (hz : z.re ∈ Icc (1 / 2) 2) (hi : 32 ≤ c * z.im ^ 2) :
    ‖kernel (c * T) t z‖ ≤ err δ T * Real.exp (-(1 / 2) * z.im ^ 2) := by
  have hs : (z.re - 1) ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  rw [norm_kernel, err, ← Real.exp_add, Real.exp_le_exp]
  linarith only [
    mul_le_mul_of_nonneg_left hs h.var_pos.le,
    mul_le_mul_of_nonneg_right h.thin h.Tpos.le,
    mul_le_mul_of_nonneg_right hz.2 h.tpos.le,
    h.t_le,
    mul_le_mul_of_nonneg_right h.large (sq_nonneg z.im),
    mul_le_mul_of_nonneg_right hi h.Tpos.le,
    h.Tpos, mul_pos h.pos h.Tpos]

end Window
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
