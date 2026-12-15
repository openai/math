module

public import OAI.NumberTheory.Beal.Mordell.Equations
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Archimedean certificate tests

Again `t` solves `F(t) = T`. To use the determinant lower bound we need
archimedean control. We have an upper bound on `H(t)`, so often it's enough
to use the simple radial idea:

* `radial`: given a witness vector `p` short relative to the lower bound on
  `|det(p,t)|`, we improve a *lower* bound for `H(t)`. A convenient proxy for
  length is `score`, homogeneous of degree six.

To go higher when that fails:

* `angular`: given one or three witnesses `p` with `F(p)` small, we exclude a
  positive interval for `H(t)`. Indeed the cubic values being too small forces
  `(3 H(p) H(t) + 4 z det(p,t)²)² < (H(p) H(t))²` by the bracket identity, where `z`
  is the (normalized) discriminant. This contradicts `z ≥ 0`. For `z < 0`,
  this amounts to `p` forming an angle over 45° with `t`, unoriented in the
  Hessian metric. We use three witnesses well spread out so that doesn't work.
-/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.Beal.Mordell.Cubic

def score (f : Cubic ℤ) (p : ℤ × ℤ) :=
  f.H p ^ 3 + (f.disc + |f.disc|) * f.F p ^ 2

def Far (f : Cubic ℤ) (t p : ℤ × ℤ) : Prop :=
  f.h p t ^ 2 < -f.disc * det p t ^ 2

namespace Valid

variable {f : Cubic ℤ} (hf : f.Valid) {p t : ℤ × ℤ}
include hf

theorem score_eq :
    f.score p = f.G p ^ 2 + |f.disc| * f.F p ^ 2 := by
  rw [score, hf.syzygy]
  grobner

theorem score_nonneg : 0 ≤ f.score p := by
  rw [hf.score_eq]
  positivity

theorem score_bound :
    (|f.disc| * det p t ^ 2) ^ 3 ≤ f.score p * f.score t := by
  rcases le_total f.disc 0 with hz|hz
  · rw [score, score, abs_of_nonpos hz, add_neg_cancel, zero_mul, add_zero, zero_mul,
      add_zero, ← mul_pow]
    exact (show Odd 3 by decide).pow_le_pow.mpr
      (by linarith only [f.dot_sq p t, sq_nonneg (f.h p t)])
  · rw [hf.score_eq, hf.score_eq, abs_of_nonneg hz]
    calc
      _ = (f.disc * det p t ^ 2) * (f.disc * det p t ^ 2) ^ 2 := by grobner
      _ ≤ (f.disc * det p t ^ 2) * (3 * f.H p * f.H t + 4 * f.disc * det p t ^ 2) ^ 2 := by
        gcongr
        linarith only [f.dot_sq p t, sq_nonneg (f.h p t)]
      _ = f.disc * (f.F t * f.G p - f.F p * f.G t) ^ 2 := by rw [hf.bracket]; grobner
      _ ≤ _ := by
        linarith only [sq_nonneg (f.G p * f.G t + f.disc * f.F p * f.F t)]

omit hf in
private theorem det_bound {M : ℕ} (hd : M ≤ (det p t).natAbs) :
    (M : ℤ) ^ 2 ≤ det p t ^ 2 := by
  have hx : (M : ℤ) ≤ |det p t| := Int.ofNat_le.mpr hd |>.trans (by simp)
  simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hx 2

theorem radial {B : ℤ} {M : ℕ} (hd : M ≤ (det p t).natAbs)
    (h : f.score p * (B ^ 3 + (f.disc + |f.disc|) * f.F t ^ 2) <
      (|f.disc| * (M : ℤ) ^ 2) ^ 3) :
    B < f.H t := by
  by_contra! hx
  apply h.not_ge
  calc
    _ ≤ (|f.disc| * det p t ^ 2) ^ 3 := by
      gcongr ?_ ^ _
      exact mul_le_mul_of_nonneg_left (det_bound hd) (abs_nonneg _)
    _ ≤ _ := hf.score_bound
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_left ((show Odd 3 by decide).pow_le_pow.mpr hx) _) hf.score_nonneg

private theorem angular_lower (hc : ¬f.Far t p) {M : ℕ} (hd : M ≤ (det p t).natAbs) :
    (M:ℤ) ^ 2 * (f.H p * f.H t) ^ 2 ≤
      2 * (f.H t ^ 3 * f.F p ^ 2 + f.F t ^ 2 * f.score p) := by
  unfold Far at hc
  calc
    _ ≤ det p t ^ 2 * (3 * f.H p * f.H t + 4 * f.disc * det p t ^ 2) ^ 2 := by
      apply mul_le_mul (det_bound hd) _ (sq_nonneg _) (sq_nonneg _)
      rw [mul_assoc, ← sub_eq_iff_eq_add.mpr (f.dot_sq p t)]
      linarith only [mul_le_mul_of_nonneg_left (not_lt.mp hc) (sq_nonneg (f.h p t))]
    _ ≤ 2 * (f.F t ^ 2 * f.G p ^ 2 + f.F p ^ 2 * f.G t ^ 2) := by
      rw [← mul_pow, ← hf.bracket]
      linarith only [sq_nonneg (f.F t * f.G p + f.F p * f.G t)]
    _ ≤ _ := by
      rw [hf.score_eq, hf.syzygy t]
      linarith only [mul_le_mul_of_nonneg_right (le_abs_self f.disc)
        (sq_nonneg (f.F p * f.F t))]

theorem angular {L U : ℤ} (hL : 0 ≤ L) (lo : L < f.H t) (hi : f.H t ≤ U)
    {M : ℕ} (hd : M ≤ (det p t).natAbs)
    (h : 2 * (L ^ 2 * U * f.F p ^ 2 + f.F t ^ 2 * f.score p) < ((M : ℤ) * L * f.H p) ^ 2) :
    f.Far t p := by
  by_contra hc
  have ht := sq_pos_of_pos (hL.trans_lt lo)
  linarith only [
    mul_lt_mul_of_pos_left h ht,
    mul_le_mul_of_nonneg_left (hf.angular_lower hc hd) (sq_nonneg L),
    mul_le_mul_of_nonneg_left hi (sq_nonneg (f.H t * L * f.F p)),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL lo.le 2)
      (mul_nonneg (sq_nonneg (f.F t)) (hf.score_nonneg (p := p)))]
end Valid

namespace Far

variable {f : Cubic ℤ} {p q r t : ℤ × ℤ}

theorem neg (hp : f.Far t p) : f.disc < 0 := by
  by_contra! h
  exact (not_lt_of_ge (le_trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (sq_nonneg _)) (sq_nonneg _))) hp

private theorem pair (hp : f.Far t p) (hq : f.Far t q) :
    0 < (f.H t * f.h p q) * (-f.disc * det p t * det q t) := by
  rw [f.polar]
  unfold Far at hp hq
  have h := mul_lt_mul_of_nonneg hp hq (sq_nonneg _) (sq_nonneg _)
  linarith only [h,
    sq_nonneg (f.h p t * f.h q t - f.disc * det p t * det q t)]

theorem triple (hp : f.Far t p) (hq : f.Far t q) (hr : f.Far t r) (ht : 0 ≤ f.H t) :
    0 < f.h p q * f.h q r * f.h r p := by
  by_contra! h
  linarith only [
    mul_pos (mul_pos (hp.pair hq) (hq.pair hr)) (hr.pair hp),
    mul_nonpos_of_nonpos_of_nonneg h
      (mul_nonneg (pow_nonneg (mul_nonneg ht (neg_nonneg.mpr hp.neg.le)) 3)
        (sq_nonneg (det p t * det q t * det r t)))]

end Far
end OAI.NumberTheory.Beal.Mordell.Cubic
