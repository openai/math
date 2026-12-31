module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Cost
import Mathlib.Tactic.Linarith

/-!
# Multiplication and division by powers of linear factors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open Polynomial

variable {K : Type*} [Field K] {p q : K[X]} {d k l : ℕ} {x y : K}

namespace Cost

variable {v : Cost K} {a b : ℝ}

theorem Bound.div_factor (hx : v.allows x b) (hb : 0 ≤ b)
    (hp : v.Bound p a) (hs : Short p d) (hs' : Short q d)
    (eq : p = q * (X - C x)^k) :
    v.Bound q (a+d*(2*b+2*v.w)) := by
  have u : v.Bound (taylor x q) (a+d*(b+v.w)) := by
    intro n
    have h := hp.translate hx hb hs (n+k)
    rwa [eq, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right,
      coeff_mul_X_pow] at h
  rw [← tay_cancel' x q]
  exact (u.translate (v.neg hx) hb (hs'.tay x)).mono (by linarith)

theorem Bound.mul_factor (hx : v.allows x b) (hb : 0 ≤ b)
    (hp : v.Bound p a) (k : ℕ) :
    v.Bound (p * (X - C x)^k) (a+k*(b+v.w)) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, mul_sub]
    refine Bound.mono (Bound.sub (a := a+k*(b+v.w)+b) ?_ ?_) (by push_cast; linarith)
    · rintro (_|n)
      · rw [coeff_mul_X_zero]; exact v.zero
      · rw [coeff_mul_X]; exact v.weaken (ih _) (le_add_of_nonneg_right hb)
    · intro n
      rw [coeff_mul_C]
      exact v.mul (ih _) hx

end Cost

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
