module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.Poly
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Abstract local cost estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp

open Polynomial

variable {K : Type*} [Field K] {p q : K[X]} {d k l : ℕ} {x y : K}

/-- Bounds on normalized or unnormalized local logarithmic size. -/
structure Cost (K : Type*) [Field K] where
  w : ℝ
  w0 : 0 ≤ w
  allows : K → ℝ → Prop
  weaken {x a b} : allows x a → a ≤ b → allows x b
  zero {a} : allows 0 a
  neg {x a} : allows x a → allows (-x) a
  mul {x y a b} : allows x a → allows y b → allows (x*y) (a+b)
  add {x y a} : allows x a → allows y a → allows (x+y) (a+w)

namespace Cost

def Bound (v : Cost K) (p : K[X]) (a : ℝ) : Prop := ∀ n, v.allows (p.coeff n) a

variable {v : Cost K} {a b h : ℝ}

theorem sub (v : Cost K) (hx : v.allows x a) (hy : v.allows y a) : v.allows (x-y) (a+v.w) := by
  simpa [sub_eq_add_neg] using v.add hx (v.neg hy)

theorem Bound.mono (hp : v.Bound p a) (le : a ≤ b) : v.Bound p b :=
  fun n => v.weaken (hp n) le

theorem Bound.add (hp : v.Bound p a) (hq : v.Bound q a) : v.Bound (p+q) (a+v.w) := by
  intro n
  rw [coeff_add]
  exact v.add (hp n) (hq n)

theorem Bound.sub (hp : v.Bound p a) (hq : v.Bound q a) : v.Bound (p-q) (a+v.w) := by
  intro n
  rw [coeff_sub]
  exact v.sub (hp n) (hq n)

/-- Weighted translation estimate. -/
theorem translate (hx : v.allows x (-h)) (hs : Short p d)
    (hp : ∀ n, v.allows (p.coeff n) (a + n*h)) (n : ℕ) :
    v.allows ((taylor x p).coeff n) (a + n*h + d*v.w) := by
  induction d generalizing p a n with
  | zero =>
    rw [hs.eq_zero, map_zero, coeff_zero]
    exact v.zero
  | succ d ih =>
    have ih' (m) : v.allows ((taylor x p.divX).coeff m) (a+h + m*h + d*v.w) := by
      apply ih
      · exact short_iff.mpr fun r le => by rw [coeff_divX]; exact hs.coeff (Nat.succ_le_succ le)
      · intro r
        rw [coeff_divX]
        exact v.weaken (hp _) (by push_cast; linarith)
    rw [← X_mul_divX_add p, map_add, taylor_mul, taylor_X, taylor_C, add_mul, coeff_add,
      coeff_add, coeff_C_mul]
    push_cast
    rw [add_mul, one_mul, ← add_assoc]
    cases n with
    | zero =>
      rw [coeff_X_mul_zero, zero_add, coeff_C_zero]
      exact v.add (v.weaken (v.mul hx (ih' _)) (by linarith))
        (v.weaken (hp 0) (by linarith [mul_nonneg (Nat.cast_nonneg d) v.w0]))
    | succ n =>
      rw [coeff_C_succ, add_zero, coeff_X_mul]
      exact v.add (v.weaken (ih' _) (by push_cast; linarith))
        (v.weaken (v.mul hx (ih' _)) (by linarith))

theorem Bound.translate (hp : v.Bound p a) (hx : v.allows x b) (hb : 0 ≤ b) (hs : Short p d) :
    v.Bound (taylor x p) (a + d*(b+v.w)) := by
  intro n
  refine v.weaken (Cost.translate (a := a+d*b) (h := -b) (by rwa [neg_neg]) hs ?_ n)
    (by linarith [mul_nonneg (Nat.cast_nonneg n) hb])
  intro m
  rcases le_total d m with le|le
  · rw [hs.coeff le]; exact v.zero
  · exact v.weaken (hp _) (by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hb])

theorem Bound.save (hp : v.Bound p a) (hx : v.allows x b) (hb : 0 ≤ b)
    (hs : Short p d) (hv : Vanish y k p) (hy : v.allows (x-y) (-h)) (hh : 0 ≤ h)
    (n : ℕ) :
    v.allows ((taylor x p).coeff n) (a + d*(b+3*v.w) - (k-(n:ℝ))*h) := by
  have cy : v.allows y (b + v.w) := by
    simpa using v.sub hx (v.weaken hy (by linarith))
  have c := hp.translate cy (add_nonneg hb v.w0) hs
  rw [← sub_add_cancel x y, ← taylor_taylor]
  refine v.weaken (Cost.translate (a := a + d*(b+v.w+v.w) - k*h) hy (hs.tay y) ?_ n)
    (by linarith)
  intro m
  rcases lt_or_ge m k with lt|le
  · rw [vanish_iff.mp hv m lt]; exact v.zero
  · exact v.weaken (c _) (by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) hh])

end Cost

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp
