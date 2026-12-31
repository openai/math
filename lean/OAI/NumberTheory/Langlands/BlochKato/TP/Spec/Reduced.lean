module

public import Mathlib.Algebra.Ring.Basic

/-!
# A reducedness calculation
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

theorem reduced_cancel {X : Type} [CommRing X] (sq : ∀ x : X, x*x=0 → x=0)
    {n : ℕ} {x y : X} (h : x^n * y = 0) : x*y=0 := by
  induction n with
  | zero => rw [pow_zero, one_mul] at h; rw [h,mul_zero]
  | succ n ih =>
    cases n with
    | zero => rwa [pow_one] at h
    | succ n =>
      apply ih
      apply sq
      rw [mul_mul_mul_comm, ← pow_add,
        show n+1+(n+1) = n+(n+1+1) by omega,pow_add _ n,
        mul_assoc, ← mul_assoc (_ ^ (n+1+1)), h, zero_mul, mul_zero]

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
