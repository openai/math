module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

/-!
# Uniqueness of specialization on visible cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace Specialization.Good

variable {R : Arith} {v : R.Place} {s t : Specialization v}

theorem agree (hs : s.Good) (ht : t.Good) (a b) {A : R.Bundle} {X : A.Cut}
    (hx : A.Visible X) :
    s.sp a b A X = t.sp a b A X := by
  refine closure_minimal ?_ (isClosed_eq (s.continuous_sp a b A) (t.continuous_sp a b A)) hx
  intro Y hY
  exact (s.sp_eq_spRat a b hY).trans (t.sp_eq_spRat a b hY).symm

theorem unique [IsDense R] (hs : s.Good) (ht : t.Good) : s = t := by
  have h : s.sp = t.sp := by
    funext a b A X
    exact hs.agree ht a b (A.visible_of_dense X)
  cases s; cases t
  exact congrArg Specialization.mk h

end Specialization.Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
