module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Setup
public import OAI.NumberTheory.Langlands.LMS.ArithSetup.Degrees.ArithFlag
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Arithmetic cost to flag degree
Negative of augmented cost is a flag degree relative to the strong theory of arithmetic.
No scaling to total units.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open EN

variable {R : Arith} [HaveSun] [Full R] {V : Type} {p : V → R.Place} {A : Row R.B}

theorem setup_flag [LMS.JTheory.{0}] (h : (R.setup p).StrongTheory) (ha : A.bdl.Neutral)
    {s : RefSpec V} (hs : s.Valid (R.setup p).wt) (z : (R.setup p).Refs s A) :
    ∃ e : FlagDegree A.bdl.Cut, ∀ x, e (A.toScore x) = -(R.setup p).cost s z x := by
  apply (h.degrees ha).flag A.toScore (A.toScore_zero) Row.toScore_shift _ A.continuous_ofScore hs z
  intro x t
  exact (Row.toScore_dilate x t).trans (Score2.dilate_eq ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
