module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lifts

/-! # Return obligations for a companion marking -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

variable [LMS.RevalueAPI.{0}] {A B : Base}

/-- A marking `a` on an auxiliary base returns to `b`
on the prescribed base. It is the *new* marking
that must be covered by incoming families. -/
def Returns (a : Marking A) (b : Marking B) : Prop :=
  ∃ (I : Type) (U : UFrame I) (r : Base.Relay U (fun _ => A) B),
    Subsingleton I ∧ Lifts r (fun _ => a) b

/-- A self-return covering a marking, now with a
non-principal filter for exhaustion of primes. -/
def Exhausts (b : Marking B) : Prop :=
  ∃ (U : UFrame ℕ) (r : Base.Home B U),
    U.f ≤ Filter.atTop ∧ Lifts r (fun _ => b) b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
