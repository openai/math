module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid

/-! Tape validity. See `Laws` file. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

structure Valid (t : Tape P L) : Prop extends t.Laws where
  places : P.ValidOn t.uses

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape
