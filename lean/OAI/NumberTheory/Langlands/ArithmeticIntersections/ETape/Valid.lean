module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid

/-!
# Validity of emitter tapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

/-- See `ETape.Laws`. -/
structure ETape.Valid (t : ETape P L) : Prop extends t.Laws where
  places : P.Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections
