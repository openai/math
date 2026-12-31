module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Map
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel

/-!
# Transporting labels (data)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

variable {R S : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {G : Type}

/-- Transport labels by extension. -/
def map (l : t.Label G) (m : Arith.Map R S) (Q : PrimePlaces S) :
    (t.map m Q).Label G where
  cell B w s := m.g.sub (l.cell B w s)

/-- Amplify labels. -/
def amplify (l : t.Label G) (A : R.Bundle) : (t.amplify A).Label G where
  cell B w s := (tLeft A.gen).sub (l.cell B w s)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
