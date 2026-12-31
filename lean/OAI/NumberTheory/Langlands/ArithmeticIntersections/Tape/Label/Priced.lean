module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Quote

/-!
# Primal pricing for field labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}

/-- Rational cells and degree bound on quotients by complementary cells.
See `toric:fieldcost`. -/
structure Tape.Label.Priced (F : GField) (l : t.Label F.G) : Prop where
  rational (B w s) : (t.S B w).Rational (l.cell B w s)
  price (B w s) :
    (t.S B w).deg - ((t.S B w).d (l.cell B w sᶜ)).toReal ≤
      B.quote F s t.mult w

end OAI.NumberTheory.Langlands.ArithmeticIntersections
