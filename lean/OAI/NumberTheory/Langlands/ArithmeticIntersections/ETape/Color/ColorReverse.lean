module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Reverse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel

/-!
# Colors as primal labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

namespace ETape.Color

variable {R S : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
variable {F : GField} (c : t.Color F) (r : Arith.Reversal R S) (Q : PrimePlaces S)

/-- Label the reversed tape using annihilators of complementary cells. -/
def rev : (t.rev r Q).Label F.G where
  cell B w s := r.cut (c.cell B w sᶜ)

theorem rev_cell (B w s) : (c.rev r Q).cell B w s = r.cut (c.cell B w sᶜ) := rfl

end ETape.Color

end OAI.NumberTheory.Langlands.ArithmeticIntersections
