module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Complete
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.CutFam
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color

/-!
# Color on the spindle completion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

variable {R : Arith} (s : Spindle R) (P : PrimePlaces R) (r : ℝ) (F : GField)

/-- Field label on the completion. The prescription before transport uses just
the spindle slot cut, pulled back through evaluation; correct on strict-fit widths. -/
def color : (s.complete P r).Color F where
  cell B w Z := ETape.CutFam.transport (t := s.complete P r) (B := B)
    (fun v => ((s.complete P r).evG B v).pull (s.slot v F (B.bar Z.toFinite.measurableSet))) w

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
