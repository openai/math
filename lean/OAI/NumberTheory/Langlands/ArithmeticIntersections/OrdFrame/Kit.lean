module

public import OAI.NumberTheory.Langlands.LabelScale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

/-!
# Ordinary labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

abbrev labScale (o : OrdFrame) : LabScale ℕ :=
  ⟨o.U, o.R, o.R_pos⟩

/-- All labels of finite rate, as in `realization:ordinary`. -/
abbrev kit (o : OrdFrame) : LabelKit := o.labScale.kit

end OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame
