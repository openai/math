module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.API
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Template
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Assemble

/-!
# The clock correction formula

Combine the algebraic construction of the correction template with its efficient realization.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- Existence of the correction formula (one job at the formal level). -/
public theorem formulaThm : FormulaThm :=
  Formula.of_template (@Window.hasTemplate)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
