module
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
Attribute registration for PayGrade.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PayGrade

set_option autoImplicit false
public meta section

open Lean Meta

scoped syntax (name := fees_attr) &"fees" (ppSpace (prio <|> ident))? : attr
macro_rules (kind := fees_attr)
  | stx => pure (Attributes.withKey stx
      `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PayGrade.fees)

/-- Unfolding and rewrite rules for derivative orders with `paygrade`. -/
initialize feeRules : SimpExtension ← registerSimpAttr `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PayGrade.fees "Rewrite rules for paygrade"

scoped syntax (name := stripGrade_attr) &"stripGrade" (ppSpace (prio <|> ident))? : attr
macro_rules (kind := stripGrade_attr)
  | stx => pure (Attributes.withKey stx
      `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PayGrade.stripGrade)

initialize elimination : SimpExtension ←
  registerSimpAttr `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PayGrade.stripGrade "Reduce to natural arithmetic"

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PayGrade
