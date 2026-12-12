module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations

/-!
# A tensor expression applied to a panel

Uses the OAI.NumberTheory.Transcendence project's definitions. See credits as there.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

/-- Evaluate an expression using `PanelOps`. -/
def pan (X : Panel p H n) (e : TensorExpr) : Panel p H (e.idx n) :=
  TensorExpr.rec (motive := fun f => Panel p H (f.idx n))
    X (.powers _ _ _ 0)
    (fun _ _ Y Z => Y.sum Z)
    (fun _ _ Y Z => Y.tensor Z)
    (fun _ Y => Y.dual) e

end OAI.AlgebraicGeometry.ZilberPink.Period
