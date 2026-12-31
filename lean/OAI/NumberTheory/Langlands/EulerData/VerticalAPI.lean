module

public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import OAI.NumberTheory.Langlands.MerVertical
public import OAI.NumberTheory.Langlands.MerUnits.Order

/-!
# Vertical growth theorem (API)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EulerData

/-- Polynomial growth of a finite L-function on vertical strips. -/
def VerticalTheorem : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {D : EulerData K} {ε : ℂˣ},
    D.HasContinuation → D.HasFE ε →
    D.completed.QuotOrderOne → {s | D.completed.ord s < 0}.Finite →
    Mer.IsVerticalPoly D.L

end OAI.NumberTheory.Langlands.EulerData
