module

public import OAI.NumberTheory.Langlands.AG.LineFacts
import OAI.NumberTheory.Langlands.AG.Lyn.LynFactsProof
import OAI.NumberTheory.Langlands.AG.Lyn.LynFibers
import OAI.NumberTheory.Langlands.AG.Grass.Closure

/-! # Closure of properties of the line -/

namespace OAI.NumberTheory.Langlands.AG

public theorem lynFacts : LynFacts := by
  have := AG.Grass.api
  exact {
    facts X := Lyn.factsAt _ (Lyn.proper X) (Lyn.smooth X)
    finite h := Lyn.finite_curve h (Lyn.proper _) (Lyn.fibers _) }

end OAI.NumberTheory.Langlands.AG
