module

public import OAI.NumberTheory.Langlands.AG.FiniteRoot
import OAI.NumberTheory.Langlands.AG.ChartBuild.Retraction
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.AffineLimitSpreadClosure

/-!
# Closure for finite generation by roots
-/

namespace OAI.NumberTheory.Langlands.AG

public theorem finiteRoot (k : Type) [Field k] : FiniteRoot k := by
  have := chartBasics k
  have := chartCovers k
  have := ampleAPI
  have := affineSpreadLaw
  exact ⟨fun p _ _ _ B h => ChartBuild.pfg B p h⟩

end OAI.NumberTheory.Langlands.AG
