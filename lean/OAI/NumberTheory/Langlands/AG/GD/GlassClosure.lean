module

public import OAI.NumberTheory.Langlands.AG.GD.GlassAPI.Glass
import OAI.NumberTheory.Langlands.AG.GD.GlassProof
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure

/-! # Closure of GlassAPI -/

namespace OAI.NumberTheory.Langlands.AG.GD

public theorem glassAPI (k : Type) [Field k] [BranchGeometryAPI k] :
    GlassAPI k := by
  have := chartDim k
  have := ampleAPI
  exact glassAPI_core

end OAI.NumberTheory.Langlands.AG.GD
