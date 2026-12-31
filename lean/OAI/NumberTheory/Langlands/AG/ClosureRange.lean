module

public import OAI.NumberTheory.Langlands.AG.RangeAPI
import OAI.NumberTheory.Langlands.AG.ClosureAPI
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.MiniSprout
import OAI.NumberTheory.Langlands.AG.EtaleSource
import OAI.NumberTheory.Langlands.AG.RangeProof

/-! # Charted palette closure -/

namespace OAI.NumberTheory.Langlands.AG

public theorem rangeAPI (k : Type) [Field k] : RangeAPI k := by
  have := chartedAPI k
  have := chartedExtra k
  have := branchAPI k
  have := etaleSourceAPI (k := k)
  exact rangeProof mini_sprout

end OAI.NumberTheory.Langlands.AG
