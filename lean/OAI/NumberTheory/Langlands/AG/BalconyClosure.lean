module

public import OAI.NumberTheory.Langlands.AG.BalconyAPI.Balcony
import OAI.NumberTheory.Langlands.AG.Balcony.BalconyProof
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.MiniEtaleClosure

/-! Closure: `balconyAPI`. -/

namespace OAI.NumberTheory.Langlands.AG

public theorem balconyAPI (k : Type) [Field k] : BalconyAPI k := by
  have := chartDim k
  have := ampleAPI
  have := Concrete.miniEtaleAPI k
  exact Balcony.api

end OAI.NumberTheory.Langlands.AG
