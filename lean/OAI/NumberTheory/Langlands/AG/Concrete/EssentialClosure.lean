module

public import OAI.NumberTheory.Langlands.AG.EssentialAPI.Essential
public import OAI.NumberTheory.Langlands.AG.ChowConcrete

import OAI.NumberTheory.Langlands.AG.Relic
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.RegClosure
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.Net.StackClosure
import OAI.NumberTheory.Langlands.AG.AffineLimitSpreadClosure
import OAI.NumberTheory.Langlands.AG.LengthClosure
import OAI.NumberTheory.Langlands.AG.Net.MeshClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure

/-! # Essential closure -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k] [ChowField k]

@[scoped instance 100]
theorem essentialAPI : EssentialAPI k := by
  exact Relic.api

end OAI.NumberTheory.Langlands.AG.Concrete
