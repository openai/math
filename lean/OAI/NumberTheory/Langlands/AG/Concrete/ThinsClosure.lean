module

public import OAI.NumberTheory.Langlands.AG.GD.ThinsAPI
public import OAI.NumberTheory.Langlands.AG.BuildModel
import OAI.NumberTheory.Langlands.AG.GD.ProveThins
import OAI.NumberTheory.Langlands.AG.Concrete.FloorClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AffineLimitClosure

/-! # Closure: equivariant lift -/

public section
namespace OAI.NumberTheory.Langlands.AG.Concrete

open scoped ChowBuild

@[scoped instance 100]
theorem thinsAPI (k : Type) [Field k] [ChowField k] : GD.ThinsAPI k := by
  have := chartedAPI k
  exact GD.provedThinsAPI (ringChar k)

end OAI.NumberTheory.Langlands.AG.Concrete
