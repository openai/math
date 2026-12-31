module

public import OAI.NumberTheory.Langlands.AG.Dormant.Hearth
public import OAI.NumberTheory.Langlands.AG.BuildModel
import OAI.NumberTheory.Langlands.AG.Dormant.Mill.Result
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ThinsClosure
import OAI.NumberTheory.Langlands.AG.Concrete.AtlasClosure
import OAI.NumberTheory.Langlands.AG.Concrete.SleepClosure

/-! # Closure: Hearth -/

public section
namespace OAI.NumberTheory.Langlands.AG.Concrete

@[scoped instance 100]
theorem hearthAPI (k : Type) [Field k] [ChowField k] : Dormant.HearthAPI k := by
  have := chartedAPI k
  exact Dormant.Mill.hearth k

end OAI.NumberTheory.Langlands.AG.Concrete
