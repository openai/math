module

public import OAI.NumberTheory.Langlands.AG.Dormant.EngineAPI.Engine
public import OAI.NumberTheory.Langlands.AG.BuildModel
import OAI.NumberTheory.Langlands.AG.Dormant.Mill.Result
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.AtlasClosure
import OAI.NumberTheory.Langlands.AG.Concrete.SleepClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ThinsClosure

/-! # Closure: Engine -/

public section
namespace OAI.NumberTheory.Langlands.AG.Concrete

@[scoped instance 100]
theorem engineAPI (k : Type) [Field k] [ChowField k] : Dormant.EngineAPI k := by
  have := chartedAPI k
  exact Dormant.Mill.engine k

end OAI.NumberTheory.Langlands.AG.Concrete
