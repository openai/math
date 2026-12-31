module

public import OAI.NumberTheory.Langlands.AG.Excision
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ClosureAPI
import OAI.NumberTheory.Langlands.AG.PickGlue.ProveExcision

/-!
# Excision closure
-/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

open scoped ChowBuild

@[scoped instance 100]
theorem branchExcisionAPI (k : Type) [Field k] [ChowField k] [IsAlgClosed k] :
    BranchExcisionAPI k := by
  have := chartedAPI k
  exact PickGlue.branchExcisionAPI (ringChar k)

end OAI.NumberTheory.Langlands.AG.Concrete
