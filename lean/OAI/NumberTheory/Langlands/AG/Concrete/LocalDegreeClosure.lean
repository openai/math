module

public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Mass.MassProof

/-!
# Local degree closure
-/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

open scoped ChowBuild

@[scoped instance 100]
theorem localDegreeAPI (k : Type) [Field k] [ChowField k] [IsAlgClosed k] [Good (Space.pt k)] :
    LocalDegreeAPI k := by
  exact Mass.localDegreeAPI (ringChar k)

end OAI.NumberTheory.Langlands.AG.Concrete
