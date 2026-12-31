module

public import OAI.NumberTheory.Langlands.AG.ChowDescent
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Descent.QuiltPair

/-!
# Kimura descent closure
-/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

open scoped ChowBuild

@[scoped instance 100]
theorem descentAPI (k : Type) [Field k] [ChowField k] [IsAlgClosed k] :
    DescentAPI k := by
  have : Descent.DimLift k := Descent.dimLift (ringChar k)
  exact Descent.descentAPI

end OAI.NumberTheory.Langlands.AG.Concrete
