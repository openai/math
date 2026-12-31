module

public import OAI.NumberTheory.Langlands.AG.GrassExpansion
public import OAI.NumberTheory.Langlands.AG.ChowConcrete
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.GrassProof

/-!
# Closure: grass expansion
-/

public section
namespace OAI.NumberTheory.Langlands.AG
namespace Concrete

@[scoped instance 100]
theorem grassExpansionAPI (k : Type) [Field k] [ChowField k] :
    GrassExpansionAPI k := by
  exact GrassExpansion.api k

end Concrete

end OAI.NumberTheory.Langlands.AG
