module

public import OAI.NumberTheory.Langlands.AG.Projection
import OAI.NumberTheory.Langlands.AG.PushClosure
import OAI.NumberTheory.Langlands.AG.EGroupClosure

/-!
# Closure for the projection formula
-/

public section
namespace OAI.NumberTheory.Langlands.AG

theorem capProjAPI (k : Type) [Field k] : CapProjAPI k := by
  have : CapAPI k := CapAPI.holds k
  exact capProjRel k

namespace Concrete

attribute [scoped instance] capProjAPI

end Concrete

end OAI.NumberTheory.Langlands.AG
