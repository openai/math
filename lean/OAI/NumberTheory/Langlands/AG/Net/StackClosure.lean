module

public import OAI.NumberTheory.Langlands.AG.Stack
import OAI.NumberTheory.Langlands.AG.Net.Stack

/-!
# Closure for StackAPI
-/

public section
namespace OAI.NumberTheory.Langlands.AG

theorem Net.stackClosure (k : Type) [CommRing k] : WK.StackAPI k := by
  exact Net.stackAPI k

namespace Concrete

attribute [scoped instance] Net.stackClosure

end Concrete

end OAI.NumberTheory.Langlands.AG
