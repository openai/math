module

public import OAI.NumberTheory.Langlands.AG.HigherAPI
import OAI.NumberTheory.Langlands.AG.Higher

/-!
# Closure for higher direct images
-/

public section
namespace OAI.NumberTheory.Langlands.AG

theorem higher : HigherAPI := by
  exact Higher.api

namespace Concrete

attribute [scoped instance] higher

end Concrete

end OAI.NumberTheory.Langlands.AG
