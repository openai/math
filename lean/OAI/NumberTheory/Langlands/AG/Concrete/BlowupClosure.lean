module

public import OAI.NumberTheory.Langlands.AG.BlowupAPI

import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.CartierProof
import OAI.NumberTheory.Langlands.AG.BlowupProof

/-! Closure of the perfect blowup API. -/

namespace OAI.NumberTheory.Langlands.AG.Concrete

attribute [local instance]
  ampleAPI ampleDescent Grass.api chartedAPI cartierAPI

public theorem hasBlowupAPI : BlowupAPI := by
  have := stampAPI
  exact blowupAPI

attribute [scoped instance] hasBlowupAPI

end OAI.NumberTheory.Langlands.AG.Concrete
