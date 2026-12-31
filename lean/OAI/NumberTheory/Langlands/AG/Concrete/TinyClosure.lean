module

public import OAI.NumberTheory.Langlands.AG.TinyAPI

import OAI.NumberTheory.Langlands.AG.Tiny.Build
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.CartierProof

/-! # Tiny closure -/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k]

theorem hasTinyAPI : TinyAPI k := by
  have := chartedAPI k
  have := chartedExtra k
  have := cartierAPI
  exact Tiny.build k

attribute [scoped instance] hasTinyAPI

end OAI.NumberTheory.Langlands.AG.Concrete
