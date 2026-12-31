module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete

import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.WP.Closure
import OAI.NumberTheory.Langlands.AG.WP.ChowProof

/-! # WP Chow closure -/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

open scoped ChowBuild

@[scoped instance 100]
theorem wpChowAPI (k : Type) [Field k] [ChowField k] : WP.WPChowAPI k := by
  exact WP.chowProof (ringChar k)

end OAI.NumberTheory.Langlands.AG.Concrete
