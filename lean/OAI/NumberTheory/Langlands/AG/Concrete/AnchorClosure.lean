module

public import OAI.NumberTheory.Langlands.AG.Anchor

import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.TapClosure
import OAI.NumberTheory.Langlands.AG.AnchorBuild

/-! Anchor proof closed. -/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k]

theorem hasAnchorAPI : AnchorAPI k := by
  exact anchorAPI

attribute [scoped instance] hasAnchorAPI

end OAI.NumberTheory.Langlands.AG.Concrete
