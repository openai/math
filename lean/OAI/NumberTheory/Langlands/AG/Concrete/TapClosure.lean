module

public import OAI.NumberTheory.Langlands.AG.Taps
public import OAI.NumberTheory.Langlands.AG.TapLiftAPI

import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.TapBuild

/-! Tap proofs closed. -/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k]

theorem hasTapLiftAPI : TapLiftAPI k := by
  exact tapLiftAPI

attribute [scoped instance] hasTapLiftAPI

theorem hasTapAPI : TapAPI k := by
  exact tapAPI

attribute [scoped instance] hasTapAPI

end OAI.NumberTheory.Langlands.AG.Concrete
