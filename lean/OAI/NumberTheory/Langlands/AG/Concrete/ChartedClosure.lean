module

public import OAI.NumberTheory.Langlands.AG.NormalChartedAPI

import OAI.NumberTheory.Langlands.AG.ChartNorm.ChartedBuild
import OAI.NumberTheory.Langlands.AG.BasicClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure

/-! Closure of charted normalization. -/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k]

theorem hasChartedNormalizationAPI : ChartedNormalizationAPI k := by
  exact ChartNorm.charted k

attribute [scoped instance] hasChartedNormalizationAPI

end OAI.NumberTheory.Langlands.AG.Concrete
