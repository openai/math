module

public import OAI.NumberTheory.Langlands.AG.Ideal
public import OAI.NumberTheory.Langlands.AG.HeightModel

import OAI.NumberTheory.Langlands.AG.TouchBuild
import OAI.NumberTheory.Langlands.AG.TransportBuild
import OAI.NumberTheory.Langlands.AG.RowsBuild
import OAI.NumberTheory.Langlands.AG.Concrete.ChartedClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure

/-! Closure of height rows, touches and transport. -/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k]

theorem hasTouchAPI : TouchAPI k := by
  exact touchAPI k

attribute [scoped instance] hasTouchAPI

theorem hasRowsAPI : RowsAPI k := by
  exact RowsBuild.rows k

attribute [scoped instance] hasRowsAPI

theorem hasRootSecAPI : RootSecAPI k := by
  exact RowsBuild.rootSec k

attribute [scoped instance] hasRootSecAPI

theorem hasHeightTransportAPI : HeightTransportAPI k := by
  exact heightTransportAPI k

attribute [scoped instance] hasHeightTransportAPI

end OAI.NumberTheory.Langlands.AG.Concrete
