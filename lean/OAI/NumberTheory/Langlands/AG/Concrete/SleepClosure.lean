module

public import OAI.NumberTheory.Langlands.AG.Dormant.CladAPI
public import OAI.NumberTheory.Langlands.AG.Dormant.Euler

import OAI.NumberTheory.Langlands.AG.Dormant.Sleep.Result
import OAI.NumberTheory.Langlands.AG.Concrete.AtlasClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Net.MeshClosure

/-!
# Dressing closure
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k]

@[scoped instance 100]
theorem dormantCladAPI : Dormant.CladAPI k := by
  exact Dormant.Sleep.cladAPI k

@[scoped instance 100]
theorem dormantDressAPI : Dormant.DressAPI k := by
  exact Dormant.Sleep.dressAPI k

@[scoped instance 100]
theorem dormantEulerAPI : Dormant.EulerAPI k := by
  exact Dormant.Sleep.eulerAPI k

@[scoped instance 100]
theorem dormantTriangleAPI : Dormant.TriangleAPI k := by
  exact Dormant.Sleep.triangleAPI k

end OAI.NumberTheory.Langlands.AG.Concrete
