module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.Tower
public import OAI.NumberTheory.Langlands.AG.FrRoot

import OAI.NumberTheory.Langlands.AG.ChowBuild.Ordinary
import OAI.NumberTheory.Langlands.AG.ChowBuild.TowerProof
import OAI.NumberTheory.Langlands.AG.AffineLimitClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.PushClosure

/-!
# Geometry packages
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k]

@[scoped instance 100]
theorem rootGeoAPI : RootGeoAPI k := by
  exact ChowBuild.rootGeoAPI k

@[scoped instance 100]
theorem gRootAPI : GRootAPI k := by
  exact rootAPI k

variable [ChowField k]

@[scoped instance 100]
theorem gFrAPI : GFrAPI k := by
  have := ChowField.prime (k := k)
  have := ChowField.perfect (k := k)
  exact G.frAPI k (ringChar k)

@[scoped instance 100]
theorem refinement : ChowBuild.Refinement k := by
  have := ChowBuild.ordinaryAPI k
  exact ChowBuild.RT.refinement

@[scoped instance 100]
theorem towerAPI : ChowBuild.TowerAPI k := by
  have := ChowBuild.ordinaryAPI k
  exact ChowBuild.towerAPI

end OAI.NumberTheory.Langlands.AG.Concrete
