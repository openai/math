module

public import OAI.NumberTheory.Langlands.AG.EOShell
public import OAI.NumberTheory.Langlands.AG.ChowConcrete

import OAI.NumberTheory.Langlands.AG.Pearl.API
import OAI.NumberTheory.Langlands.AG.Pearl.MixedProof
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.RegClosure
import OAI.NumberTheory.Langlands.AG.ChowBuild.Ordinary
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.AffineLimitClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Net.StackClosure
import OAI.NumberTheory.Langlands.AG.WK.EGAPI.ClosureEG
import OAI.NumberTheory.Langlands.AG.ClosureAPI
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureGeometry
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureExcision
import OAI.NumberTheory.Langlands.AG.ClosureWrap
import OAI.NumberTheory.Langlands.AG.AffineDescent

/-!
# Shell calibration closure
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k] [ChowField k] [IsAlgClosed k]

@[scoped instance 100]
theorem eoShellAPI : EOShellAPI k := by
  have := classifierExists k
  have := ChowBuild.ordinaryAPI k
  have := ChowBuild.rootGeoAPI k
  have := Pearl.mixedAPI k
  exact Pearl.eoShellAPI k

end OAI.NumberTheory.Langlands.AG.Concrete
