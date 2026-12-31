module

public import OAI.NumberTheory.Langlands.AG.ChowRat.ChowVouch
public import OAI.NumberTheory.Langlands.AG.Concrete.Closure
public import OAI.NumberTheory.Langlands.AG.HigherAPI

public import OAI.NumberTheory.Langlands.AG.ChowRat.Cross
public import OAI.NumberTheory.Langlands.AG.Exp
public import OAI.NumberTheory.Langlands.AG.ChowBuild.Tower
public import OAI.NumberTheory.Langlands.AG.WK.Continuity
public import OAI.NumberTheory.Langlands.AG.Stack

public import OAI.NumberTheory.Langlands.AG.FrRoot

import OAI.NumberTheory.Langlands.AG.Concrete.GeoClosure
import OAI.NumberTheory.Langlands.AG.ChowBuild.Exp
import OAI.NumberTheory.Langlands.AG.ChowRat.BuildVouch
import OAI.NumberTheory.Langlands.AG.ChowRat.CrossProof.Cross
import OAI.NumberTheory.Langlands.AG.Concrete.ExactClosure
import OAI.NumberTheory.Langlands.AG.LengthClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.HigherClosure
import OAI.NumberTheory.Langlands.AG.PushClosure
import OAI.NumberTheory.Langlands.AG.EGroupClosure
import OAI.NumberTheory.Langlands.AG.Net.StackClosure
import OAI.NumberTheory.Langlands.AG.Net.TowerClosure

/-!
# Calibration closure target
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


namespace Concrete

open ChowRat

theorem anchorVouched (k : Type) [Field k] [ChowField k] :
    Anchor k ∧ AnchorRR k ∧ HigherAPI ∧ GBasic k ∧ GPushAPI k ∧ CapAPI k ∧ CapResolveAPI k ∧
    ChowBuild.Refinement k := by
  exact ⟨anchor, anchorRR, higher, gBasic k, gPushAPI k,
    CapAPI.holds k, CapResolveAPI.holds k, refinement k⟩

theorem anchorReads (k : Type) [Field k] [ChowField k] :
    Cross k ∧ ChowBuild.TowerAPI k ∧ WK.ContinuityAPI k ∧ WK.StackAPI k ∧
      RootGeoAPI k ∧ GRootAPI k := by
  have : CrossProof.Gear k := { RR := (anchorVouched k).2.1 }
  exact ⟨CrossProof.cross,towerAPI k,Net.continuityAPI k,
    Net.stackClosure k,rootGeoAPI k,gRootAPI k⟩

@[scoped instance 100]
theorem lineChargeAPI (k : Type) [Field k] [ChowField k] : LineChargeAPI k := by
  have := ChowField.prime (k := k)
  have := ChowField.perfect (k := k)
  exact ChowBuild.lineChargeAPI (ringChar k)

end Concrete
end OAI.NumberTheory.Langlands.AG
