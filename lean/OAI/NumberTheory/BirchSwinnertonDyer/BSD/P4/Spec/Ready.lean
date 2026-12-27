module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Jumps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.OpenPortAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Certificate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Accessor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Fleet.Licence

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open _root_.CategoryTheory CategoryTheory Common OpenPort Relative JumpBridge
open scoped TensorProduct

variable (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S)

public theorem analyticReadyPair (X : Entries S) :
    ReadyPair B.toContext ((analytic B S hs).obj X) := by
  unfold analytic; rw [analyticAdd_eq]; exact beaconPair (shortFleet B S hs).beacon X

public theorem analyticActTicking (X Y : Entries S) (f : ℂ ⊗[ℤ] (X.obj.obj ⟶ Y.obj.obj)) :
    Ticking B.toContext 0 0 (act (analytic B S hs) X Y f).f := by
    apply Certificate.ticking_act
    unfold analytic
    rw [analyticAdd_eq]
    intro _ _ g
    exact ((shortFleet B S hs).beacon.ticks_map g).beam

public theorem analyticMaskReadyPair (X : Entries S)
    {b : ℂ ⊗[ℤ] (X.obj.obj ⟶ X.obj.obj)} (hb : tcomp b b = b) :
    ReadyPair B.toContext (((analytic B S hs).obj X).mask _ (act_sq _ X hb)) := by
    exact Certificate.ready_mask (analyticReadyPair B S hs X)
      (analyticActTicking B S hs X X b) (act_sq _ X hb)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
