module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete

import OAI.NumberTheory.Langlands.AG.ChowBuild.Assembly
import OAI.NumberTheory.Langlands.AG.AffineLimitSpreadClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.PerfectDescentClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.HigherClosure
import OAI.NumberTheory.Langlands.AG.PushClosure
import OAI.NumberTheory.Langlands.AG.LocalizationClosure
import OAI.NumberTheory.Langlands.AG.Concrete.LengthPushClosure
import OAI.NumberTheory.Langlands.AG.EGroupClosure
import OAI.NumberTheory.Langlands.AG.Net.TowerClosure
import OAI.NumberTheory.Langlands.AG.ProjectionClosure

/-!
# Chow theory closure

Activates law instances for the concrete data. Closure imports only.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Concrete

variable (k : Type) [Field k] [ChowField k]

theorem full : ChowBuild.Full k := by
  have := ChowField.prime (k := k)
  have := ChowField.perfect (k := k)
  have : ChowBuild.CapProjectionAPI k :=
    ⟨fun hf hs ht hu h h' => WK.cap_push hf hs ht hu h' h⟩
  exact fullIf k (ChowBuild.assembly k)

@[scoped instance 100]
theorem cycleAPI : CycleAPI k :=
  (full k).cycleAPI

@[scoped instance 100]
theorem carrierAPI : CarrierAPI k :=
  (full k).carrierAPI

@[scoped instance 100]
theorem chowTestAPI : ChowTestAPI k :=
  (full k).chowTestAPI

@[scoped instance 100]
theorem qpPushAPI : QPPushAPI k :=
  (full k).qpPushAPI

@[scoped instance 100]
theorem gComparison : GComparison k :=
  (full k).gComparison

@[scoped instance 100]
theorem rrPushAPI : RRPushAPI k :=
  (full k).rrPushAPI

@[scoped instance 100]
theorem chowPointAPI : ChowPointAPI k :=
  (full k).chowPointAPI

@[scoped instance 100]
theorem homogeneousSeeds : HomogeneousSeeds (Space k) :=
  (full k).homogeneousSeeds

@[scoped instance 100]
theorem gradeLaw : GradeLaw (Space k) :=
  (full k).gradeLaw

@[scoped instance 100]
theorem chargeAPI : ChargeAPI k :=
  (full k).chargeAPI

@[scoped instance 100]
theorem chargeRRAPI : ChargeRRAPI k :=
  (full k).chargeRRAPI

@[scoped instance 100]
theorem chargeIsoAPI : ChargeIsoAPI k :=
  (full k).chargeIsoAPI

@[scoped instance 100]
theorem chargeScale : ChargeScale k :=
  (full k).chargeScale

@[scoped instance 100]
theorem opDetectAPI : OpDetectAPI k :=
  (full k).opDetectAPI

@[scoped instance 100]
theorem flatAPI : FlatAPI k :=
  (full k).flatAPI

@[scoped instance 100]
theorem qpFlatAPI : QPFlatAPI k :=
  (full k).qpFlatAPI

@[scoped instance 100]
theorem rrFlatAPI : RRFlatAPI k :=
  (full k).rrFlatAPI

@[scoped instance 100]
theorem qpCycleAPI : QPCycleAPI k :=
  (full k).qpCycleAPI

@[scoped instance 100]
theorem flatCyclesAPI : FlatCyclesAPI k :=
  (full k).flatCyclesAPI

@[scoped instance 100]
theorem smoothModelAPI : SmoothModelAPI k :=
  (full k).smoothModelAPI

@[scoped instance 100]
theorem affineEtaleAPI : AffineEtaleAPI k :=
  (full k).affineEtaleAPI

@[scoped instance 100]
theorem prePB : PrePB k :=
  (full k).prePB

@[scoped instance 100]
theorem eulerAPI : EulerAPI k :=
  (full k).eulerAPI

@[scoped instance 100]
theorem chernAPI : ChernAPI k :=
  (full k).chernAPI

@[scoped instance 100]
theorem projChowAPI : ProjChowAPI k :=
  (full k).projChowAPI

@[scoped instance 100]
theorem affineHomotopyAPI : AffineHomotopyAPI k :=
  (full k).affineHomotopyAPI

@[scoped instance 100]
theorem eulerOnAPI : EulerOnAPI k :=
  (full k).eulerOnAPI

@[scoped instance 100]
theorem projLineAPI : ProjLineAPI k :=
  (full k).projLineAPI

@[scoped instance 100]
theorem lineCutAPI : LineCutAPI k :=
  (full k).lineCutAPI

@[scoped instance 100]
theorem lineCycleAPI : LineCycleAPI k :=
  (full k).lineCycleAPI

@[scoped instance 100]
theorem cycleRelAPI : CycleRelAPI k :=
  (full k).cycleRelAPI

@[scoped instance 100]
theorem stampChargeAPI : StampChargeAPI k :=
  (full k).stampChargeAPI

@[scoped instance 100]
theorem wpFlatAPI [WP.API] : WP.WPFlatAPI k :=
  (full k).wpFlatAPI inferInstance

end Concrete
end OAI.NumberTheory.Langlands.AG
