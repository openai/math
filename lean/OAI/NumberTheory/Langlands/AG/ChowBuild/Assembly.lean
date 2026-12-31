module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.AG.SpreadAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.PerfectAmpleAPI.PerfectDescent
public import OAI.NumberTheory.Langlands.AG.LengthPush
public import OAI.NumberTheory.Langlands.AG.GLocalization
public import OAI.NumberTheory.Langlands.AG.HigherAPI
public import OAI.NumberTheory.Langlands.AG.WK.Continuity
public import OAI.NumberTheory.Langlands.AG.CapBundle
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.ChowBuild.GCharge

import OAI.NumberTheory.Langlands.AG.Exact
import OAI.NumberTheory.Langlands.AG.PB.Upgrade
import OAI.NumberTheory.Langlands.AG.ProjB.CellTotal
import OAI.NumberTheory.Langlands.AG.Jouanolou
import OAI.NumberTheory.Langlands.AG.ChowBuild.Extras
import OAI.NumberTheory.Langlands.AG.ChowBuild.BMResult
import OAI.NumberTheory.Langlands.AG.ChowBuild.BivResult
import OAI.NumberTheory.Langlands.AG.ChowBuild.ChargeIso
import OAI.NumberTheory.Langlands.AG.ChowBuild.ChargeScaleProof
import OAI.NumberTheory.Langlands.AG.ChowBuild.Detection
import OAI.NumberTheory.Langlands.AG.ChowBuild.DualityProof
import OAI.NumberTheory.Langlands.AG.ChowBuild.Face
import OAI.NumberTheory.Langlands.AG.ChowBuild.Fiber
import OAI.NumberTheory.Langlands.AG.ChowBuild.Ordinary
import OAI.NumberTheory.Langlands.AG.ChowBuild.Pencil
import OAI.NumberTheory.Langlands.AG.ChowBuild.Positive
import OAI.NumberTheory.Langlands.AG.ChowBuild.RFlatCycles
import OAI.NumberTheory.Langlands.AG.ChowBuild.RFlatLaws
import OAI.NumberTheory.Langlands.AG.ChowBuild.Resolver
import OAI.NumberTheory.Langlands.AG.ChowBuild.RootInput
import OAI.NumberTheory.Langlands.AG.ChowBuild.ScaleResult
import OAI.NumberTheory.Langlands.AG.ChowBuild.SmoothModel
import OAI.NumberTheory.Langlands.AG.ChowBuild.TowerProof

import OAI.NumberTheory.Langlands.AG.AffineDescent

/-!
# Completion of Chow theory given external inputs
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


namespace ChowBuild

variable (k : Type) [Field k] [ChowField k]
  [AmpleAPI] [PerfectAmpleAPI] [Grass.API] [HigherAPI] [AffineSpreadLaw]
  [GLocalization k] [GLengthPushAPI k] [GPushAPI k]
  [WK.ContinuityAPI k]
  [CapAPI k] [CapResolveAPI k] [CapBundleAPI k] [CapProjectionAPI k]

local notation "p" => ringChar k

theorem assembly : Possible k := by
  have := PerfectRing.toPerfectField k p
  have := efface k
  have := ordinaryAPI k
  have := sober k
  have : LocalFr k := localFr
  have : FlatRoot k := flatRoot
  have : OpenQP k := openQP
  have := redAPI k
  have := rootGeoAPI k
  have := gBasic k
  have : Geometry k := geometry
  have : TowerAPI k := towerAPI
  have := resolverAPI k

  -- Homology
  obtain ⟨_,⟨_⟩⟩ := exists_bm k
  have : ChowTestAPI k := testAPI
  have := properPE k
  have := rootAPI k
  have := G.frAPI k p
  have : WindowAPI k := windowAPI
  have : GChargeScale k := gChargeScale

  -- Bivariant structure and ordinary operations
  obtain ⟨_,_,_⟩ := exists_biv k
  have : ChowPointAPI k := chowPoint
  have : QDuality k := qDuality
  have : OpDetectAPI k := detectAPI

  -- All-spaces charge
  obtain ⟨_,_,_⟩ := chargeResult (k := k)
  have : ChargeScale k := chargeScale
  have : ChargeRRAPI k := by
    constructor
    intro X Z _ _ i s hi e x z w hw
    have h : Holds i s := ⟨hi,e,hi.finiteMap.proper⟩
    rw [MatchCharge.charge_eq h, Op.eval,
      h.qCharge_act _ _ (t := s) (by ext; simp), WK.pull_id]
    apply congrArg
    apply h.bijective.injective
    rw [h.push_capDev,hw]

  -- Orientation and cycles
  obtain ⟨_,_,_⟩ := orients k
  have := flatAPI k
  have := qpFlatAPI k
  have := qpCycleAPI k
  have := flatCyclesAPI k
  have := grassChowAPI k
  have := ProjB.cellAPI
  have : TotalChowAPI k := ProjB.totalChowAPI

  -- Euler, Chern
  have : ProjLineAPI k := projLine
  have : KLeadAPI k := kLead p bal_unit
  have : EulerOnAPI k := eulerOnAPI
  have : LineCycleAPI k := lineCycleAPI
  have : CycleRelAPI k := cycleRelAPI
  have : PrePB k := prePB p (fun L => vb_const L) (fun L s => euler_norm L s)
    fun a b _ h => ProjB.smooth_totalMap a b h

  -- Higher rank
  obtain ⟨_,_,_,_⟩ := PB.upgrade k QP.jouanolou p

  exact ⟨{},show Full k from {
    rrPushAPI := rrPushAPI
    chargeIsoAPI := chargeIso
    rrFlatAPI := rrFlatAPI
    smoothModelAPI := smoothModelAPI
    affineEtaleAPI := affineEtaleAPI k
    lineCutAPI := lineCutAPI
    stampChargeAPI := stampChargeAPI
    wpFlatAPI := fun _ => wpFlatAPI k
  }⟩

end ChowBuild
end OAI.NumberTheory.Langlands.AG
