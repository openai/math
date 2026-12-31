module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement.Stages
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Show
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhaseSchedule
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Setup


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ClockAgreement

open Analysis.AsymptoticField Cadence
open BufferedCylinder (Day Hall Signal)

variable [Scale] [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall]

section
open ReferenceMotion Material Ports
variable [Farm] [Plate]

/-- T1 reference (Plate). -/
class ThruAgreement : Prop where
  law : ∀ x ∈ yard 8,
    Agreement pairE.comparison 128 (ccurl Set.univ Plate.n x)
      (fun t => (Plate.play nodeN).F (t, x)) (fun t => (Plate.play shortE).F (t, x))

end

section
open MovingDomain Playbill WaveMatch
variable [Material.Farm] [ReferenceMotion.Plate] [LaunchLabels.Address]
variable [BufferedCylinder.Signal] [Repinning.Base] [Return.Baseline] [CoupledStages.StageGeometry]

/-- T1 ghost, also pointwise in the angle offsets. In particular we
can specialize at each label `x` to the offset reading a desired angle
(`ξ = θ - plan.theta x`). -/
class GhostAgreement : Prop where
  law {s} : Ghost CoupledStages.banner s → ∀ ξ, ∀ x ∈ house,
    Agreement pairP.comparison 128
      (spin (LayerMatching.potential CoupledStages.banner roundE s.c ξ) x)
      (fun t => MovingDomain.frame (s.y ξ nodeStar) (t, x))
      (fun t => MovingDomain.frame (s.y ξ shortP) (t, x))

end

section
open MovingDomain VorticityClearance Cleared WaveMatch
variable [Act] [Encore]
variable [Material.Farm] [LaunchLabels.Address] [Cleared]

/-- T2 cleared motion. -/
class ClearAgreement : Prop where
  law (σ) {x} : x ∈ front →
    Agreement pairK.comparison 128 (spin (launch σ) x)
      (fun t => MovingDomain.frame (Y σ nodeV) (t, x))
      (fun t => MovingDomain.frame (Y σ t2.m) (t, x))

end

end PressureFeedback.ClockAgreement

end

end OAI.MathematicalPhysics.NavierStokes
