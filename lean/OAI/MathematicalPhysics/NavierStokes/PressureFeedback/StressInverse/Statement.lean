module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget.World
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget.Sale
public import OAI.Analysis.AsymptoticField.MovingDomain.LinearizedEuler

/-!
# Main RI API

For prepared stations both the transaction laws and the right inversion.
No nonlinear hypotheses here; these statements feed the actuator and
solver arguments.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

section
variable [Scale] [Params]

/-- Pose by velocity only. -/
abbrev localPose (v : Vec) : Pose := (v, 0, 0, 0)

variable [HarmonicTransfer.Return.Baseline]

namespace ProbeBudget

/-- Transaction by an interior velocity, invisible to the ports.
This realizes the stress of the skew correction. -/
def SkewPose (d : ProbeBudget) : Prop :=
  ∀ {K : Stress} {A}, 0 ≤ A →
    MovingDomain.LineExtensionBound d.L K ((d.tier.speed / d.tier.resolution ^ 2) * A) →
    d.Starry K →
    MovingDomain.Inside d.D d.K K →
    (∀ p ∈ d.D, (K p)ᵀ = -K p) →
    EqOn (MovingDomain.freeze K d.launch) 0 d.era →
    d.Money (localPose (MovingDomain.sdivY d.Y K)) A ∧
      RegularOn (MovingDomain.recoilStress d.Y K) d.D ∧
    d.ρ (localPose (MovingDomain.sdivY d.Y K)) = -d.stress (MovingDomain.recoilStress d.Y K)

/-- Skew transactions: basic and localized to the active suffix. -/
structure Bonus (d : ProbeBudget) : Prop where
  skew_pose : d.SkewPose
  kickback {K : Stress}
      (hp : MovingDomain.LineExtensionBound d.L ((d.days ×ˢ d.omega).indicator K)
        (d.tier.speed / d.tier.resolution ^ 2))
      (hi : MovingDomain.Inside d.D d.roof ((d.days ×ˢ d.omega).indicator K))
      (hs : ∀ p ∈ d.days ×ˢ d.omega, (K p)ᵀ = -K p) :
    ∃ y R, d.Money y 1 ∧ RegularOn R d.D ∧ d.ρ y = -d.stress R ∧ MovingDomain.Inside d.D d.roof R ∧
      EqOn R (MovingDomain.recoilStress d.Y K) (d.days ×ˢ d.omega)

end ProbeBudget

end

/-- Transaction laws for a calibrated world; sale asks also for masks. -/
class Law [Scale] [Params] [HarmonicTransfer.Return.Baseline] : Prop where
  office {d : ProbeBudget} : d.World → d.Office
  sale {d : ProbeBudget} : d.World → d.Sale
  bonus {d : ProbeBudget} : d.World → d.Bonus

namespace ProbeBudget.World
export Law (office sale bonus)
end ProbeBudget.World

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
