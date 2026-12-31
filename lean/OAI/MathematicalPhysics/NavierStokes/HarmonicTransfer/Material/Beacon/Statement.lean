module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Story
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Hours


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Material.Beacon

open Set Analysis.AsymptoticField
open scoped Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params] [Farm]

/-- Position measured in terminal lengths. Time in slot units. -/
def lab (s : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  Slot.rStar⁻¹ • Farm.Y (s, x)

/-- Slot deformation. -/
def frame (s : 𝓡) (x : AsymptoticVector3) :=
  jacobianWithin univ (fun y => Farm.Y (s, y)) x

/-- Sharp-norm precision for all the smallness criteria. -/
abbrev precision := Real.exp (-0.005)
abbrev patchCost := Real.exp (p.B 290)

/-- Label `x` barely moves through late times; stays near cylinder; deformation sticks;
azimuthal vector nearly transported. -/
structure Quiet (x : AsymptoticVector3) : Prop where
  travel : ∀ s ∈ ChamberSolution.second, ∀ t ∈ ChamberSolution.second,
    ‖lab s x - lab t x‖ ≤ precision
  rigid : ∀ s ∈ ChamberSolution.second, ∀ t ∈ ChamberSolution.second,
    ‖frame s x * (frame t x)⁻¹ - 1‖ ≤ precision
  radius : ∀ s ∈ ChamberSolution.second,
    ‖(lab s x 0) ^ 2 + (lab s x 1) ^ 2 - 1‖ ≤ precision
  direction : ∀ s ∈ ChamberSolution.second,
    ‖Slot.rStar⁻¹ • (frame s x *ᵥ O2.spin x) - O2.spin (lab s x)‖ ≤ precision

/-- One material cutoff χ tuned to band marker `r`, good for sampling all along
the target cylinder. -/
structure Station (r : 𝓡) (χ : AsymptoticVector3 → 𝓡) : Prop where
  range (x) : χ x ∈ Icc 0 1
  reg : Regular χ
  jets (x) : JetBound (Metric.closedBall 0 patchCost⁻¹) χ x patchCost
  collar {x} : χ x ≠ 0 → x ∈ Farm.garden.band 9 ∧
    ‖Farm.garden.mark x - r‖ ≤ precision
  quiet {x} : χ x ≠ 0 → Quiet x
  sample (θ : 𝓡) {h : 𝓡} : ‖h‖ ≤ scalePowerNorm 0.1 → ∃ x, χ x = 1 ∧
    ∀ s ∈ ChamberSolution.second, ‖lab s x - ![ccos θ, csin θ, h]‖ ≤ precision

/-- Request any such marker in [1,8]. -/
class API : Prop where
  reserve : ∀ r ∈ Icc (1 : 𝓡) 8, ∃ χ, Station r χ

end HarmonicTransfer.Material.Beacon

end

end OAI.MathematicalPhysics.NavierStokes
