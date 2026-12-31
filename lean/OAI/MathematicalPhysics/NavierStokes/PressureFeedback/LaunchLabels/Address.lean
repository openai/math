module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Calendar
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LaunchLabels

open Analysis.AsymptoticField Asymptotic.Wind BufferedCylinder Set Metric

variable [Scale]

/-- Root address. Cartesian labels `p = (x,z)` with horizontal vector `x`,
longitude z in the straightened coordinate. -/
class Address where
  /-- Open label region with buffer around packet. Each longitudinal slice radial. -/
  disk : Set AsymptoticVector3
  a : 𝓡
  b : 𝓡 → AsymptoticVector2
  f0 : 𝓡

variable [Address]

namespace Address

/-- Map to unwound coordinates. Affine in horizontal slices. -/
def q (p : AsymptoticVector3) := mk3 (a • hor p + b (p 2)) (p 2 + f0)

/-- Longitude projection of `disk` (via points on axis). -/
def axial : Set 𝓡 := {z | mk3 0 z ∈ disk}

end Address

open Address

class AddressOK [w : Params] [Hall] : Prop where
  zero : (0 : AsymptoticVector3) ∈ disk
  radial {x} : x ∈ disk → ∀ t ∈ Icc (0 : 𝓡) 1, mk3 (t • hor x) (x 2) ∈ disk
  axis {x} : x ∈ disk → x 2 ∈ Address.axial
  region : OpenRep disk
  margin {x y} : x ∈ disk → ‖y - x‖ ≤ Real.exp (-w.B 270) → y ∈ disk
  bound {x} : x ∈ disk → ‖x‖ ≤ Real.exp (w.B 270)
  narrow {x} : x ∈ disk → ‖hor x‖ ≤ 1
  axial_margin {s t} : s ∈ Address.axial → ‖t - s‖ < 1 → t ∈ Address.axial
  a_pos : 0 < a
  a_norm : ‖a‖ = 1
  jac : Hall.r ^ 3 * a ^ 2 = 1
  b_reg : RegularOn b Address.axial
  b_jet {s} : s ∈ Address.axial → JetBound (closedBall 0 1) b s 1
  q_reg : RegularOn q disk
  image : MapsTo q disk (strip 0.4)
  inj {x y} : x ∈ disk → y ∈ disk → Same (q x) (q y) → x = y

end PressureFeedback.LaunchLabels

end

end OAI.MathematicalPhysics.NavierStokes
