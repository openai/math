module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhaseSchedule
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Geometry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FiveLaunchesForRightInversion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Yard


open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Geo

open MovingDomain Analysis.AsymptoticField Set
open Cadence
open PressureFeedback
open DifferentialLayer (Defo)
open PressureFeedback.SymbolAlgebra (Pt)
open PressureFeedback.PolarPhase (pr)
open BufferedCylinder (Day Hall)
open scoped FastCol Matrix Matrix.Norms.Elementwise

local notation "ST" => 𝓡 × AsymptoticVector3

variable [Scale]

/-- Pose of a placement. -/
def reel (Y : ST → AsymptoticVector3) (p : ST) : DifferentialLayer.Defo 𝓡 :=
  (frame Y p, frame (MovingDomain.dot Y) p)

/-- Pose, taking the spatial Jacobians on a section (phase + constant offset)
through the given point. -/
def taken {I : Type} (θ : AsymptoticVector3 → I → 𝓡) (Y : SymbolAlgebra.Pt I → AsymptoticVector3)
    (p : SymbolAlgebra.Pt I) : DifferentialLayer.Defo 𝓡 :=
  reel (NonlinearStack.sample θ (p.2.2 - θ p.2.1) Y) (p.1, p.2.1)

/-- Depth-normalize both. -/
def bar₂ (d : ℝ) (F : DifferentialLayer.Defo 𝓡) : DifferentialLayer.Defo 𝓡 := (bar d F.1, bar d F.2)

/-- Spin of a pose. For an actual volume-preserving placement: pulled-back vorticity. -/
def spin (F : DifferentialLayer.Defo 𝓡) : AsymptoticVector3 := axial (F.1ᵀ * F.2)

def col₂ (i : Fin 3) (F : DifferentialLayer.Defo 𝓡) :=
    (F.1 *ᵥ asymptoticUnitVec i, F.2 *ᵥ asymptoticUnitVec i)

def wedge (F : AsymptoticMatrix3) : AsymptoticVector3 := crossProduct
    (F *ᵥ asymptoticUnitVec 0) (F *ᵥ asymptoticUnitVec 1)

variable [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm]

namespace Ghost

abbrev yaw := PolarPhase.K → 𝓡
abbrev pose := PolarPhase.EP.plan.theta
abbrev station := nodeN
abbrev FrameField := SymbolAlgebra.Pt PolarPhase.K → DifferentialLayer.Defo 𝓡
abbrev YawField := SymbolAlgebra.Pt PolarPhase.K → AsymptoticVector3

/-- Comparing across the station label/angle caps. -/
def Within (x x' : AsymptoticVector3) (θ θ' : yaw) : Prop :=
  ‖x' - x‖ < (PolarPhase.pr 407)⁻¹ ∧ ‖(x' - x) 2‖ < (PolarPhase.pr 423)⁻¹ ∧
    ‖PolarPhase.EP.plan.da * (θ' - θ)‖ < 1

/-- Normalized size, variation across caps, and tilt when depth is one. -/
structure Quote (L : FrameField) : Prop where
  size : ∀ t ∈ (LaunchDepth.Track.screen t1) station, ∀ x ∈ yard 8, ∀ θ,
    ‖bar₂ (d₁ station t) (L (t, x, θ))‖ ≤ PolarPhase.pr 329
  variation : ∀ t ∈ (LaunchDepth.Track.screen t1) station,
    ∀ x ∈ yard 8, ∀ x' ∈ yard 8, ∀ θ θ', Within x x' θ θ' →
      ‖bar₂ (d₁ station t) (L (t, x, θ) - L (t, x', θ'))‖ ≤ (PolarPhase.pr 364.1)⁻¹
  tilt : ∀ t ∈ (LaunchDepth.Track.screen t1) station, d₁ station t = 1 →
    ∀ x ∈ yard 8, ∀ θ,
      ‖PolarPhase.Polar.dr x ⬝ᵥ spin (L (t, x, θ))‖ ≤ Real.exp (-0.9 * p.B 365)

/-- Match the quote to Y, at the station. -/
def Check (Y : YawField) (L : FrameField) : Prop :=
  ∀ t ∈ (LaunchDepth.Track.screen t1) station, ∀ x ∈ yard 8, ∀ θ,
    ‖bar₂ (d₁ station t) (taken pose Y (t, x, θ) - L (t, x, θ))‖ ≤ (PolarPhase.pr 365)⁻¹

end Ghost

namespace Final

abbrev yaw := PolarPhase.KP → 𝓡
abbrev pose := PolarPhase.P.plan.theta
abbrev station := nodeStar
abbrev dial := PortEnvironment.Launch.Strip.dial
abbrev FrameField := SymbolAlgebra.Pt PolarPhase.KP → DifferentialLayer.Defo 𝓡
abbrev YawField := SymbolAlgebra.Pt PolarPhase.KP → AsymptoticVector3

/-- B to the power s. -/
abbrev bp (s : ℝ) := Real.exp (s * p.B 360)

/-- Arc prices for a (normalized) pose.
Horizontal/vertical labels are column labels. -/
structure Arcs (F : 𝓡 → DifferentialLayer.Defo 𝓡) (H Z G h : ℝ) : Prop where
  both : Fare F Z
  horiz : ∀ i, i ≠ 2 → Fare (fun z => col₂ i (F z)) H
  transverse : H⁻¹ ≤ ‖wedge (F 0).1‖
  grad : Fare (fun z => (F z).2 * ((F z).1)⁻¹) G
  sector : Sector (fun z => (F z).1) h

/-- Arc estimates including strain and sector; variation across angle cap.
Distinguish horizontal columns: much tighter. -/
structure Quote (L : FrameField) : Prop where
  arcs : ∃ h < 1, ∀ t ∈ (LaunchDepth.Track.screen t1) station, ∀ w ∈ dial.width t,
    ∀ x ∈ yard 8, ∀ θ,
      Arcs (fun z => bar₂ (d₁ station t) (L (t + z * w, x, θ)))
        (PolarPhase.pr 349.9) (bp 2.02) (PolarPhase.pr 354) h
  variation : ∀ t ∈ (LaunchDepth.Track.screen t1) station,
    ∀ x ∈ yard 8, ∀ θ θ', ‖θ' - θ‖ < bp (-2.55) →
      let diff := bar₂ (d₁ station t) (L (t, x, θ) - L (t, x, θ'))
      ‖diff‖ ≤ bp (-0.05) ∧ ∀ i, i ≠ 2 → ‖col₂ i diff‖ ≤ bp (-2.07)

/-- Match the quote to Y, at the station. Here error on temporal arcs. -/
def Check (Y : YawField) (L : FrameField) : Prop :=
  ∀ t ∈ (LaunchDepth.Track.screen t1) station, ∀ w ∈ dial.width t,
    ∀ x ∈ yard 8, ∀ θ,
      Fare (fun z => bar₂ (d₁ station t)
        ((taken pose Y - L) (t + z * w, x, θ))) (PolarPhase.pr 464)⁻¹

end Final
end PressureFeedback.Geo

end

end OAI.MathematicalPhysics.NavierStokes
