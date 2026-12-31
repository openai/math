module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.RightInverseStations
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Journey


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.SupplementaryPaths

open Analysis.AsymptoticField Set MovingDomain
open scoped FastCol

namespace Reference

open Repinning Cadence PressureFeedback ReferenceMotion HarmonicTransfer
open HarmonicTransfer.BufferedCylinder (Signal Day Hall)
open HarmonicTransfer.Material (Farm)
open PressureFeedback.LaunchLabels (Address)

variable [Scale] [p : Params] [BufferedCylinder.Day]
  [BufferedCylinder.Hall] [Material.Farm] [Plate] [Base]

def potential : AsymptoticVector3 → 𝓡 := fun x => Plate.n x 2

abbrev track : Roll := ⟨t1, t1.m⟩

/-- Reference journey on the whole T1 grid, including every virtual launch;
force-free leading layer in baseline ambient. -/
class Laws [LaunchLabels.Address] : Prop where
  ok : track.OK BufferedCylinder.aperture BufferedCylinder.scoreErr
  vertical : dz potential = Plate.n
  holds : Holds (yard 1) potential
  ground : Ground PortEnvironment.shelf (Real.exp (p.B 403)) (Real.exp (p.B 303))
    (Real.exp (p.B 303)) potential
  journey : Journey track (yard 8) (yard 1) WindingPlacement.gate₁ potential Plate.y 0 0

variable [Return.Baseline] [BufferedCylinder.Signal]

/-- The auxiliary emission from circle credit (before multiplying by
the nominal stress parameter), with station light. -/
def circle : Stream :=
  dim (light₁ nodeN) (Function.curry (MovingDomain.glow (LaunchDepth.Track.screen t1 nodeN ×ˢ yard 8)
    (Plate.y nodeN) (Plate.play nodeN).credit))

variable [Slot.Stress]

def leakage : Bill :=
  emit Base.source - emit (deployed light₁ (yard 8) Plate.y) - Slot.tau • emit circle

/-- The cost of passing from reference deployment + circle credit
to full baseline readings. -/
class Shortfall : Prop where
  circle_visible : Visible circle
  cash {d : Ports.Dial} : d.OK → Cash d leakage (‖Slot.tau‖ * Real.exp (-p.B 418))

end Reference

end PressureFeedback.SupplementaryPaths

end

end OAI.MathematicalPhysics.NavierStokes
