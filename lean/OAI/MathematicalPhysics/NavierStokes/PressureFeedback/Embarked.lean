module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Projection
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Setup
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Attach
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Volley
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Quote

/-!
# True root beneath the station motion

Record of its solution by layers; sketch of the absolute deformation
pair at each phase from a relative leader. Uses:

* absolute-frame comparison;
* silence away from the lanes;
* manifest of nominal velocities for replay;
* small probe oscillation.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback

open PressureFeedback Analysis.AsymptoticField Set Cadence MovingDomain NonlinearStack
open DifferentialLayer
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise
open BufferedCylinder (Day Hall)

variable [Scale] [p : Params]

section Passenger

namespace FinalInsertion

/-- The phase-less root underneath the nominal motion, on the full arena. -/
class Passenger where
  Y : SupplementaryPaths.Motion

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore]
  [Act] [Material.Farm] [VorticityClearance.Rough]

/-- Agreement in position and velocity. -/
def Near (Y : SupplementaryPaths.Motion) : Prop :=
  ∀ z ∈ span ×ˢ arena,
    ‖Y z - VorticityClearance.Rough.y z‖ ≤ exp (-p.B 824) ∧
    ‖MovingDomain.dot Y z - MovingDomain.dot VorticityClearance.Rough.y z‖ ≤ exp (-p.B 823)

end FinalInsertion

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore]
  [Act] [Material.Farm] [VorticityClearance.Rough]
variable [FinalInsertion.Room] [FinalInsertion.InsertionBounds] [FinalInsertion.Stage]
  [FinalInsertion.Gates] [FinalInsertion.Nominal] [FinalInsertion.Passenger]
variable [FinalInsertion.Radio] [FinalInsertion.Writer] [FinalInsertion.Chosen]

namespace Relay.Helm.Boarding

open FinalInsertion.Room FinalInsertion.Passenger FinalInsertion.Nominal

abbrev score := FinalInsertion.score false

/-- A batch for the seeded case, certified. -/
structure Solved where
  F : DifferentialLayer.Defo world.Sym
  z : DifferentialLayer.Run world.Sym 16
  P : SupplementaryPaths.Motion
  harvest : Yield score.stack (FinalInsertion.stock false) FinalInsertion.terms
    (FinalInsertion.volley FinalInsertion.Chosen.dial F FinalInsertion.tau) 17 z
  faint : ∃ r, DifferentialLayer.VPred (SymbolAlgebra.A.Indep 18) r ∧
    ‖(z.X 16).1 - r - FinalInsertion.seed‖ ≤ exp (FinalInsertion.logSeed - p.B 817.7)
  lays : EqOn picture.Y (score.lay z Y 17) FinalInsertion.floor.S
  root : score.Root z Y P
  strain : ∀ q ∈ world.U ×ˢ world.W,
    ‖MovingDomain.jacY Y P q - MovingDomain.jacY VorticityClearance.Rough.y
      (MovingDomain.dot VorticityClearance.Rough.y) q‖ ≤ exp (-p.B 817.7)

end Relay.Helm.Boarding

namespace FinalInsertion

open Nominal Passenger

variable [LaunchLabels.Address] [VorticityPreparation.LaunchDepth.Cabinet]
  [ReferenceMotion.Plate] [Repinning.Base]
  [Handoff] [Return.Baseline]

/-- Small oscillation through all offsets. -/
def Dim (Y : Pt → AsymptoticVector3) : Prop :=
  ∀ z ∈ floor.S, ∀ ξ,
    ‖Y (z.1, z.2.1, z.2.2 + Pi.single 18 ξ) - Y z‖ ≤ Real.exp (p.B 844 - p.B 900 / 2)

/-- Source data for absolute comparison and response. -/
class Embarked : Prop where
  shows : picture.Shows
  nice : floor.Nice (aside Y)
  vol : ∀ z ∈ span ×ˢ arena, (MovingDomain.frame Y z).det = 1
  near : Near Y
  leaf (β) : Near (picture.station β)
  batch : Nonempty Relay.Helm.Boarding.Solved
  decay : Dim picture.Y
  rate : Dim (dirDerivWithin Set.univ (1, 0, 0) picture.Y)

end FinalInsertion
end Passenger

namespace FinalInsertion

/-! ## Comparing station geometry with the leader

Read on the symbol room by layers; compare directly
with the rough motion outside.
-/

/-- Relative pair to absolute pair via correction strain. -/
def restorePair (D : AsymptoticMatrix3) (H : DifferentialLayer.Defo 𝓡) : DifferentialLayer.Defo 𝓡 :=
  (H.1, H.2 + D * H.1)

variable [Stage]

/-- Offset for phase. -/
def back (x : XA) : Ang := x.2 - Stage.reed.phase x.1

/-- The deformation pair of a picture. Phase argument. -/
def Picture.frame (a : Picture) (z : Pt) : DifferentialLayer.Defo 𝓡 :=
  Geo.reel (a.station (back z.2)) (z.1, z.2.1)

/-- The launch flux of a picture. Phase argument. -/
def Picture.flux [Room] [Gates] (a : Picture) (x : XA) : AsymptoticVector3 :=
  WaveMatch.spin (a.start (back x)) x.1

variable [VorticityClearance.Rough]

/-- Convert a relative leader to absolute frame. -/
def released (z : 𝓡 × AsymptoticVector3) (F : DifferentialLayer.Defo 𝓡) : DifferentialLayer.Defo 𝓡 :=
  restorePair (MovingDomain.jacY VorticityClearance.Rough.y
    (MovingDomain.dot VorticityClearance.Rough.y) z) F

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Encore] [Act] [Material.Farm]
variable [Room] [Nominal]

/-- Absolute comparison through the station, at every phase. -/
structure Sketch (H : Pt → DifferentialLayer.Defo 𝓡) : Prop where
  near (β) : Near (Nominal.picture.station β)
  on : ∀ z ∈ Room.world.S,
    ‖Nominal.picture.frame z - released (z.1, z.2.1) (H z)‖ ≤ exp (-p.B 817)
  off : ∀ z ∈ floor.S, z.2.1 ∉ Room.world.W →
    ‖Nominal.picture.frame z - Geo.reel VorticityClearance.Rough.y (z.1, z.2.1)‖ ≤ exp (-p.B 817)

end FinalInsertion
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
