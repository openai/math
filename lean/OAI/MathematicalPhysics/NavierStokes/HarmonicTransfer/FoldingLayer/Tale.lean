module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Layout
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Scene
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Annals
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Router
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Chart
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.PairOfPolynomialPrograms


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FoldingLayer

open Analysis.AsymptoticField ThroughLayer JoinedLayer Set Metric
open scoped FastPack

variable [Scale]

section
variable [Capacity]

/-- The layer as a function of the trial prompt, time and stress. -/
class Tale where
  layer : Prompt → Vortex

/-- Incident field through folding. -/
def velocity [Cmd] (t : 𝓡) (x : AsymptoticVector3) := VJet.ceval (Cmd.wave t) x

variable [Params]

def hours := HyperfiniteJoining.stage Slot.flip ChargingGeometry.entry

/-- Whole-family bounds; exterior readouts preserve analytic trials. -/
class TaleLaw [Cmd] [Tale] : Prop where
  ambient : ∀ ⦃p : Prompt⦄, p.OK →
    HyperfiniteJoining.Ambient hours velocity (fun _ => 1) HyperfiniteJoining.budget
      (scalePowerNorm (-0.84)) ‖TwoRegionControl.rSide‖ (Tale.layer p)
  glow : ∀ ⦃p : 𝓡 → Prompt⦄, Disc p → (∀ z, ‖z‖ < 1 → (p z).OK) →
    HyperfiniteJoining.Glow hours (Tale.layer ∘ p)

variable [Tale]

/-- At archive start; for every good prompt. -/
class ArchiveSeam [ChamberSolution.Annals] : Prop where
  seam : ∀ ⦃p : Prompt⦄, p.OK → ∀ σ, ‖σ‖ < Slot.tiny →
    Tale.layer p (ChargingGeometry.entry, σ) =
      ChamberSolution.Annals.layer p (ChargingGeometry.entry, σ)

/-- At Tip; only on the small outer trials after inner solves. -/
class TipSeam [Router] [Inner] [Passenger] : Prop where
  seam : ∀ s ∈ smallerBox, ∀ σ, ‖σ‖ < Slot.tiny →
    Tale.layer (Inner.prompt s) (Slot.flip, σ) = (Passenger.input s σ).state.raw

end

/-! ## The shuttle -/

/-- Nominal pocket map. -/
class Carriage where
  map : 𝓡 → AsymptoticVector3 → AsymptoticVector3

def pocket [Carriage] (t : 𝓡) : Set AsymptoticVector3 :=
  Return.portZone (Carriage.map t)

variable [p : Params]

/-- The nominal pocket transport is an admissible portage that
arrives at the identity placement. -/
class CarriageLaw [Cmd] [Carriage] : Prop where
  portage : Return.Portage Slot.flip ChargingGeometry.entry velocity Carriage.map
  arrive : ∀ x, ‖x‖ < 1 → Carriage.map ChargingGeometry.entry x = x

variable [Capacity] [Tale]

/-- Clearance and field control on and around the pocket. -/
class PocketLaw [Carriage] : Prop where
  vacuum : ∀ ⦃p : Prompt⦄, p.OK → ∀ t ∈ Icc Slot.flip ChargingGeometry.entry, ∀ x ∈ pocket t,
    ∀ σ, ‖σ‖ < Slot.tiny → Tale.layer p (t, σ) x = 0
  jet : ∀ ⦃p : Prompt⦄, p.OK → ∀ t ∈ Icc Slot.flip ChargingGeometry.entry, ∀ x ∈ pocket t,
    JetBound (closedBall 0 1) ((Tale.layer p).b (t, 0)) x (scalePowerNorm (-0.84)) ∧
    JetBound (closedBall 0 1) ((Tale.layer p).b1 t) x HyperfiniteJoining.variationCost
  disc : ∀ ⦃p : 𝓡 → Prompt⦄, Disc p → (∀ z, ‖z‖ < 1 → (p z).OK) →
    ∀ t ∈ Icc Slot.flip ChargingGeometry.entry, ∀ x ∈ pocket t,
      Disc (fun z => (Tale.layer (p z)).b (t, 0) x) ∧ Disc (fun z => (Tale.layer (p z)).b1 t x)

/-- Endpoint control for trajectories of the actual layer at strength
zero. The shuttle moves an off-center pocket; the bulk still ends
below the cone. -/
class Split [Cmd] [MovingLoop.Score] [MovingLoop.Session] : Prop where
  cone : ∀ ⦃q : Prompt⦄, q.OK → ∀ y,
    CTraj ((Tale.layer q).current velocity) y (Icc Slot.flip ChargingGeometry.entry) →
    ‖y Slot.flip‖ ≤ scalePowerNorm (p.S 232) →
    let x := y ChargingGeometry.entry
    ‖x‖ ≤ scalePowerNorm (p.S 232) ∧
      (x 2 ≤ 0 ∨ (x 2) ^ 2 ≤ (MovingLoop.Session.high ^ 2 + area x / MovingLoop.Session.cone) / 102)

end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
