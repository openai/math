module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.AxialMasksAndPhaseIssue
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Embarked
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Voyage
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.PressureEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Vertical.CertificateAndEstimatesOfRR

/-!
# Setting the helm

* Build the deployment on the K era. The equations
  in three groups: `Fitted`, `Aligned`, `Deployed`.
* Further certificates to collect on this deployment: the
  static checks (`Documented`); and, on the chosen aperture
  flight, the inputs to pressure recovery, in `Sailing`,
  `Accepted`, `Checked`. See [PressureEstimatesForRoughLeaves](../PressureEstimatesForRoughLeaves.lean).
* There's also `Compared`, a strong geometry comparison
  on that flight, not requiring the deployment to formulate
  (and used separately).
-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Relay.Helm

open Analysis.AsymptoticField PressureFeedback Cadence

section
open BufferedCylinder (Day Hall)

variable [Scale] [Params] [Helm]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]
variable [Material.Farm]

/-- Fitting the desk to the era of K, on the rough-motion labels. -/
class Fitted [VorticityClearance.Rough] : Prop where
  start : deck.start = t2.start nodeV
  stop : deck.stop = PressureLaw.finish
  early : ship.early = PressureLaw.hand (-1)
  W : deck.W = yard 7.6
  core : deck.core = yard 7.4
  CY : ship.CY = VorticityClearance.Rough.y

end

section

variable [Scale] [Params] [Helm]

/-- The gear: active region, phases, weight schedule. -/
class Aligned [LaunchLabels.Address] [BufferedCylinder.Day]
    [Cadence.Act] [Material.Farm]
    [FinalInsertion.Marker] [FinalInsertion.Stage] : Prop where
  active : ship.active = FinalInsertion.active
  lanes : deck.lanes = FinalInsertion.lanes
  reed : ship.reed = FinalInsertion.Stage.reed
  phase : deck.phase = FinalInsertion.Stage.reed.phase
  focus : ship.focus = FinalInsertion.Marker.focus
  delta (z) : deck.delta z = Real.exp (ship.rise z.1 z.2 - Expo.gain / 2)

/-- Workspace checks. -/
class Documented [FinalInsertion.Room] : Prop where
  yard : ship.Yard deck
  grows : ship.Grows deck
  room : Within deck FinalInsertion.Room.world

end

section
open FinalInsertion.Nominal

/-- The through-data: the root and the results at the leaf. -/
class Deployed [Scale] [Params] [Helm] [FinalInsertion.Nominal] [FinalInsertion.Passenger]
    [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates] : Prop where
  RY : ship.RY = FinalInsertion.Passenger.Y
  leaf : deck.leaf = picture.Y
  flux : ship.flux = picture.flux
  F (z) : deck.F z = (picture.frame z).1
  B (z) : deck.B z = DifferentialLayer.beta (picture.frame z)

theorem deploy : WStep
    (BufferedCylinder.Day BufferedCylinder.Hall Act Encore
      Material.Farm LaunchLabels.Address
      VorticityClearance.Rough FinalInsertion.Room FinalInsertion.Stage FinalInsertion.Gates
        FinalInsertion.Marker FinalInsertion.Nominal FinalInsertion.Passenger)
    (Helm Fitted Aligned : Deployed) := by
  filter_upwards with p
  intros
  let e : Ship := {
    reed := FinalInsertion.Stage.reed
    active := FinalInsertion.active
    focus := FinalInsertion.Marker.focus
    flux := picture.flux
    early := PressureLaw.hand (-1)
    CY := VorticityClearance.Rough.y
    RY := FinalInsertion.Passenger.Y
  }
  let g : Deck := {
    start := t2.start nodeV
    stop := PressureLaw.finish
    W := yard 7.6
    core := yard 7.4
    lanes := FinalInsertion.lanes
    phase := FinalInsertion.Stage.reed.phase
    leaf := picture.Y
    F := fun z => (picture.frame z).1
    B := fun z => DifferentialLayer.beta (picture.frame z)
    delta := fun z => Real.exp (e.rise z.1 z.2 - Expo.gain / 2)
  }

  let u : Helm := ⟨g, e⟩
  exact ⟨u,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩,
    ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩⟩

end

/-! ## Through-data certificates -/

open Filter BufferedCylinder.Box Vertical
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion
  (Room Stage Gates Marker Writer Radio Chosen Nominal)

variable [Scale] [Params] [FinalInsertion.Room] [FinalInsertion.Stage] [Gates]
  [Writer] [Radio] [Chosen]

/-- Comparing to the leader: the absolute deformation pair. -/
class Compared [BufferedCylinder.Day] [BufferedCylinder.Hall]
    [Encore] [Act] [Material.Farm]
    [VorticityClearance.Rough] [Nominal] : Prop where
  sketch : FinalInsertion.Sketch (fun z => Room.world.pathF z.2 (Chosen.flight.F 17) z.1)

variable [Helm]

/-- Geometry for both watches. Ready to replay. -/
class Sailing : Prop where
  ready : ship.Ready deck
  depot : Depot ship deck (FinalInsertion.score true) Chosen.flight
  manifest : ∃ y v, Manifest ship deck
    (FinalInsertion.score true) Chosen.flight FinalInsertion.seed y v
  paint : ∀ᶠ b in atTop, Paint deck b Chosen.flight

open LocalProgram

/-- Conditions for RF with any cast: resonant probe estimate
through both watches and full aperture response on the full watch. -/
class Accepted [LocalProgram.Panelist] : Prop where
  admits (b) : ∀ stop ∈ deck.span,
    Admits ship deck (FinalInsertion.score true) Chosen.flight b stop
  answers (b) {β d} : Play β d →
    Answers ship deck b (FinalInsertion.score true) Chosen.flight FinalInsertion.seed (dial β d)
  vertically {β d} : Play β d → Vertically deck (dial β d)

/-- Geometry checks about the shape of the leader. -/
class Checked : Prop where
  path : ∃ t, Round ship deck t Chosen.flight

end PressureFeedback.Relay.Helm

end

end OAI.MathematicalPhysics.NavierStokes
