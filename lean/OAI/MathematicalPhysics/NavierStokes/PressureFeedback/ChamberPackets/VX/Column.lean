module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Vessel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FourierSynthesis.Machine
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Entry.Warm
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.FramesForCargoTransport


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.VX

open Analysis.AsymptoticField Set
open StableCascade LayerGeneration

variable [Scale]

/-- The cameo of actual and virtual placements, as consumed by rough pivot. -/
class Theater where
  actual : Cargo.Placement
  enter : 𝓡
  meet : 𝓡
  pivot : 𝓡
  depth : 𝓡 → ℝ

def Theater.scene [Theater] [Relay.Helm] : Cargo.Scene where
  g := Relay.Helm.deck
  actual := actual
  enter := enter
  meet := meet
  pivot := pivot
  active := Relay.Helm.ship.active
  depth := depth

/-- Nominal fire at the stove. Also marks the seats to catch an impulse
at `S.f`, in physical coordinates. These labels should lie strictly
inside the active sectors. -/
class Spotlight where
  fire : Entry.Fire
  locker : Set AsymptoticVector3

variable [Width] [FourierSynthesis.Machine]

abbrev Keys := DCol (fun i => (Width.panel i).Z → ℝ)

/-- A knob assignment captures this warm launch potential. -/
def Engraved (S : Entry.Stove) (z : Keys) (ψ : AsymptoticVector3 → 𝓡) : Prop :=
  ∀ Z, Represents Z z → Entry.Loads S ψ
    (fun i => VortexLayer.profile (FourierSynthesis.Machine.spectrum i)
      (FourierSynthesis.Machine.target i (Z i)))

variable [Spotlight]

def Opens (S : Entry.Stove) (z : Keys) : Prop :=
  Engraved S z Spotlight.fire.ψ

variable [Params] [Theater] [Relay.Helm]

/-- A compatible invitation uses a known or a prefix momentum model,
with section-zero mass agreeing with the impulse at the doorway. -/
def Introduces (S : Entry.Stove) (K : Entry.Spark) : Cargo.Invitation → Prop
  | .known k _ | .cast k _ _ =>
      ∀ y, K.π S.f y =
        Cargo.mass Theater.scene Theater.scene.actual k 0 (Theater.scene.enter, y)
  | _ => False

/-- Column for calibration or actuation. -/
structure Column (S : Entry.Stove) (z : Keys) (K : Entry.Spark) (i : Cargo.Invitation) :
    Prop where
  lights : Entry.Lights S Spotlight.fire K
  engraved : Engraved S z K.ψ
  kept (y : AsymptoticVector3) : K.π S.f y ≠ 0 → y ∈ Spotlight.locker
  valid : i.Valid Theater.scene
  introduces : Introduces S K i

end PressureFeedback.ChamberPackets.VX

end

end OAI.MathematicalPhysics.NavierStokes
