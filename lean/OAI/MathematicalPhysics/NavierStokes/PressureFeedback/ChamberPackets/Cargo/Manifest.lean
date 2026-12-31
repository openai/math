module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Seat
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Asset
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.VX.Column
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Scenery


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ChamberPackets.Cargo

open Analysis.AsymptoticField Set Filter
open Relay hiding Ang probe
open scoped FastCol Matrix Matrix.Norms.Elementwise
open VX

variable [Params] [Scale]

/-- Equipped for cargo transport. -/
def Installed (s : Scene) : Prop :=
  ∃ v y j Ω l,
    Dressed s j ∧ Gear s v y l ∧ Covers s v Ω y j l ∧
    ∀ t ∈ s.tailTime, VR.Seam s.active Ω j y t

variable [Helm] [Theater]

class Equipped : Prop where
  installed : Installed Theater.scene

class Houselit : Prop where
  house : House Theater.scene

class Afloat [Scenery] : Prop where
  pilots : Pilots Theater.scene Scenery.c Scenery.f

end PressureFeedback.ChamberPackets.Cargo

end

end OAI.MathematicalPhysics.NavierStokes
