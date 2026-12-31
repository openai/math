module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Definition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Exhibit
public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic

/-!
# Coordinating the through-placement

* `Premiere`: the ordinary program for the preparation chamber.
  For how it uses a given needle, see `Premiere.OK` in `Screening`.
* `Ticket`: for the Col-limit geometry of that program — how to
  label particles. See `View` for the ticket guarantees and the
  relation of the program to placement.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.IncompressibleFlow.VolumePreserving
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration
open Analysis.AsymptoticField

class Premiere where
  program : RepresentativeSequence Plan
  intro : RepresentativeSequence Motion

open scoped Matrix

variable [Scale]

class Ticket where
  L : 𝓡 → AsymptoticMatrix 2 2
  c : 𝓡 → AsymptoticVector2
  off : 𝓡
  per : 𝓡
  w : 𝓡
  raw : RepresentativeSequence ℝ

namespace Ticket
variable [Ticket]

def hat (p : AsymptoticVector3) : AsymptoticVector3 :=
  mk3 (L (p 2) *ᵥ hor p + c (p 2)) (p 2 + off)

@[simp] theorem hor_hat (p : AsymptoticVector3) : hor (hat p) = L (p 2) *ᵥ hor p + c (p 2) :=
  hor_mk3 ..

@[simp] theorem axial_hat (p : AsymptoticVector3) : hat p 2 = p 2 + off := rfl

end Ticket
end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
