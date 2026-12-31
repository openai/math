module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Exhibit
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Pins
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Premiere
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Labels

/-! # The prepared target space -/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.FourierSynthesis

open Analysis.AsymptoticField StableCascade LayerGeneration

variable [Width]

abbrev zlen (i : ℕ) := (Width.panel i).z

abbrev Slots [Scale] (len : RepresentativeSequence ℕ) := DCol (fun i => Fin (len i) → ℝ)

/-- A program of launch potentials in the Ascent solver.
The coordinates are indexed exactly by the Z-space of the console. -/
class Machine where
  spectrum : RepresentativeSequence VortexLayer.Carriers
  target (i : ℕ) : ((Width.panel i).Z → ℝ) →ₗ[ℝ] VortexLayer.Target

/-- The shared carrier palette and launch cube are admissible. -/
class Machine.OK [Machine] [Cache] [Premiere] [p : Params] [Scale] : Prop where
  palette : Ev i, Palette (Cache.p i) (spectrum i)
  works : Ev i, ∀ z, ‖z‖ ≤ scalePower (p.B 857) i →
    TargetOK (Cache.p i) (Premiere.program i) (spectrum i) 500 (target i z)

end PressureFeedback.FourierSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
