module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Garden
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Annals

/-!
# Igniting from the seam

For Paper II A19 we paint nested material markings at one particular
time: the seam in the quiet overlap, between the phase of accelerating
the sheet and the long emission. Here is the low interface for this.
The band ($ρ$ levels for the material markings) is common, but we
do not assume the layer itself fixed.

-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Material

open Analysis.AsymptoticField ChamberSolution ThroughLayer

variable [Scale] [Capacity]

/-- Torus data for use at the seam. -/
class Launch where
  palette : Thread
  chart : Prompt → AsymptoticVector3 → AsymptoticVector3

open Launch
variable [r : Params] [Annals]

/-- Painting material markings. -/
class Launch.Ready [Launch] : Prop where
  flash {p : Prompt} : p.OK →
    Flash (Real.exp (r.B 264)) palette (chart p) (Annals.layer p) seam

end HarmonicTransfer.Material

end

end OAI.MathematicalPhysics.NavierStokes
