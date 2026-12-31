module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Light
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Grid

/-!
# The early/late marker

Halfway through the F to V gap. The marker law `Verge` hides
the grid; `Octave` is for users working with that same grid.
-/

open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace StableCascade.ReturnCalibration
open Analysis.AsymptoticField Cadence BufferedCylinder

section

wvariable GridOK Marker

class Octave : Prop where
  level : Marker.level = (t2.gate nodeF + t2.gate nodeV) / 2

end

theorem markerStep : WStep (GridOK) (Marker Octave : Verge) := by
  filter_upwards
  intros
  let : Marker := ⟨(t2.gate nodeF + t2.gate nodeV) / 2⟩
  refine ⟨inferInstance, ⟨rfl⟩, ⟨?_⟩⟩
  have v : nodeV < t2.m := GridOK.v.lt
  have e := GridOK.timed₂.laws
  have low := GridOK.launch₂.trans (e.launch_lt (GridOK.fv.trans v).le)
  have high := (e.gate_lt v le_rfl).trans (GridOK.finish₂.trans_lt GridOK.neck_lt)
  have mid := e.gate_lt GridOK.fv v.le
  change (t2.gate nodeF + t2.gate nodeV) / 2 ∈ _
  constructor <;> linarith

end StableCascade.ReturnCalibration

end

end OAI.MathematicalPhysics.NavierStokes
