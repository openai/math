module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Theory
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Playback
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Lift.WaveProof


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.KernelSynthesis
open Analysis.AsymptoticField

attribute [local instance] kit

private theorem construction [Scale] [p : Params] [Separated p] : Theory where
  toot := toot
  issue patch timing price := by
    obtain ⟨g, issued, share, cover⟩ := Bins.issue patch timing price
    refine ⟨g, issued, ?_⟩
    intro motion O oracle σ _ S source
    obtain ⟨⟨left, hear⟩, right, sound⟩ := Lift.produce patch motion timing source
    obtain ⟨I, stage⟩ := Lift.stage patch motion
    exact Desk.playback
      ⟨_, I, stage, _, g, share, S, O, left, right, issued.toOK, cover,
        fun i => (issued.focus i).symm,
        source, oracle, hear, sound⟩

public theorem make : WStep () (Kit : Theory) := by
  filter_upwards [eventually_isSeparated] with p hp
  intro _
  exact ⟨kit, construction⟩

end PressureFeedback.KernelSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
