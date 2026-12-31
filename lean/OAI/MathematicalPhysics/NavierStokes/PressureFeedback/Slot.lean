module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Grid
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Dial

/-!
# Winding paths in a slot

Common absolute timeline, paths through hours. Launches within a
small range of slot time, ending through slot suffix.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback

open Analysis.AsymptoticField Ports Set LaunchDepth

variable [Scale] [Params]

/-- Whole path from this launch, including end of slot and suffix. -/
abbrev LaunchDepth.Track.screen (c : LaunchDepth.Track) (i : ℕ) := hours ∩ (Track.path c) i

namespace Cadence

structure Seasons (c : LaunchDepth.Track) : Prop where
  margin {i t} : i ≤ c.m → t ∈ (Track.path c) i → 0.28 < t
  before : (Track.early c) ⊆ Iio 0.31
  short {i} : i ≤ c.m → (Track.shortBand c) i ⊆ hours
  pair {i} : i < c.m → (Track.pairBand c) i ⊆ hours

class Calendar [HarmonicTransfer.BufferedCylinder.Day]
    [HarmonicTransfer.BufferedCylinder.Hall] [Encore] [Act] : Prop where
  one : Seasons t1
  two : Seasons t2

end Cadence
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
