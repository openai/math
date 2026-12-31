module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget

/-!
# Workspace of the final wave-stack insertion

The waveform solve runs on a larger velocity workspace than the
symbol solver. The two runs (before seeding; with seed) use identical
raw data (other than seeding); the unseeded one uses an extra color
test for low time rates.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set
open Real (exp)
open scoped FastCol

variable [Scale] [p : Params]

open MovingDomain

/-- Both desk regimes in one. -/
class InsertionBounds where
  base : StressInverse.ProbeBudget
  spot : Sky AsymptoticVector3
  moon : Color

/-- See also `FinalInsertion.gate`. Use `true` to (also) impose a low-time-rate
illumination test. -/
def desk [InsertionBounds] (dark : Bool) : StressInverse.ProbeBudget :=
  { InsertionBounds.base with stars := if dark then InsertionBounds.base.stars else {InsertionBounds.spot} }

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
