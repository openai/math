module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Extract
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.ExperimentBounds
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.EndgameOfPressureExperiment
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Exact


open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace PressureFeedback

/-- Construct the prepared rigs and their pressure feedback. The admissibility tests
use spatial radius $S^{-1}$. The bounds on the duct, panel winds and wind errors hold
at the larger radius $[510]^{-1}$. -/
theorem feedback_under_preparation : LocalControl.PreparedResults :=
  LocalControl.prepared_proof

open Analysis.AsymptoticField.SeparatedParameters LocalControl in
/-- At separated parameters, once factories exist at every sufficiently large slot
ratio, both experiments can be performed on any rig at the chosen mesh with
`Rig.ExperimentBounds`. A factory on that mesh is part of the conclusion. -/
theorem exhibits_of_manufactures [p : Params] [Separated p] (make : Manufactures) :
    ExhibitsFor (fun R => R.ExperimentBounds) :=
  Experiment.exhibitsFor_experimentBounds make

theorem cancellation_and_local_control : Experiment.ExperimentResults :=
  LocalControl.experiments_proof

end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
