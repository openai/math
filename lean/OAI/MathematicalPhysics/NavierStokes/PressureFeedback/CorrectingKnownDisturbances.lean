module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Statement
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.Harmonic.Frame
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.Harmonic
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.PotentialTheory.Kernels
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Experiment.Feedback


open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace PressureFeedback

theorem knownDisturbance : Experiment.KnownDisturbance :=
  Experiment.known

end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
