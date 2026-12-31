module

public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Statement
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.StableCascade.Lifespan
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Solo
import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Events.Theorem


open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace ViscosityControl

theorem first_singularities : PrescribedFirstSingularities :=
  Events.firstEvents

theorem ray_alternation : AlternationOnRay :=
  Events.firstRays

end ViscosityControl

end

end OAI.MathematicalPhysics.NavierStokes
