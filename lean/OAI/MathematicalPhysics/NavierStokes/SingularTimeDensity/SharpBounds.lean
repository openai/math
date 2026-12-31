module

public import OAI.MathematicalPhysics.NavierStokes.SingularTimeDensity.Statement
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.StableCascade.Lifespan
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Solo
import OAI.MathematicalPhysics.NavierStokes.SingularTimeDensity.Assembly.Pulse


open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace SingularTimeDensity

theorem sharp_density_bounds : Sharp :=
  Assembly.finish

end SingularTimeDensity

end

end OAI.MathematicalPhysics.NavierStokes
