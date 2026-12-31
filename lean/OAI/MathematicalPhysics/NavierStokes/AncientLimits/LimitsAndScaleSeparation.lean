module

public import OAI.MathematicalPhysics.NavierStokes.AncientLimits.Statement
import OAI.MathematicalPhysics.NavierStokes.AncientLimits.Limits
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.Harmonic
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.StableCascade.Lifespan


open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace AncientLimits

theorem ancient_limits : Theorem :=
  limitsProof

end AncientLimits

end

end OAI.MathematicalPhysics.NavierStokes
