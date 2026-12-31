module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Jump.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Statement
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Solo
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Construction


open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace StableCascade.Jump

theorem stable_first_singularities : StableFirstSingularities :=
  StableCascade.proveJump

end StableCascade.Jump

namespace StableCascade

theorem stable_first_singularities : StableFirstSingularities :=
  stable_first_singularities_of_cascade

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
