module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Statement
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.VorticityPreparation.VortexLayer
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Main


open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace VorticityPreparation.VortexLayer

theorem prepare_vortex_layer : VortexLayerTheorem :=
  vortexLayerProof

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
