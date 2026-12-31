module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Statement
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Choreography
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Emission
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.Harmonic
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.PotentialTheory.Kernels
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Main
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GalileanScalingAssembly


open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace HarmonicTransfer

theorem single_layer_emission : SingleLayerEmission :=
  singleLayerEmissionProof

theorem prescribed_local_flows : PrescribedLocalFlows :=
  prescribed_of_emission

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
