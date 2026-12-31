module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Arithmetic.Statement
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.IncompressibleFlow.Chamber
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.PotentialTheory.Kernels
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.VorticityPreparation.Packets
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Arithmetic.AndStableStorage


open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace VorticityPreparation.LocalizedVorticity.Arithmetic

/-- Arithmetic operations and restoration of stored values can be implemented with pulses
that use at most one basic instrument at a time on the workspace. -/
theorem arithmetic_and_stable_storage :
    ArithmeticAndStableStorage :=
  result

end VorticityPreparation.LocalizedVorticity.Arithmetic

end

end OAI.MathematicalPhysics.NavierStokes
