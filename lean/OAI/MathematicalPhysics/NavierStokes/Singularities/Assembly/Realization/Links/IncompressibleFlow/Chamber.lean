module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.IncompressibleFlow.Existence
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.PotentialTheory.Kernels
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.ParabolicContinuation
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.ParabolicSmoothing
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Assemble


namespace OAI.MathematicalPhysics.NavierStokes.Singularities

@[expose] public noncomputable section

realize_link Analysis.IncompressibleFlow.Vorticity.Chamber.parabolicSmooth
realize_link Analysis.IncompressibleFlow.Vorticity.Chamber.parabolicPreserve
realize_link Analysis.IncompressibleFlow.Vorticity.Chamber.viscousTheory

end

end OAI.MathematicalPhysics.NavierStokes.Singularities
