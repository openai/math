module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.IncompressibleFlow.Existence
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.PotentialTheory.Impulse
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.PotentialTheory.Kernels
public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.RealProofs
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Graph.Proof
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Assemble


namespace OAI.MathematicalPhysics.NavierStokes.Singularities

@[expose] public noncomputable section

realize_link Analysis.IncompressibleFlow.Vorticity.Chamber.Energy.energy
realize_link Analysis.IncompressibleFlow.Vorticity.Chamber.Euler.existence
realize_link Analysis.IncompressibleFlow.Vorticity.Chamber.Energy.var_pair
realize_link Analysis.IncompressibleFlow.Vorticity.Chamber.realTheory
realize_link VorticityPreparation.VortexLayer.Graph.law

end

end OAI.MathematicalPhysics.NavierStokes.Singularities
