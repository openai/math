module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.PotentialTheory.Impulse
public import OAI.Analysis.PotentialTheory.BiotSavart.RepresentativeComparison
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumSteps
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpeedLocalization.Lights
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpeedLocalization
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PopulationEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Params
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RideSolver
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time.DivisionByChargeWeight
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Assemble


namespace OAI.MathematicalPhysics.NavierStokes.Singularities

@[expose] public noncomputable section

realize_step Solo, Exact, Transfer, CW, Real, Decode HarmonicTransfer.FarApart.step

realize_step Solo, Exact, Transfer, Decode HarmonicTransfer.SpeedLocalization.putGrid

realize_link Analysis.PotentialTheory.BiotSavart.colKernelTheory

realize_step Solo, Exact, Transfer, Decode HarmonicTransfer.Ride.solver_step
realize_step Solo, Exact, Transfer, Decode HarmonicTransfer.Lay.putD
realize_step Solo, Exact, Transfer, Decode HarmonicTransfer.Lay.putPad
realize_step Solo, Exact, Transfer, Decode HarmonicTransfer.SpeedLocalization.setLights
realize_step Solo, Exact, Transfer, Decode HarmonicTransfer.buildGrate

realize_step Solo, Exact, Transfer, Decode HarmonicTransfer.Time.buildDivision

end

end OAI.MathematicalPhysics.NavierStokes.Singularities
