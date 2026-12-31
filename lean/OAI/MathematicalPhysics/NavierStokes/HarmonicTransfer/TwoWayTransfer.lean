module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.OneHarmonicField
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Transfer.Proof
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Statement
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Transfer
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.TwoWayRealTransfer


open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace HarmonicTransfer

/-- Match regular and singular harmonic signals over the reals, with the time windows
and precision specified in `PhysicalTransfer.TwoWay`. -/
theorem two_way_physical_transfer : PhysicalTransfer.TwoWay :=
  PhysicalTransfer.twoWay

/-- Two-way harmonic matching in the asymptotic field, including the late return bound. -/
theorem two_way_asymptotic_transfer : Transfer.HasTwoWayTransfer :=
  Transfer.twoWay

theorem commandForTwo : TwoRegionControl.Result :=
  TwoRegionControl.resultProof

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
