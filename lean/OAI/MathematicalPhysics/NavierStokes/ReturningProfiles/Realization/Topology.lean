module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Schedule.PrescribedProfiles
public import OAI.AlgebraicTopology.Winding.Examples
public import OAI.AlgebraicTopology.Winding.CupProduct
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.BasinHomotopyGroups
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.BasinTopology
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.BasinHomotopyEquivalence
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.ProfileWinding

/-! # Topology (§17, Theorem 1.8)

The instance `Realization.instBasinTopology` proves Theorem 1.8 of Paper V.
-/

public section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Realization

instance instBasinTopology : BasinTopology := proveBasinTopology

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Realization

end
