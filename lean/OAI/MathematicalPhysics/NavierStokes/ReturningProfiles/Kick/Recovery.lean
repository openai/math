module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Realization.Basins
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick.Stability
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick.Statement

/-! # Recovery after kicks (Corollary 7.9)

`Kick.stability` proves Corollary 7.9 of Paper V.
-/

public section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick

theorem stability : Stability := prove_stability

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Kick

end
