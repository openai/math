module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker.Algorithm
import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker.Tile1
import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker.Tile2
import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker.Tile3

/-!
# Certificate of Euler fold sweep
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker

public theorem certificate : Certified [] [Kronecker.scale] :=
  .join Tile1.certified (.join Tile2.certified Tile3.certified)

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Checker
