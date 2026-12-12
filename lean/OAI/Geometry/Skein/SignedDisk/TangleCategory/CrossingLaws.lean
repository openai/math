import OAI.Geometry.ExoticSphere.Disk.CrossingFactors
import OAI.Geometry.Skein.SignedDisk.TangleCategory.ElementaryCrossings

/-!
Opposite crossings and the through tangle realize the required relations in the box.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory.Braid

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open ExoticSphere.Disk.Matching

structure CrossingRealization (F : TangleOperad) (P : F.OperadLaws) extends CrossingLaws F P where
  crossingTriple (p : ExoticSphere.Disk.Barrel.Ends) (l : p.l.n = 2) {a : Option Bool → p.DiskTangle} :
    CrossingTriple a 0 → toGradedRealization.IndependentCorner p a

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory.Braid
