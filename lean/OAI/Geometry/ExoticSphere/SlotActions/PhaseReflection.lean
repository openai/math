import OAI.CategoryTheory.BigradedDG.Morita.GradedRestriction
import OAI.Geometry.ExoticSphere.SlotActions.GeometricActions

/-!
Reflection compares phased and unphased actions before and after passage to the perfect hull.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace SlotActions.PhasedActions

open Skein.EnhancedSewing Charge.Collar Decomposition

variable {r : HeightSplitting} {P : SeamDecomposition r} {M : AnnularWords.Models}
  {R : PhasedCategories}
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {b : CylinderOps}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (AnnularWords.vacuumEnd M R) ()}
variable {m : PlacementData M P} {j : ForgetPhase R M P}

structure GradedRetractions (s : PhasedActions H b pin m j) where
  slot : s.localizationMap.localizedHull.slots.HomRetraction
  vertex (i) : (s.localizationMap.localizedHull.vertices i).HomRetraction
  localized : s.localizationMap.localized.slots.HomRetraction
  localizedV (i) : (s.localizationMap.localized.vertices i).HomRetraction

end SlotActions.PhasedActions

end

end OAI.Geometry.ExoticSphere
