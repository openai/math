import OAI.Geometry.ExoticSphere.BigradedTrace.GenericLocalization
import OAI.Geometry.ExoticSphere.BoundaryProjections
import OAI.Geometry.ExoticSphere.RestorationSquare.RestorationDiagram

/-!
Generic localization implies centrality of the slot parameters in each seam factor.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace RestorationSquare

open OAI.Algebra.BigradedComplex Charge.Collar AnnularWords
open Decomposition Skein.EnhancedSewing

variable {x : HeightSplitting} {P : SeamDecomposition x} {M : Models}
variable {R : PhasedCategories} {b : CylinderOps}
  {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}
  {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData H b pin P}

theorem centralParameters_of_genericLocalization (st : BigradedTrace.GenericLocalization F) :
    CentralParameters F := by
  intro i a z h y
  rw [(st.leg i a).ring]
  exact st.generic.leg_central i trivial a h y

end RestorationSquare

end

end OAI.Geometry.ExoticSphere
