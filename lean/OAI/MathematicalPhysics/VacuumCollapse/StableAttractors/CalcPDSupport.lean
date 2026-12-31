module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic

/-!
# Support of partial derivatives
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {E ι F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem tsupport_pds_subset (w : List ι) (f : E → F) :
    tsupport (pds w f) ⊆ tsupport f := by
  induction w with
  | nil => exact Set.Subset.refl _
  | cons i w ih => exact (tsupport_fderiv_apply_subset ℝ _).trans ih

theorem pds_eq_zero_of_notMem_tsupport (w : List ι) {f : E → F} {x : E}
    (hx : x ∉ tsupport f) : pds w f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_pds_subset w f h)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
