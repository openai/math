module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

/-!
# Coordinate partials

Specializations for coordinate projections and their compositions.
The indexing convention matches `axis_apply`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pd_proj_coord (i j : ι) (x : ι → ℝ) :
    pd i (fun y => y j) x = if j = i then 1 else 0 := by
  rw [pd_apply (f := fun y => y) i differentiableAt_id, pd_id, axis_apply]

theorem pd_comp_proj (i : ι) {j : ι} {x : ι → ℝ} {f : ℝ → E} {v : E}
    (h : HasDerivAt f v (x j)) :
    pd i (fun y => f (y j)) x = if j = i then v else 0 := by
  rw [pd_chain (f := fun y : ι → ℝ => y j) i h.differentiableAt (differentiableAt_apply _ _),
    pd_proj_coord]
  split
  · exact h.deriv
  · exact map_zero _

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
