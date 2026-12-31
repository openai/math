module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.Chip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKEval

/-!
# Angular test functions

Interior evaluation, for identifying derivatives of device readings
and kernels. The interior of the dome covers every detector.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped Accelerate

theorem compact_dome : IsCompact (closure (interior dome)) :=
  (Metric.isBounded_closedBall.subset interior_subset).isCompact_closure

theorem shell_inside : shell 3 ⊆ interior dome := by
  intro d hd
  apply interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
  rw [Metric.mem_ball, dist_zero_right]
  exact (norm_le_len d).trans_lt ((show len d = 1 from hd).trans_lt one_lt_two)

theorem eval_reg : COn 3 eval (interior dome) :=
  CKSpace.cOn_eval (k := 3)

theorem eval_slice {f : Label → ℝ} (hf : COn ⊤ f univ) (t : ℝ) {d : D}
    (hd : d ∈ interior dome) :
    eval d (slice f t) = f (t, d) :=
  have hs : CKOn 4 (fun d => f (t, d)) dome :=
    CKOn.of_cOn compact_dome fun _ _ => ((hf _ trivial).lower le_top).chain
      (contDiffAt_const.prodMk contDiffAt_id)
  hs.rep (subset_closure hd)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard
