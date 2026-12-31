module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalDefs
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinFiber

/-!
# Normalized spin lift in a Cartesian neighborhood
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

set_option autoImplicit false

open SmoothBranching
open Filter Kerr AP
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

public lemma unit_section {z : V 4} (hz : x z < 2) :
    ∃ g, ContDiffAt ℝ ∞ g z ∧
      ∀ᶠ y in 𝓝 z, qsq (g y).u = 1 ∧ (g y).w < 2 ∧ event (g y) = y := by
  obtain ⟨f, hf, he⟩ := exists_local_spinor (x_lt_iff.mp hz)
  refine ⟨fun y => ((y 0, x y), f (sp y)),
    ((contDiffAt_pi.mp contDiffAt_id 0).prodMk (contDiffAt_x hz)).prodMk
      ((hf.of_le le_top).comp z contDiff_sp.contDiffAt), ?_⟩
  filter_upwards [continuous_x.continuousAt (gt_mem_nhds hz),
    continuous_sp.continuousAt.eventually he] with y hy he
  exact ⟨he.1, hy, (congrArg (polar (y 0) (x y)) he.2).trans (polar_repr y)⟩

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff
