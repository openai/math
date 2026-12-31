module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunAtom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.FourthTameDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.CalcSymTransition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

/-!
# Seam collar cutoff estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region

set_option autoImplicit false
public section

open Filter Topology
open Ep (K)

variable [Epoch] (R : Region)

section
variable [Cur] {s : ℝ} {x : X 4}

private theorem width_pos : 0 < R.h := Real.rpow_pos_of_pos K.pos _

theorem smooth_cut (s : ℝ) : COn ⊤ (R.cut s) Set.univ :=
  fun x _ => Real.smoothTransition.contDiffAt.comp x (by fun_prop)

theorem cut_zero (hx : x 0 ≤ s) : R.cut s x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) R.width_pos.le)

theorem cut_one (hx : s + R.h ≤ x 0) : R.cut s x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div R.width_pos).mpr (by linarith))

theorem cut_left (hx : x 0 < s) : R.cut s =ᶠ[𝓝 x] 0 := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact R.cut_zero hy.le

theorem cut_right (hx : s + R.h < x 0) : R.cut s =ᶠ[𝓝 x] 1 := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact R.cut_one hy.le

end

open Gauge

theorem tame_cut (s : ℋ ℝ) (x : ℋ (X 4)) : K.Tame x R.mesh 0 (R.cut s) := by
  refine ⟨Ev.all (R.smooth_cut _ _ trivial), ?_⟩
  simp only [Real.rpow_zero]
  apply Drift.smoothTransition
  have he [Cur] : R.h = (K.val ^ R.mesh)⁻¹ := Real.rpow_neg K.pos.le _
  simp only [he, div_eq_inv_mul, inv_inv, mul_sub]
  refine Drift.sub (Drift.of_linear
    (K.val ^ R.mesh • (ContinuousLinearMap.proj 0 : X 4 →L[ℝ] ℝ)) ?_) (.const _)
  intro i
  change K.g.Dom (K.val ^ R.mesh * axis (X 4) i 0) (1 * _)
  simpa only [mul_one, one_mul] using!
    (show K.g.Dom (K.val ^ R.mesh) (K.val ^ R.mesh) from Dom.refl).mul
      (Dom.const (axis (X 4) i 0))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region
