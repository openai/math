module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMargin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthMacroParams
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonScales
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds

/-!
# Elementary macro margins
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

open Ep (K)

namespace Region
variable [Epoch] (R : Region)

private theorem tiny_small (i : ℕ) : Epoch.tiny i ≤ 1 :=
  inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Epoch.num_pos i))

theorem base_pos : 0 < R.base :=
  mul_pos Ep.a_pos (by cases R <;> exact Epoch.tiny_pos _)

theorem base_le : R.base ≤ Ep.a :=
  mul_le_of_le_one_right Ep.a_pos.le (by cases R <;> exact tiny_small _)

theorem mesh_pos : 0 < R.mesh := div_pos R.base_pos (by norm_num)

theorem soft_pos : 0 < R.soft := div_pos R.mesh_pos (by norm_num)

namespace safeAt

variable [Cur] {R} {δ δ' : ℝ} {x y : X 4}

theorem mono (h : R.safeAt δ x) (hle : δ' ≤ δ) : R.safeAt δ' x :=
  (Metric.closedBall_subset_closedBall hle).trans h

theorem shift (h : R.safeAt δ x) (hy : δ' + dist y x ≤ δ) : R.safeAt δ' y :=
  (Metric.closedBall_subset_closedBall' hy).trans h

theorem mem (h : R.safeAt δ x) (hp : 0 ≤ δ) : x ∈ R.safe :=
  h (Metric.mem_closedBall_self hp)

end safeAt
end Region

namespace Fourth

variable [Epoch]

theorem shutter_pos [Cur] : 0 < Ep.shutter := Real.rpow_pos_of_pos Ep.H.pos _

theorem shutter_mag : K.Mag (-(Ep.a * Ep.dr)) Ep.shutter := by
  rw [← mul_neg]
  refine (K.pow_mag _).congr (Ev.all ?_)
  exact Real.rpow_mul K.pos.le _ _

theorem toll_pos : 0 < Ep.a * Ep.dr := mul_pos Ep.a_pos (Epoch.tiny_pos _)

omit [Epoch]
namespace Margin
variable {δ : ℋ ℝ}

theorem pos (h : Margin δ) : Ev (0 < δ) := h.1.mono And.left

theorem mag (h : Margin δ) : K.Mag 0 δ := by
  refine ⟨.of_le ?_, h.2⟩
  evt [h.1] with h
  rw [Real.norm_of_nonneg h.left.le, Real.rpow_zero]
  exact h.right

theorem inv (h : Margin δ) : K.Bd 0 δ⁻¹ := by
  simpa only [neg_zero] using h.2.inv

theorem mul (h : Margin δ) {c : ℝ} (hc : 0 < c) (hle : c ≤ 1) : Margin (c * δ) := by
  constructor
  · evt [h.1] with h
    exact ⟨mul_pos hc h.left, (mul_le_of_le_one_left h.left.le hle).trans h.right⟩
  · simpa only [add_zero] using ((K.const_mag hc.ne').mul h.mag).lo

end Margin
end Fourth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
