module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondRoot
import Mathlib.Tactic.Linarith

/-! Adds price tags for root and srcDepth. -/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder

open scoped Plugin

open Epoch Ep

theorem root_bounds [Epoch] :
    (4 : ℝ) * J ≤ 5 * root + 5 ∧ (5 : ℝ) * root ≤ 4 * J + 5 := by
  have h : 4 * J ≤ 5 * root + 5 ∧ 5 * root ≤ 4 * J + 5 := by
    unfold root
    omega
  exact_mod_cast h

/-- Lo/hi factors if close to root. -/
theorem nearTag [Epoch] [Ladder] (x : ℝ) (h : root - (2 : ℝ) ≤ x ∧ x ≤ root + 2) :
    Tag (up J_stage) 799999999999 1000000000000 800000000001 1000000000000 x := by
  have hJ : 1000000000000000000 < (J : ℝ) := huge J_stage
  have he : eval (up J_stage) = J := eval_up J_stage
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩ <;>
    rw [he] <;> norm_num <;>
    linarith only [root_bounds, h, hJ]

@[ladder_tag]
theorem tag_root [Epoch] [Ladder] :
    Tag (up J_stage) 799999999999 1000000000000 800000000001 1000000000000 root :=
  nearTag root (by constructor <;> linarith only)

@[ladder_tag]
theorem tag_srcDepth [Epoch] [Ladder] :
    Tag (.cons J_stage 1 0 (down 16500000)) 999999999999 1000000000000 1 1 srcDepth := by
  have he : eval (.cons J_stage 1 0 (down 16500000)) = (J : ℝ) * tiny 16500000 := by
    rw [eval_cons, pow_one, pow_zero, div_one, eval_down]
    rfl
  have hh : Head (.cons J_stage 1 0 (down 16500000)) :=
    .good _ 0 1 _ rfl (.cons _ _ _ 0 _ rfl .nil)
  have h : 1000000000000 < (J : ℝ) * tiny 16500000 := by
    rw [← he]
    refine lt_of_le_of_lt ?_ hh.lower
    have a : 1000000000000 ≤ margin := by decide
    exact_mod_cast a
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · have h' : (J : ℝ) * tiny 16500000 < srcDepth + 1 := Nat.lt_floor_add_one _
    rw [he]
    norm_num
    linarith only [h, h']
  · rw [he, Nat.cast_one, one_mul, one_mul]
    exact Nat.floor_le (le_trans (by norm_num) h.le)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder
