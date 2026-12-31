module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.Plugin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochParams
import Mathlib.Tactic.Linarith

/-!
# Price integration for timeline parameters

Adds handling of `Ep.α`, `Ep.d0`, and `Ep.W` to the lexicographic plugin.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder

open scoped Plugin

open Epoch Ep

theorem huge [Epoch] [Ladder] (i : ℕ) : 1000000000000000000 < big i := by
  have h : 1000000000000000000 ≤ margin := by decide
  have h' : (1000000000000000000 : ℝ) ≤ margin := by exact_mod_cast h
  exact lt_of_le_of_lt h' (large i)

@[ladder_tag]
theorem tag_alpha [Epoch] [Ladder] :
    Tag (down alpha_stage) 1000000000000 1000000000001 1 1 α := by
  rw [α]
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [eval_down, tiny, ← div_eq_mul_inv, ← div_eq_mul_inv]
    have h := big_pos alpha_stage
    apply (div_le_div_iff₀ h (add_pos h (by norm_num))).mpr
    norm_num
    linarith only [huge alpha_stage]
  · rw [eval_down, tiny, Nat.cast_one, one_mul, one_mul]
    rw [← one_div, ← one_div (big _)]
    exact one_div_le_one_div_of_le (big_pos _) (le_add_of_nonneg_right (by norm_num))

@[ladder_tag]
theorem tag_d0 [Epoch] [Ladder] :
    Tag (up 5000000) 10000 1 10000 1 d0 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩ <;>
    rw [eval_up, big, d0, Nat.cast_mul, Nat.cast_one, one_mul]

@[ladder_tag]
theorem tag_W [Epoch] [Ladder] :
    Tag (up 6000000) 100 1 100 1 W := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩ <;>
    rw [eval_up, big, W, Nat.cast_mul, Nat.cast_one, one_mul]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder
