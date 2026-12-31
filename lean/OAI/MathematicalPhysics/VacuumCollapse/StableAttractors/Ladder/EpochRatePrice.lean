module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRate
import Mathlib.Tactic.Linarith

/-! Adds price tags for κ and s. -/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder

open scoped Plugin

open Epoch Ep

@[ladder_tag]
theorem tag_s [Epoch] [Ladder] :
    Tag (up J_stage) 799999999999 1000000000000 800000000001 1000000000000 s :=
  nearTag s (by constructor <;> linarith only [abs_lt.mp s_close])

@[ladder_tag]
theorem tag_κ [Epoch] [Ladder] :
    Tag (down J_stage) 1000000000000 800000000001 1000000000000 799999999999 κ := by
  have h : root - (2 : ℝ) ≤ κ⁻¹ ∧ κ⁻¹ ≤ root + 2 := by
    have hs := abs_lt.mp s_close
    rw [s, one_div κ] at hs
    constructor <;> linarith only [hs]
  have hm : Mix 0 1 (up J_stage) .nil (down J_stage) :=
    Mix.left 0 1 J_stage 1 0 0 1 .nil .nil .nil rfl (Mix.nil ..)
  simpa only [inv_inv] using (nearTag _ h).inv hm

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder
