module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochBasic
import Mathlib.Data.Fintype.Order

/-!
# Lexicographic gaps

Monomials in a finite range of degrees and coefficients can be compared
lexicographically just using the explicit gaps in `Ladder`. Used to prove
parameter inequalities at a fixed epoch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

open Epoch

namespace Ladder

/-- Comparison margin. -/
@[expose] def margin : ℕ := (2 ^ 64) ^ 128

/-- Degree budget. -/
@[expose] def limit : ℕ := 1000000

end Ladder

/-- Sufficient separation to use lexicographic comparison (price tactic). -/
class Ladder [Epoch] : Prop where
  gap (i : ℕ) :
    ∃ r : ℝ, 1 ≤ r ∧ (∀ j, j < i → big j ≤ r) ∧
      Ladder.margin * r ^ Ladder.limit < big i

private theorem radius (i : ℕ) (p : Past i) :
    ∃ r : ℝ, 1 ≤ r ∧ (∀ j (h : j < i), (((p j h).1.1 + 1 : ℕ) : ℝ) ≤ r) := by
  let f (j : Fin i) : ℝ := ((p j j.isLt).1.1 + 1 : ℕ)
  obtain ⟨r, hr⟩ := Finite.bddAbove_range f
  exact ⟨max 1 r, le_max_left .., fun j h =>
    (show f ⟨j, h⟩ ≤ r from hr ⟨_, rfl⟩).trans (le_max_right ..)⟩

theorem ladder_by_schedule : BySchedule Ladder := by
  let s : Schedule := fun i p => (⌈Ladder.margin * (radius i p).choose ^ Ladder.limit⌉₊, ∅)
  refine ⟨s, fun e he => ⟨fun i => ?_⟩⟩
  have h := (radius i (past i)).choose_spec
  exact ⟨_, h.1, h.2, lt_of_le_of_lt (Nat.le_ceil _)
    (Nat.cast_lt.mpr (Nat.lt_succ_of_le (he i).1))⟩

theorem Ladder.large [Epoch] [Ladder] (i : ℕ) : margin < big i := by
  obtain ⟨r, hr, -, h⟩ := gap i
  exact lt_of_le_of_lt
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hr)) h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
