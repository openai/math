module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPrices
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryPeriod

/-!
# Epoch clock and batching

An integer epoch is a discrete time step (not the same as the choice context
`[Epoch]`). Batch: `B` consecutive epochs; `B` is chosen to target the
macro-delay `DB`. (The max with 1 is harmless; `ClockAPI` proves `B_eq`.)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

variable [Epoch]

/-- Epoch → time. -/
def mark (i : ℤ) : ℝ := i * Δ

/-- Epoch → macrotime. -/
def delay : ℋ (ℤ → ℝ) := fun i => mark i / Real.log K.val

/-- Epochs per batch. -/
def B : ℋ ℤ := max 1 ⌈DB * Real.log K.val / Δ⌉

/-- Period. -/
def T : ℋ ℝ := mark B

@[simp] theorem mark_zero : mark 0 = 0 := by simp [mark]
@[simp] theorem mark_add (i j : ℤ) : mark (i + j) = mark i + mark j := by simp [mark, add_mul]
@[simp] theorem mark_sub (i j : ℤ) : mark (i - j) = mark i - mark j := by simp [mark, sub_mul]
@[simp] theorem mark_neg (i : ℤ) : mark (-i) = -mark i := by simp [mark]

theorem B_pos [Cur] : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
theorem T_pos [Cur] : 0 < T := mul_pos (Int.cast_pos.mpr B_pos) Δ_pos

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
