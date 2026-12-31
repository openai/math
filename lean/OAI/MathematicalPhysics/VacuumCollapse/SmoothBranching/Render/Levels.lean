module

public import Mathlib.Algebra.Order.Ring.Nat

/-!
# Derivative levels for rendering

Low levels in the uniformly local Sobolev argument are already high
absolute constants. As in Zb, all regularity assertions here are
finite. This file fixes a few levels used for coordination across
results; there is no optimization of losses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

public section
noncomputable section

-- Keep the large levels symbolic, e.g. to avoid a huge reduction of an
-- iterated derivative.

private opaque holdAux (n : ℕ) : {m : ℕ // m = n} := ⟨n, rfl⟩
private def hold (n : ℕ) := (holdAux n).val
private theorem hold_eq (n : ℕ) : hold n = n := (holdAux n).property

/-- Base Sobolev level in the nonlinear iteration. -/
def baseLevel : ℕ := hold 1000000000

/-- Level for the intrinsic linearized solvability condition. -/
def densityLevel : ℕ := hold (baseLevel + 1000)

/-- Baseline regularity for regular stations. -/
def coreLevel : ℕ := hold (5 * baseLevel)

/-- Loss allowed when using a retraction with `d` parameters of differencing. -/
def loss (d : ℕ) : ℕ := hold (1000000 * (d+1)^2)

/-- Gentleness budget when gas is used. -/
def gasBudget (k : ℕ) : ℕ := hold (1000000 * (k+100)^3)

theorem baseLevel_eq : baseLevel = 1000000000 := hold_eq _
theorem densityLevel_eq : densityLevel = baseLevel + 1000 := hold_eq _
theorem coreLevel_eq : coreLevel = 5 * baseLevel := hold_eq _
theorem loss_eq (d : ℕ) : loss d = 1000000 * (d+1)^2 := hold_eq _

theorem gasBudget_eq (k : ℕ) : gasBudget k = 1000000 * (k+100)^3 := hold_eq _

theorem loss_mono {d e : ℕ} (h : d ≤ e) : loss d ≤ loss e := by
  rw [loss_eq, loss_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _)

theorem min_loss (d : ℕ) : 1000000 ≤ loss d :=
  calc
    _ = loss 0 := by simp [loss_eq]
    _ ≤ _ := loss_mono (Nat.zero_le _)

theorem gasBudget_mono {k j : ℕ} (h : k ≤ j) : gasBudget k ≤ gasBudget j := by
  rw [gasBudget_eq, gasBudget_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _)

theorem le_gasBudget (k : ℕ) : k ≤ gasBudget k := by
  have : k + 100 ≤ (k+100)^3 := by
    exact Nat.le_self_pow (by decide) _
  rw [gasBudget_eq]
  omega

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
