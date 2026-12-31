module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Params

/-!
# Target for the disk of invariants

The nominal index here agrees with `Ep.root` in Second after the trial choices.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

variable [Trial]

/-- Integer part of J; s will be close to J + 1/2. -/
def root : ℕ := ⌊J⌋₊

namespace Cycle

/-- Nominal log frequency decay rate. -/
def k : ℝ := J⁻¹

/-- Radius for varying ray invariants. -/
def delta := alpha ^ 6 * k ^ 2

/-- Center of our target box: entries κ (minus log frequency rate),
b₀ and b₁ (angular expansion rates) and ω (spin rate). -/
def center : X 4 :=
  ![k, alpha * k * (1 - alpha ^ 2 / 4), alpha * k * (1 + alpha ^ 2 / 4), 0]

/-- Rate vector to hit (approximately), for each parameter in the cube. -/
def target (u : X 4) := center + delta • u

theorem k_pos : 0 < k := inv_pos.mpr J_pos

theorem delta_pos : 0 < delta := by
  have hk := k_pos
  unfold delta alpha
  positivity

end Cycle

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
