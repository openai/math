module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochParams
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Foundry.Anchor

-- internal

/-!
# Clock period for installation

Chosen after the interval and challenge through the installation data;
the implementation is intentionally hidden so other clocks can depend
on it without importing station definitions.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

/-- Installed station period. -/
public def Δ [Epoch] : ℝ := /-impl-/
  max 1 Foundry.anchor.s.L

public theorem one_le_Δ [Epoch] : 1 ≤ Δ := /-impl-/
  le_max_left _ _

public theorem Δ_pos [Epoch] : 0 < Δ :=
  zero_lt_one.trans_le one_le_Δ

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
