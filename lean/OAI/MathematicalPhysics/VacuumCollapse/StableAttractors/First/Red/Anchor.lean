module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Config
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Bridge.RecipeRaw

-- internal

/-!
# Reduction recipe

Definitions of B and its symbol hidden here; see `RecipeRaw`
for the construction following [V] C1.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Anchor

set_option autoImplicit false

/-- Global divergence right inverse of order −1 preserving cap support
and having purely imaginary principal symbol on a strictly inner cap.
It scales naturally if one scales the metric parameter. -/
def B : Anchor → Vec → Met := /-impl-/
  fun a => Bridge.spread a Bridge.east

@[expose] def ref (a : Anchor) : Ref := ⟨a.g, a.B⟩

/-- Left symbol modulo a smoothing remainder. Slots i j l mean Vec input l
to stress output i j. See `BankAPI` for bounds. -/
def symbol : Anchor → Fin 4 → Fin 4 → Fin 4 → X 4 × X 4 → ℂ := /-impl-/
  fun a i j l => Bridge.mark (Bridge.entry a i j l)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Anchor
