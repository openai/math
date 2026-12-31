module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan

/-!
# Microlocal flatness
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan

set_option autoImplicit false

@[expose] public section

/-- Jet rapidly decreasing in `L` at the point sequence.

This is a pointwise complement-of-essential-support condition. In the presence of
global symbol bounds (with at most polynomial amplitude relative to `L`), composition is
local for this condition. -/
def Flat {d : ℕ} (P : Plan d)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℋ (Symb d E)) (z : ℋ (X d × X d)) : Prop :=
  ∀ m : ℝ, P.g.Sym ⊤ a z (P.cap z.2) (P.L z.2 ^ m)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Plan
