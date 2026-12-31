module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCur

/-!
# Countable intersections of internal predicates

Definition only. For the logic, including countable compactness
(`Sat.compact`) and internal selection (`Sat.selector`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- The predicate is countably internally definable (an intersection of
countably many internal predicates). -/
def Sat {X : ℋ (Type*)} (P : (ℋ X) → Prop) : Prop :=
  ∃ F : ℕ → ℋ (X → Prop), ∀ x : ℋ X, P x ↔ ∀ n, Ev (F n x)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
