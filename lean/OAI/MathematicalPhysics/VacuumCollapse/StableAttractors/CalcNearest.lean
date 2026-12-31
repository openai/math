module

public import Mathlib.Analysis.Normed.Group.Defs

/-!
# Inversion via nearest preimages

Specialized to normed groups. Even when the map needn't be globally
injective, a nearest preimage to a center can be unique in a neighborhood
situation.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {E F : Type} [NormedAddCommGroup E]

/-- A nearest preimage, if available. -/
def localInv (f : E → F) (x : E) (y : F) : E :=
  Classical.epsilon (fun z => f z = y ∧ ∀ w, f w = y → dist z x ≤ dist w x)

theorem localInv_eq {f : E → F} {x z : E} {y : F} (hz : f z = y)
    (hu : ∀ w, f w = y → dist w x ≤ dist z x → w = z) :
    localInv f x y = z := by
  have h (w) (hw : f w = y) : dist z x ≤ dist w x := by
    rcases le_total (dist z x) (dist w x) with h|h
    · exact h
    · rw [hu w hw h]
  have he : f (localInv f x y) = y ∧ ∀ w, f w = y → dist (localInv f x y) x ≤ dist w x :=
    Classical.epsilon_spec (p := fun z => f z = y ∧ ∀ w, f w = y → dist z x ≤ dist w x) ⟨z, hz, h⟩
  exact hu _ he.1 (he.2 z hz)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
