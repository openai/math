module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic

/-!
# Unified local Sobolev or smooth regularity
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section

open Filter Topology

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `H^J` locally near the point; at `J = ⊤`, smooth on a neighborhood. -/
def HLAt (J : ℕ∞) (f : X d → E) (x : X d) : Prop :=
  match J with
  | (j : ℕ) => HAt j f x
  | ⊤ => ∀ᶠ y in 𝓝 x, CAt ⊤ f y

variable {j : ℕ} {f : X d → E} {x : X d}

theorem hlAt_coe : HLAt j f x ↔ HAt j f x := Iff.rfl

theorem hlAt_top : HLAt ⊤ f x ↔ ∀ᶠ y in 𝓝 x, CAt ⊤ f y := Iff.rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
