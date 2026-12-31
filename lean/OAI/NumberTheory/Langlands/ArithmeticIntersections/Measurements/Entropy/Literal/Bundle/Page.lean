module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Certified
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Basic

/-!
# The page holds the port symbol
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


/-- Centered about the port, the port code is held at zero. -/
lemma Bundle.page_axis (u : Bundle V) (ρ) (σ) :
    axis u.port.code 0 ≤ u.page ρ σ := by
  have t := (u.port.axis_le u.axial (σ ∘ ρ)).trans (Quiver.le_board _ u.mem _)
  have j := Pad.vert_mono t (-u.port.y (σ ∘ ρ))
  rw [vert_axis, add_neg_cancel] at j
  exact j

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
