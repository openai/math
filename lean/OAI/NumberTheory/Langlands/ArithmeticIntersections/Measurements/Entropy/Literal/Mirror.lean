module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.View

/-!
# Raster reflections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


variable {L M : Type} [Finite L] [Finite M]

/-- Raster reflection up to axial translation.

Think of `Q` as a successful trial, with depth increased enough
to survive displacement `d`. Reflection ensures we can afford
the translated purchase there too. -/
def Mirrors (s : Raster V L) (t : Raster V M) (f : M → L) : Prop :=
  ∀ Q : ℝ → Pad V L → Prop, (∀ d, ∀ᶠ σ in through, Q d (s σ)) →
    ∀ᶠ σ in through, ∃ d u, Q d u ∧ (u.pull f).vert d ≤ t σ

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
