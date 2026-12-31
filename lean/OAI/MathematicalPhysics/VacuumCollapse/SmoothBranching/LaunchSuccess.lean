module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchStrong

/-!
# Joint open conclusions

We state both topologies at once. In particular among the examples
in the strong topology are ones at rest, and examples in a neighborhood
of boosts at a common mass. See Launch.Strong for coordinates.
The extras can express further assertions about the data in either set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Filter Topology

def Success (conclusion : Bool → DevPred)
    (extras : Set Data → Set (ℝ × V 3 × Data) → Prop) : Prop :=
  ∃ j₀ : ℕ, ∀ j ≥ j₀,
    ∃ u v m, WideOpen j u ∧ StrongOpen j v ∧
      (∀ᶠ b in 𝓝 0, ∃ d, (m, b, d) ∈ v) ∧
      (∀ m' b d, (m', b, d) ∈ v → d ∈ u) ∧
      (∀ d ∈ u, HasDev (conclusion false) d) ∧
      (∀ m' b d, (m', b, d) ∈ v → HasDev (conclusion true) d) ∧
      extras u v

/-- The launch reference has static end, with the designated rest mass. -/
class RestTail [LaunchBase] [RestMass] : Prop where
  pos : 0 < RestMass.μ
  tail : ∃ R, LaunchBase.ref.StaticEnd RestMass.μ R

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
