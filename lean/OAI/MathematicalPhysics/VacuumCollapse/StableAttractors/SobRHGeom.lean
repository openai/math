module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomain

/-!
# Uniform bounded geometry predicate for Sobolev domains
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quantitative geometry of a bounded Lipschitz domain. -/
structure HGeom (s : Set E) (L : ℝ) : Prop where
  one_le : 1 ≤ L
  small : ∀ x ∈ s, ‖x‖ ≤ L
  cones : CommonCones {s} L⁻¹

/-- Rescale domain to unit size. -/
def hScaled (s : Set E) (L : ℝ) : Set E := (fun x => L • x) ⁻¹' s

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
