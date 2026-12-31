module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.StripAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Sends

/-! Closure of the K stripping calculus. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter Topology
open Thin Desk
open scoped Classical
set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue} [Kit V]

theorem stripLaw (special : File V → Prop)
    (initial : ∀ F, special F → F.A.Total ∧ F.q.Separates) :
    StripLaw V special := by
  refine ⟨fun g ↦ (g.smooth initial).edged, fun s gs ↦ ?_⟩
  have sm := fun i ↦ (gs i).smooth initial
  exact ⟨s.deficit_le sm, s.phi_nil sm, fun _ {_ _ _} g ↦ s.passes sm g, fun P h ↦ P.alignment h sm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
