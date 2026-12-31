module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Club
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Focus
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Venue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.FocusClose
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.EngineClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ResidentClosure

/-!
Simultaneous setup for the Narrow theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Assembly

/-- Models, upgrades and label detection in all Narrow families.
This packages what follows from narrow results with their
API inputs supplied. For use as part of a larger application
one can instead take an already chosen VerticalSystem having
VenueAPI and ResidentAPI, and use `sound`, `club`, `focus`, etc. -/
theorem setup :
    ∃ s : VerticalSystem, @VerticalSystem.Law s ∧
      ∀ {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
        [Nontrivial N] [Finite L] [∀ i, Finite (Ls i)] (A : Family p N κ),
        ∃ _law : Sound A, Club A ∧ Focus A ∧ ∃ M : Model A.data, M.Good := by
  have := engine
  obtain ⟨s, law, _, _, r, v⟩ := exists_residentSystem
  refine ⟨s, law, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ A
  have := sound A
  exact ⟨this, club A, focus A, Theorem.model A.data⟩

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
