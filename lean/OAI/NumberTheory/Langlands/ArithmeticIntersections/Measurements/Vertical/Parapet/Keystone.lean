module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.EngineClosure
import OAI.NumberTheory.Langlands.Bose.NuClosure

/-!
K+ Y and X setup, including an explicit simultaneous discharge.
See the YX results dossier.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Nontrivial N] [Finite L] [∀ i, Finite (Ls i)]

/-- World valuation and spectral model are available for every choice
of stage. Use the dossier with the returned instances `Engine`,
`SlabAPI` and `Good`. -/
theorem setup (D : Stage p N κ) :
    ∃ _e : Engine, Bose.SlabAPI ∧ ∃ M : Model D.rawData, M.Good := by
  have := engine
  exact ⟨engine, Bose.slabAPI, Theorem.model D.rawData⟩

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
