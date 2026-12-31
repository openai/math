module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.RawAPI

/-!
# Stage spectra

Choose one good assembly model per stage, using the assembly theorem.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

variable [RawLaw] [Assembly.Theorem] [Nontrivial N] [Finite L] [∀ n, Finite (Ls n)]

/-- Assembled model for the stage. -/
@[no_expose] def Stage.model (D : Stage p N κ) : Assembly.Model D.rawData :=
  (Assembly.Theorem.model D.rawData).choose

instance (D : Stage p N κ) : D.model.Good :=
  (Assembly.Theorem.model D.rawData).choose_spec

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
