module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.Daybreak

/-!
# Local service
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications
open Emission

variable {F : Type} [Field F] [NumberField F]

/-- Actual service at a single prime (chosen local embedding). -/
structure Service (g : FieldSetup F) (L : Ac.{0}) [Tensor L] (p : Nat.Primes) where
  scope : g.Scope p
  script : Script
  film : Rush.Film scope L script
  dials : ∀ w, (film.year w).Buttons

end OAI.NumberTheory.Langlands.ArithmeticShtukas
