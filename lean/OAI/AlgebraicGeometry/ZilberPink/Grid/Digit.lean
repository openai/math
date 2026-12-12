module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Alphabet

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

/-- We use the radix two throughout the grid and transport arguments. -/
abbrev gridRadix : Digit := ⟨2, Nat.prime_two⟩

attribute [scoped instance] gridRadix

end OAI.AlgebraicGeometry.ZilberPink.Grid
