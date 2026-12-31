module

public import OAI.RingTheory.Langlands.LogDefs
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Logarithm on p-adic units
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen

open RingTheory.Langlands

variable {p : ℕ} [Fact p.Prime]

/-- Logarithm of a `ℤ_[p]`-unit via the logarithmic series. -/
def unitLog (x : ℤ_[p]ˣ) : ℚ_[p] :=
  pLog ((x.val : ℚ_[p]) ^ (p - 1)) / ((p - 1 : ℕ) : ℚ_[p])

end OAI.ArithmeticGeometry.Langlands.Sen
