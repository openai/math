module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.Calculus.LogDeriv

/-!
# The completing factor

Parameters are the plus and minus dimensions `p`, `q` and log conductor `c`.
`archLD` is the explicit expression for its logarithmic derivative in the strip.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Complex

def arch (p q : ℕ) (c : ℝ) (s : ℂ) : ℂ :=
  exp (s * c / 2) * Gammaℝ s ^ p * Gammaℝ (s+1) ^ q

def archLD (p q : ℕ) (c : ℝ) (s : ℂ) : ℂ :=
  c / 2 + p * logDeriv Gammaℝ s + q * logDeriv Gammaℝ (s+1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
