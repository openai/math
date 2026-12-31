module

public import OAI.NumberTheory.Langlands.AddCharacter
public import OAI.NumberTheory.Langlands.LocalFieldIntegers

/-!
# Conductor of a nonarchimedean additive character

Our convention has the character trivial on π^{-n} O for conductor n.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AddCharacter

open scoped NNReal

/-- Conductor exponent. -/
def conductor {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (ψ : AddCharacter K) : ℤ :=
  sSup {n | ∀ x : K, modulus K x ≤ (resCard K : ℝ≥0) ^ n → ψ x = 1}

end OAI.NumberTheory.Langlands.AddCharacter
end
