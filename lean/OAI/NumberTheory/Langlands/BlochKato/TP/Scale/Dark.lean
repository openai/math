module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Coef.Peg
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Params

/-!
# The pulse alphabet for the scale gauge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

/-- Paired digit at the auxiliary modulus. -/
abbrev dark (n : ℕ) := Coef.pair (mg n)

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
