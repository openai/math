module

public import OAI.NumberTheory.Langlands.BlochKato.TP.J
public import OAI.NumberTheory.Langlands.BlochKato.TP.Coef

/-!
# The gauge alphabet
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

/-- Paired digit. -/
abbrev Coef.pair (m : ℕ) [NeZero m] : Coef := Coef.of (J m)

end OAI.NumberTheory.Langlands.BlochKato.TP
