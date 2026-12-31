module

public import OAI.NumberTheory.Langlands.QpBar
public import OAI.NumberTheory.Langlands.ScalarRestrict

/-!
# Single-field model
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

variable {p : ℕ} [Fact p.Prime]

/-- The p-adic representation comes from restricting scalars
on one finite coefficient model of the given representation. -/
def Model (V : FRep (QpBar p) (AbsGal ℚ)) (X : FRep ℚ_[p] (AbsGal ℚ)) (f : ℕ) : Prop :=
  ∃ (E : IntermediateField ℚ_[p] (QpBar p)) (_ : FiniteDimensional ℚ_[p] E)
    (W : FRep E (AbsGal ℚ)),
    Module.finrank ℚ_[p] E = f ∧
    (W.restrictScalars ℚ_[p]).Iso X ∧
    (W.baseChange (QpBar p)).Iso V
