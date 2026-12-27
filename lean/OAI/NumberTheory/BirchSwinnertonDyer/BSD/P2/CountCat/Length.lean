module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Proof.Length

/-! Length and completeness of the counting category. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat CategoryTheory

namespace BSD.P2.CountCat
variable (σ : Count.Scale)

theorem length_laws :
    ∃ _l : Length (CountCat σ), Length.Complete (CountCat σ) ∧
    ∀ X : CountCat σ, len X = X.weight.toReal := by
  exact Proof.length_laws σ

instance : Length (CountCat σ) := (length_laws σ).choose
instance : Length.Complete (CountCat σ) := (length_laws σ).choose_spec.1

theorem len_eq (X : CountCat σ) : len X = X.weight.toReal :=
  (length_laws σ).choose_spec.2 X

end BSD.P2.CountCat

end OAI.NumberTheory.BirchSwinnertonDyer
