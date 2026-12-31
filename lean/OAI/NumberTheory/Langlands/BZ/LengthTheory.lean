module

public import OAI.NumberTheory.Langlands.BZ.BasicTheory

/-!
# Finite length preservation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

class LengthTheory (K : Type) [NontriviallyNormedField K] : Prop
    extends BasicTheory K where
  finiteLength_jacquet [LocalFld K] [IsUltrametricDist K] {n : ℕ}
      (a b : ℕ) (h : a + b = n) {π : SmRep (MGL n K)} (hπ : π.FiniteLength) :
    (jacquet a b h π).FiniteLength
  finiteLength_ind [LocalFld K] [IsUltrametricDist K] {n a b : ℕ}
      (h : a + b = n) {σ : SmRep (MGL a K × MGL b K)} (hσ : σ.FiniteLength) :
    (ind a b h σ).FiniteLength
  finiteLength_prodAt [LocalFld K] [IsUltrametricDist K] {n a b : ℕ}
      (h : a + b = n) {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
      (hπ : π.FiniteLength) (hτ : τ.FiniteLength) :
    (prodAt h π τ).FiniteLength
  finiteLength_induce [LocalFld K] [IsUltrametricDist K] (l : List (Irr K)) :
    (induce l).FiniteLength

abbrev AllLengthTheory : Prop := ∀ (K : Type) [NontriviallyNormedField K], LengthTheory K

export LengthTheory (
  finiteLength_jacquet
  finiteLength_ind
  finiteLength_prodAt
  finiteLength_induce)

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] [LengthTheory K]

lemma finiteLength_prod {a b : ℕ} {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
    (hπ : π.FiniteLength) (hτ : τ.FiniteLength) :
    (prod π τ).FiniteLength :=
  finiteLength_prodAt rfl hπ hτ

end OAI.NumberTheory.Langlands.BZ
