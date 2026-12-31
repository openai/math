module

public import OAI.NumberTheory.Langlands.AG.QC.Pow
public import OAI.NumberTheory.Langlands.AG.QC.BaseChange

/-!
# Base change of lines
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Line

variable {k l m : Type} [CommRing k] [CommRing l] [CommRing m]
  (σ : k →+* l) (τ : l →+* m) {X Y : Space k}

/-- Base change of a line. -/
def baseChange (L : Line X) : Line (X.baseChange σ) :=
  ⟨(QC.baseChange σ).obj L.sheaf, fun _ x => L.isLine x⟩

variable (L M : Line X)

lemma baseChange_sheaf : (L.baseChange σ).sheaf = (QC.baseChange σ).obj L.sheaf := rfl

lemma baseChange_one : (one X).baseChange σ = one _ := rfl

lemma baseChange_mul :
    (L.mul M).baseChange σ = (L.baseChange σ).mul (M.baseChange σ) := rfl

lemma baseChange_dual : L.dual.baseChange σ = (L.baseChange σ).dual := rfl

lemma baseChange_pow (n : ℤ) : (L.pow n).baseChange σ = (L.baseChange σ).pow n := rfl

lemma baseChange_id : L.baseChange (.id k) = L := rfl

lemma baseChange_comp : L.baseChange (τ.comp σ) = (L.baseChange σ).baseChange τ := rfl

lemma baseChange_pull (f : Y ⟶ X) :
    (L.pull f).baseChange σ = (L.baseChange σ).pull (f.baseChange σ) := rfl

end QC.Line
end OAI.NumberTheory.Langlands.AG
