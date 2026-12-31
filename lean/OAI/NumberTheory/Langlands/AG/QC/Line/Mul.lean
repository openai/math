module

public import OAI.NumberTheory.Langlands.AG.QC.Line.Basic
public import OAI.NumberTheory.Langlands.AG.BundTensor

/-!
# Tensor product of lines
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC.Line

variable {k : Type} [CommRing k] {X Y : Space k}

/-- Unit line. -/
@[instance_reducible] def one (X : Space k) : Line X :=
  ⟨unit X, unit_isLine X⟩

/-- Tensor product. -/
@[instance_reducible] def mul (L M : Line X) : Line X :=
  ⟨L.sheaf.tensor M.sheaf, L.isLine.tensor M.isLine⟩

/-- Dual line. -/
@[instance_reducible] def dual (L : Line X) : Line X :=
  ⟨QC.dual L.bund, HasRank.dual (E := L.bund) L.isLine⟩

@[simp] lemma one_sheaf : (one X).sheaf = unit X := rfl

@[simp] lemma mul_sheaf (L M : Line X) :
    (L.mul M).sheaf = L.sheaf.tensor M.sheaf := rfl

@[simp] lemma dual_sheaf (L : Line X) :
    L.dual.sheaf = QC.dual L.bund := rfl

lemma pull_one (f : Y ⟶ X) : (one X).pull f = one Y := rfl

lemma pull_mul (f : Y ⟶ X) (L M : Line X) :
    (L.mul M).pull f = (L.pull f).mul (M.pull f) := rfl

lemma pull_dual (f : Y ⟶ X) (L : Line X) :
    L.dual.pull f = (L.pull f).dual := rfl

end QC.Line
end OAI.NumberTheory.Langlands.AG
