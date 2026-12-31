module

public import OAI.NumberTheory.Langlands.AG.QC.Tensor
public import OAI.NumberTheory.Langlands.AG.QC.HomObj
import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic
import OAI.NumberTheory.Langlands.HasRankLinearMap
import OAI.NumberTheory.Langlands.FiniteProjective.LinearMap

/-!
# Tensors of bundles
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y : Space k}

namespace QC

variable {M N : QC X} {m n : ℕ}

lemma unit_isLine (X : Space k) : (unit X).IsLine :=
  fun A _ => HasRank.self A

lemma IsBundle.tensor (h : M.IsBundle) (h' : N.IsBundle) : (M.tensor N).IsBundle :=
  fun _ x => (h x).tensor (h' x)

lemma HasRank.tensor (h : M.HasRank m) (h' : N.HasRank n) :
    (M.tensor N).HasRank (m * n) :=
  fun _ x => (h x).tensor (h' x)

lemma IsBundle.homObj (E : Bund X) (h : N.IsBundle) : (homObj E N).IsBundle :=
  fun _ x => (E.property x).linearMap (h x)

lemma HasRank.homObj {E : Bund X} (h : E.obj.HasRank m) (h' : N.HasRank n) :
    (homObj E N).HasRank (m * n) :=
  fun _ x => (h x).linearMap (h' x)

lemma dual_isBundle (E : Bund X) : (dual E).IsBundle :=
  fun _ x => (E.property x).dual

lemma HasRank.dual {E : Bund X} (h : E.obj.HasRank n) : (dual E).HasRank n :=
  fun _ x => (h x).dual

end QC

namespace Bund

/-- Unit bundle. -/
@[instance_reducible]
def unit (X : Space k) : Bund X :=
  ⟨QC.unit X, (QC.unit_isLine X).isBundle⟩

/-- Tensor product of bundles. -/
@[instance_reducible]
def tensor (E F : Bund X) : Bund X :=
  ⟨E.obj.tensor F.obj, E.property.tensor F.property⟩

/-- Dual bundle. -/
@[instance_reducible]
def dual (E : Bund X) : Bund X :=
  ⟨QC.dual E, QC.dual_isBundle E⟩

@[simp] lemma unit_obj : (unit X).obj = QC.unit X := rfl

@[simp] lemma tensor_obj (E F : Bund X) :
    (E.tensor F).obj = E.obj.tensor F.obj := rfl

@[simp] lemma dual_obj (E : Bund X) : E.dual.obj = QC.dual E := rfl

end Bund

end OAI.NumberTheory.Langlands.AG
