import OAI.CategoryTheory.DGCat.Monoidal

/-!
Tensor product makes the category of bigraded cochain complexes symmetric monoidal.
-/

/-! ## `Cochain` monoidal category -/

namespace OAI.CategoryTheory.BigradedDG

open _root_.CategoryTheory
open MonoidalCategory
open DGCat.TensorUnit
noncomputable section

open OAI.Algebra.BigradedComplex
namespace Cochain

instance instCategory : Category Cochain where
  Hom := Hom
  id X := X.id
  comp f g := g.comp f
  id_comp _ := CochainMap.eq_of_apply_eq fun _ => rfl
  comp_id _ := CochainMap.eq_of_apply_eq fun _ => rfl
  assoc _ _ _ := CochainMap.eq_of_apply_eq fun _ => rfl

def bundleIso (X Y : Cochain) (i : Iso X.cx Y.cx) : X ≅ Y :=
  ⟨i.hom, i.inv, i.inv_comp_hom, i.hom_comp_inv⟩

instance instMonoidal : MonoidalCategory Cochain where
  tensorObj := tensor
  tensorUnit := scalarComplex
  tensorHom := @fun _ _ _ _ f g => Tensor.map f g
  whiskerLeft A := @fun _ _ f => Tensor.map A.id f
  whiskerRight := @fun _ _ f B => Tensor.map f B.id
  associator X Y Z := bundleIso _ _ (Tensor.assocIso X Y Z)
  leftUnitor X := bundleIso _ _ (leftUnitorIso X)
  rightUnitor X := bundleIso _ _ (rightUnitorIso X)
  tensorHom_def f g := by
    change Tensor.map f g = ((Tensor.map _ g).comp (Tensor.map f _))
    rw [Tensor.comp]
    apply CochainMap.eq_of_apply_eq; intro x
    induction x using Tensor.induction with
    | _zero => simp
    | _add => simp [*]
    | _prod => rfl
  id_tensorHom_id X Y := Tensor.id
  tensorHom_comp_tensorHom f f' g g' := Tensor.comp _ _ _ _
  whiskerLeft_id X Y := Tensor.id
  id_whiskerRight X Y := Tensor.id
  associator_naturality f g h := Tensor.pent_nat (f := f) (g := g) (t := h)
  leftUnitor_naturality f := Tensor.lu_nat _
  rightUnitor_naturality f := Tensor.ru_nat _
  pentagon W X Y Z := by

    change ((Tensor.map W.id (Tensor.assocIso X Y Z).hom).comp
      (Tensor.assocIso W (tensor X Y) Z).hom).comp (Tensor.map (Tensor.assocIso W X Y).hom Z.id) = _
    conv => rhs; change ((Tensor.assocIso W X (tensor Y Z)).hom).comp (Tensor.assocIso (tensor W X) Y Z).hom
    rw [Tensor.pentagon]
    apply CochainMap.eq_of_apply_eq; intro; rfl
  triangle X Y := Tensor.triangle _ _

instance instBraided : BraidedCategory Cochain where
  braiding X Y := bundleIso _ _ (Tensor.symmIso X Y)
  braiding_naturality_left f Z := Tensor.swap_nat _ _
  braiding_naturality_right X := @fun _ _ f => Tensor.swap_nat _ _
  hexagon_forward X Y Z := by
    change ((Tensor.assocIso Y Z X).hom.comp (Tensor.symmH X (tensor Y Z))).comp
      (Tensor.assocIso X Y Z).hom =
      ((Tensor.map Y.id (Tensor.symmH X Z)).comp (Tensor.assocIso Y X Z).hom).comp (Tensor.map (Tensor.symmH X Y) Z.id)
    have a := Tensor.hexa X Y Z
    exact CochainMap.eq_of_apply_eq <| DFunLike.congr_fun a
  hexagon_reverse X Y Z := by
    change ((Tensor.assocIso Z X Y).inv.comp (Tensor.symmH _ Z)).comp (Tensor.assocIso X Y Z).inv =
      ((Tensor.map (Tensor.symmH X Z) Y.id).comp (Tensor.assocIso X Z Y).inv).comp (Tensor.map X.id (Tensor.symmH Y Z))

    let p := α_ Z X Y
    let q := α_ X Y Z
    let M (U V : Cochain) : U ⊗ V ≅ V ⊗ U := bundleIso _ _ (Tensor.symmIso U V)
    have eq : p ≪≫ (M Z _) ≪≫ q =
       ((M Z X) ⊗ᵢ (CategoryTheory.Iso.refl Y)) ≪≫ (α_ X Z Y) ≪≫ ((CategoryTheory.Iso.refl X) ⊗ᵢ (M Z Y)) := by
      apply CategoryTheory.Iso.ext
      exact Tensor.hexa Z X Y
    exact congrArg CategoryTheory.Iso.inv eq

instance instSymmetric : SymmetricCategory Cochain where
  symmetry X Y := CochainMap.eq_of_apply_eq (Tensor.symmH_cancel X Y)

end Cochain

end

end OAI.CategoryTheory.BigradedDG
