import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence
import OAI.CategoryTheory.DG.UnderUnit

/-!
The endomorphism algebra at a chosen object defines a monoidal coreflection of pointed categories.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG DGCat DG

set_option backward.isDefEq.respectTransparency false

def pointed : Morita.DGAlgebra ⥤ Under (𝟙_ DG.DGCat) where
  obj A := Under.mk (DGCat.point (show A.toCategory.Obj from ()))
  map f := Under.homMk (asCategory.map f) (DGCat.unit_ext rfl)
  map_id _ := Under.UnderMorphism.ext rfl
  map_comp _ _ := Under.UnderMorphism.ext rfl

abbrev marker (X : Under (𝟙_ DG.DGCat)) : X.right.Obj := X.hom.obj ()

theorem maps_marker {X Y : Under (𝟙_ DG.DGCat)} (f : X ⟶ Y) :
    f.right.obj (marker X) = marker Y :=
  DGCat.obj_congr (Under.w f) ()

def endAlg : Under (𝟙_ DG.DGCat) ⥤ Morita.DGAlgebra where
  obj X := (IndexedCategory.ofCategory X.right).endAlgebra (marker X)
  map f :=
    { obj := fun _ => ()
      map := fun _ _ => DGCat.on f.right (maps_marker f) (maps_marker f)
      map_comp := DGCat.on_mul f.right (maps_marker f) (maps_marker f) (maps_marker f)
      map_unit := fun _ => DGCat.on_unit f.right (maps_marker f) }
  map_id _ := rfl
  map_comp f g := asChain.map_injective
    (DGCat.on_comp _ _ (maps_marker f) (maps_marker f)
      (maps_marker g) (maps_marker g)).symm

lemma endAlg_ext {A : Morita.DGAlgebra} {X : Under (𝟙_ DG.DGCat)}
    {f g : pointed.obj A ⟶ X}
    (h : endAlg.map f = endAlg.map g) : f = g := by
  apply Under.UnderMorphism.ext
  apply DGCat.hom_ext' (x := fun _ => marker X)
    (fun _ => maps_marker f) (fun _ => maps_marker g)
  exact fun _ _ => congrArg asChain.map h

def includeEnd (X : Under (𝟙_ DG.DGCat)) :
    pointed.obj (endAlg.obj X) ⟶ X :=
  Under.homMk {
    obj := fun _ => marker X
    map := fun _ _ => (X.right.homComplex (marker X) (marker X)).id
    map_comp := fun _ _ => rfl
    map_unit := fun _ => rfl } (DGCat.unit_ext rfl)

def pointedAdj : pointed ⊣ endAlg where
  unit := 𝟙 _
  counit :=
    { app := includeEnd
      naturality := by
        intro X Y f
        apply endAlg_ext
        change endAlg.map (_ ≫ _) = endAlg.map (_ ≫ _)
        rw [Functor.map_comp, Functor.map_comp]
        rfl }
  left_triangle_components _ := Under.UnderMorphism.ext rfl
  right_triangle_components _ := rfl

lemma pointed_we {A B : Morita.DGAlgebra} {f : A ⟶ B} (h : WeakEq f) :
    DGCat.DKEquivalence (pointed.map f).right :=
  ⟨fun _ _ => h, fun _ => ⟨(), BundledCategory.Isomorphic.refl _ _⟩⟩

lemma endAlg_we {X Y : Under (𝟙_ DG.DGCat)} {f : X ⟶ Y}
    (h : DGCat.QuasiFullyFaithful f.right) :
    WeakEq (endAlg.map f) :=
  h.on (maps_marker f) (maps_marker f)

end

end OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra

namespace OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG _root_.CategoryTheory Category MonoidalCategory Under
open OAI.Algebra.BigradedComplex BigradedDG DGCat

open Functor LaxMonoidal

variable {x y z w : Under (𝟙_ DG.DGCat)}

lemma endAlg_tensor (f : x ⟶ y) (g : z ⟶ w) :
    endAlg.map (f ⊗ₘ g) = endAlg.map f ⊗ₘ endAlg.map g :=
  asChain.map_injective (DGCat.on_tensor _ _ (maps_marker f) (maps_marker f)
    (maps_marker g) (maps_marker g))

def endAlgCore : endAlg.CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f z :=
    by
      simp only [Iso.refl_hom, id_comp, comp_id]
      exact (endAlg_tensor f (𝟙 z)).symm
  μIso_hom_natural_right x g :=
    by
      simp only [Iso.refl_hom, id_comp, comp_id]
      exact (endAlg_tensor (𝟙 x) g).symm
  associativity x y z := associativity (𝟭 Morita.DGAlgebra) (endAlg.obj x) (endAlg.obj y) (endAlg.obj z)
  left_unitality x := left_unitality (𝟭 Morita.DGAlgebra) (endAlg.obj x)
  right_unitality x := right_unitality (𝟭 Morita.DGAlgebra) (endAlg.obj x)

instance : endAlg.Monoidal := endAlgCore.toMonoidal

instance : endAlg.Braided where
  braided _ _ := (id_comp _).trans (comp_id _).symm

def pointedUnit :
    𝟙_ _ ≅ pointed.obj (𝟙_ Morita.DGAlgebra) :=
  isoMk (Iso.refl _) <| DGCat.unit_ext rfl

def pointedBoth (A B : Morita.DGAlgebra) :
    pointed.obj A ⊗ pointed.obj B ≅ pointed.obj (A ⊗ B) where
  inv := includeEnd (pointed.obj A ⊗ pointed.obj B)
  hom :=
    homMk
      { obj := fun _ => ()
        map := fun _ _ => 𝟙 (complex (A ⊗ B))
        map_comp := fun _ _ => rfl
        map_unit := fun _ => rfl }
      (DGCat.unit_ext rfl)
  hom_inv_id := UnderMorphism.ext rfl
  inv_hom_id := UnderMorphism.ext rfl

def pointedCore : pointed.CoreMonoidal where
  εIso := pointedUnit
  μIso := pointedBoth
  μIso_hom_natural_left _ _ := UnderMorphism.ext <| DGCat.hom_ext (fun _ => rfl)
    (fun _ _ => CochainMap.eq_of_apply_eq fun _ => rfl)
  μIso_hom_natural_right _ _ := UnderMorphism.ext <| DGCat.hom_ext (fun _ => rfl)
    (fun _ _ => CochainMap.eq_of_apply_eq fun _ => rfl)
  associativity x y z := UnderMorphism.ext <| DGCat.hom_ext (fun _ => rfl)
    (fun _ _ => associativity (𝟭 Cochain) x.complex y.complex z.complex)
  left_unitality x := UnderMorphism.ext <| DGCat.hom_ext (fun _ => rfl)
    (fun _ _ => left_unitality (𝟭 Cochain) x.complex)
  right_unitality x := UnderMorphism.ext <| DGCat.hom_ext (fun _ => rfl)
    (fun _ _ => right_unitality (𝟭 Cochain) x.complex)

instance : pointed.Monoidal := pointedCore.toMonoidal

instance : pointed.Braided where
  braided _ _ := UnderMorphism.ext <| DGCat.hom_ext (fun _ => rfl)
    (fun _ _ => CochainMap.eq_of_apply_eq fun _ => rfl)

instance : NatTrans.IsMonoidal pointedAdj.unit where
  unit := rfl
  tensor x y := by
    change 𝟙 (x ⊗ y) ≫ 𝟙 _ = (𝟙 x ⊗ₘ 𝟙 y) ≫ 𝟙 _ ≫ 𝟙 _
    rw [id_tensorHom_id, id_comp, id_comp]

instance : NatTrans.IsMonoidal pointedAdj.counit where
  unit := UnderMorphism.ext <| DGCat.unit_ext rfl
  tensor x y := UnderMorphism.ext <| DGCat.hom_ext (fun _ => rfl)
    (fun _ _ => by
      let a := (endAlg.obj x).complex
      let b := (endAlg.obj y).complex
      change (𝟙 (a ⊗ b) ≫ 𝟙 _) ≫ 𝟙 _ = (𝟙 a ⊗ₘ 𝟙 b) ≫ 𝟙 _
      rw [id_tensorHom_id, id_comp, id_comp])

end

end OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra
