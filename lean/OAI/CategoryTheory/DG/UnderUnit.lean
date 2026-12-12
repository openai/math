import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
The tensor product of objects pointed by the monoidal unit makes the forgetful functor strictly
monoidal.
-/

/-!
## Tensor on (unit-)pointed objects

All structure maps are the ones on underlying objects.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory

namespace UnderUnit
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Pair of points. -/
def pair {x y : C} (a : 𝟙_ C ⟶ x) (b : 𝟙_ C ⟶ y) : 𝟙_ C ⟶ x ⊗ y :=
  (λ_ _).inv ≫ (a ⊗ₘ b)

lemma pair_assoc {x y z : C} (a : 𝟙_ C ⟶ x) (b : 𝟙_ C ⟶ y) (c : 𝟙_ C ⟶ z) :
    pair (pair a b) c ≫ (α_ x y z).hom = pair a (pair b c) := by
  unfold pair; monoidal

lemma pair_left {x : C} (a : 𝟙_ C ⟶ x) :
    pair (𝟙 _) a ≫ (λ_ x).hom = a := by
  unfold pair; monoidal

lemma pair_right {x : C} (a : 𝟙_ C ⟶ x) :
    pair a (𝟙 _) ≫ (ρ_ x).hom = a := by
  unfold pair; monoidal

lemma pair_comp {x y x' y' : C} (a : 𝟙_ C ⟶ x) (b : 𝟙_ C ⟶ y)
    (f : x ⟶ x') (g : y ⟶ y') :
    pair a b ≫ (f ⊗ₘ g) = pair (a ≫ f) (b ≫ g) := by
  rw [pair, pair, assoc, tensorHom_comp_tensorHom]

lemma pair_flip [BraidedCategory C] {x y : C} (a : 𝟙_ C ⟶ x) (b : 𝟙_ C ⟶ y) :
    pair a b ≫ (β_ x y).hom = pair b a := by
  rw [pair, assoc, BraidedCategory.braiding_naturality, pair,
    braiding_tensorUnit_left]
  monoidal

private def tensorObj (x y : Under (𝟙_ C)) : Under (𝟙_ C) :=
  Under.mk (pair x.hom y.hom)

open Under

variable {x y z x' y' : Under (𝟙_ C)}

private def tensorHom (f : x ⟶ x') (g : y ⟶ y') : tensorObj x y ⟶ tensorObj x' y' :=
  homMk (f.right ⊗ₘ g.right) (by
    exact (pair_comp _ _ _ _).trans (congrArg₂ pair (w f) (w g)))

private def whiskerLeft (x : Under (𝟙_ C)) (g : y ⟶ y') : tensorObj x y ⟶ tensorObj x y' :=
  homMk (x.right ◁ g.right) <| by
    rw [← id_tensorHom]
    exact w (tensorHom (𝟙 x) g)

private def whiskerRight (f : x ⟶ x') (y : Under (𝟙_ C)) : tensorObj x y ⟶ tensorObj x' y :=
  homMk (f.right ▷ y.right) <| by
    rw [← tensorHom_id]
    exact w (tensorHom f (𝟙 y))

instance : MonoidalCategory (Under (𝟙_ C)) where
  tensorObj := tensorObj
  tensorHom := tensorHom
  whiskerLeft x _ _ f := whiskerLeft x f
  whiskerRight := whiskerRight
  tensorUnit := Under.mk (𝟙 (𝟙_ C))
  associator x y z := isoMk (α_ x.right y.right z.right) (pair_assoc ..)
  leftUnitor x := isoMk (λ_ x.right) (pair_left ..)
  rightUnitor x := isoMk (ρ_ x.right) (pair_right ..)
  tensorHom_def f g :=
    UnderMorphism.ext (tensorHom_def f.right g.right)
  id_tensorHom_id x y :=
    UnderMorphism.ext (id_tensorHom_id x.right y.right)
  tensorHom_comp_tensorHom f g h i :=
    UnderMorphism.ext (tensorHom_comp_tensorHom f.right g.right h.right i.right)
  whiskerLeft_id x y :=
    UnderMorphism.ext (whiskerLeft_id x.right y.right)
  id_whiskerRight x y :=
    UnderMorphism.ext (id_whiskerRight x.right y.right)
  associator_naturality f g h :=
    UnderMorphism.ext (associator_naturality f.right g.right h.right)
  leftUnitor_naturality f :=
    UnderMorphism.ext (leftUnitor_naturality f.right)
  rightUnitor_naturality f :=
    UnderMorphism.ext (rightUnitor_naturality f.right)
  pentagon x y z w :=
    UnderMorphism.ext (pentagon x.right y.right z.right w.right)
  triangle x y :=
    UnderMorphism.ext (triangle x.right y.right)

instance [BraidedCategory C] : BraidedCategory (Under (𝟙_ C)) where
  braiding x y := isoMk (β_ x.right y.right) (pair_flip ..)
  braiding_naturality_left f z := UnderMorphism.ext
    (BraidedCategory.braiding_naturality_left f.right z.right)
  braiding_naturality_right x _ _ f := UnderMorphism.ext
    (BraidedCategory.braiding_naturality_right x.right f.right)
  hexagon_forward x y z := UnderMorphism.ext
    (BraidedCategory.hexagon_forward x.right y.right z.right)
  hexagon_reverse x y z := UnderMorphism.ext
    (BraidedCategory.hexagon_reverse x.right y.right z.right)

instance [SymmetricCategory C] : SymmetricCategory (Under (𝟙_ C)) where
  symmetry x y := UnderMorphism.ext
    (SymmetricCategory.symmetry x.right y.right)

open Functor

def strictForget : (Under.forget (𝟙_ C)).CoreMonoidal where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  μIso_hom_natural_left _ _ := (comp_id _).trans (id_comp _).symm
  μIso_hom_natural_right _ _ := (comp_id _).trans (id_comp _).symm
  associativity x y z :=
    LaxMonoidal.associativity (𝟭 C) x.right y.right z.right
  left_unitality x := LaxMonoidal.left_unitality (𝟭 C) x.right
  right_unitality x := LaxMonoidal.right_unitality (𝟭 C) x.right

instance : (Under.forget (𝟙_ C)).Monoidal := strictForget.toMonoidal

instance [BraidedCategory C] : (Under.forget (𝟙_ C)).Braided where
  braided _ _ := (id_comp _).trans (comp_id _).symm

end UnderUnit

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory

namespace UnderUnit

open Under Functor LaxMonoidal
variable {C D : Type*}
  [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]

lemma pair_unit (F : C ⥤ D) [F.LaxMonoidal] :
    pair (ε F) (ε F) ≫ μ F (𝟙_ C) (𝟙_ C) =
      ε F ≫ F.map (λ_ _).inv := by
  rw [← left_unitality_inv, ← assoc (ε F), ← assoc]
  refine congrArg (· ≫ _) ?_
  unfold pair
  rw [tensorHom_def']
  monoidal

lemma pair_map (F : C ⥤ D) [F.LaxMonoidal] {x y : C}
    (a : 𝟙_ C ⟶ x) (b : 𝟙_ C ⟶ y) :
    pair (ε F ≫ F.map a) (ε F ≫ F.map b) ≫ μ F x y =
      ε F ≫ F.map (pair a b) := by
  rw [← pair_comp, assoc, μ_natural, ← assoc, pair_unit, assoc, ← F.map_comp]
  rfl

def mapFunctor (F : C ⥤ D) [F.LaxMonoidal] :
    Under (𝟙_ C) ⥤ Under (𝟙_ D) where
  obj X := Under.mk (ε F ≫ F.map X.hom)
  map f := homMk (F.map f.right) (by
    simp only [mk_hom, assoc, ← F.map_comp, w])
  map_id _ := UnderMorphism.ext (F.map_id _)
  map_comp f g := UnderMorphism.ext (F.map_comp f.right g.right)

variable (F : C ⥤ D) [F.Monoidal]

def coreMonoidal : (mapFunctor F).CoreMonoidal where
  εIso := isoMk (Monoidal.εIso F) <| by
    change 𝟙 _ ≫ ε F = ε F ≫ F.map (𝟙 _)
    rw [F.map_id, id_comp, comp_id]
  μIso x y := isoMk (Monoidal.μIso F x.right y.right)
    (pair_map F x.hom y.hom)
  μIso_hom_natural_left f x :=
    UnderMorphism.ext (μ_natural_left F f.right x.right)
  μIso_hom_natural_right x f :=
    UnderMorphism.ext (μ_natural_right F x.right f.right)
  associativity x y z := UnderMorphism.ext
    (associativity F x.right y.right z.right)
  left_unitality x := UnderMorphism.ext (left_unitality F x.right)
  right_unitality x := UnderMorphism.ext (right_unitality F x.right)

instance : (mapFunctor F).Monoidal := (coreMonoidal F).toMonoidal

instance [BraidedCategory C] [BraidedCategory D] (G : C ⥤ D) [G.Braided] :
    (mapFunctor G).Braided where
  braided x y := UnderMorphism.ext (LaxBraided.braided (F := G) x.right y.right)

variable {F} {G : C ⥤ D} [G.Monoidal]

def mapNatTrans (τ : F ⟶ G) [NatTrans.IsMonoidal τ] :
    mapFunctor F ⟶ mapFunctor G where
  app X := homMk (τ.app X.right) (by
    change (ε F ≫ F.map X.hom) ≫ _ = ε G ≫ G.map X.hom
    rw [assoc, τ.naturality, NatTrans.IsMonoidal.unit_assoc])
  naturality _ _ f := UnderMorphism.ext (τ.naturality f.right)

instance (τ : F ⟶ G) [NatTrans.IsMonoidal τ] :
    NatTrans.IsMonoidal (mapNatTrans τ) where
  unit := UnderMorphism.ext (NatTrans.IsMonoidal.unit (τ := τ))
  tensor x y := UnderMorphism.ext (NatTrans.IsMonoidal.tensor (τ := τ) x.right y.right)

end UnderUnit

end

end OAI.CategoryTheory.DG
