import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Quotient

/-!
A congruence stable under tensor product induces a tensor operation on the quotient category.
-/

namespace OAI.CategoryTheory.Monoidal.TensorQuotient

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

open _root_.CategoryTheory Category Functor MonoidalCategory BraidedCategory
open _root_.CategoryTheory.Quotient (functor)

variable {C : Type*} [Category* C] [MonoidalCategory C] (r : HomRel C)

class Stable : Prop extends Congruence r where
  tensor {X₁ X₂ Y₁ Y₂ : C} {f f' : X₁ ⟶ X₂} {g g' : Y₁ ⟶ Y₂} :
    r f f' → r g g' → r (f ⊗ₘ g) (f' ⊗ₘ g')

variable [Stable r]

open HomRel

instance : MonoidalCategoryStruct (CategoryTheory.Quotient r) where
  tensorObj x y := ⟨x.as ⊗ y.as⟩
  tensorUnit := ⟨𝟙_ C⟩
  tensorHom f g :=
    Quot.liftOn₂ f g (fun f' g' => (functor r).map (f' ⊗ₘ g'))
      (fun _ _ _ h => CategoryTheory.Quotient.sound r <| Stable.tensor (Congruence.equivalence.refl _)
        ((compClosure_iff_self _ _ _).mp h))
      (fun _ _ _ h => CategoryTheory.Quotient.sound r <| Stable.tensor
        ((compClosure_iff_self _ _ _).mp h) (Congruence.equivalence.refl _))
  whiskerLeft x _ _ f := Quot.liftOn f (fun f' => (functor r).map (x.as ◁ f')) (by
    intro f g h; apply CategoryTheory.Quotient.sound
    rw [← id_tensorHom, ← id_tensorHom]
    exact Stable.tensor (Congruence.equivalence.refl _) ((compClosure_iff_self _ _ _).mp h))
  whiskerRight f x := Quot.liftOn f (fun f' => (functor r).map (f' ▷ x.as)) (by
    intro f g h; apply CategoryTheory.Quotient.sound
    rw [← tensorHom_id, ← tensorHom_id]
    exact Stable.tensor ((compClosure_iff_self _ _ _).mp h) (Congruence.equivalence.refl _))
  associator x y z := (functor r).mapIso (α_ x.as y.as z.as)
  leftUnitor x := (functor r).mapIso (λ_ x.as)
  rightUnitor x := (functor r).mapIso (ρ_ x.as)

instance : MonoidalCategory (CategoryTheory.Quotient r) where
  tensorHom_def := by
    rintro _ _ _ _ ⟨f⟩ ⟨g⟩
    exact congrArg (functor r).map (tensorHom_def f g)
  id_tensorHom_id X Y := congrArg (functor r).map (id_tensorHom_id X.as Y.as)
  tensorHom_comp_tensorHom := by
    rintro _ _ _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩ ⟨k⟩
    exact congrArg (functor r).map (tensorHom_comp_tensorHom f g h k)
  whiskerLeft_id X Y := congrArg (functor r).map (MonoidalCategory.whiskerLeft_id X.as Y.as)
  id_whiskerRight X Y := congrArg (functor r).map (id_whiskerRight X.as Y.as)
  associator_naturality := by
    rintro _ _ _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact congrArg (functor r).map (associator_naturality f g h)
  leftUnitor_naturality := by
    rintro _ _ ⟨f⟩
    exact congrArg (functor r).map (leftUnitor_naturality f)
  rightUnitor_naturality := by
    rintro _ _ ⟨f⟩
    exact congrArg (functor r).map (rightUnitor_naturality f)
  pentagon W X Y Z := congrArg (functor r).map (pentagon W.as X.as Y.as Z.as)
  triangle X Y := congrArg (functor r).map (triangle X.as Y.as)

instance [BraidedCategory C] : BraidedCategory (CategoryTheory.Quotient r) where
  braiding X Y := (functor r).mapIso (β_ X.as Y.as)
  braiding_naturality_left := by
    rintro _ _ ⟨f⟩ X
    exact congrArg (functor r).map (braiding_naturality_left f X.as)
  braiding_naturality_right := by
    rintro X _ _ ⟨f⟩
    exact congrArg (functor r).map (braiding_naturality_right X.as f)
  hexagon_forward X Y Z := congrArg (functor r).map (hexagon_forward X.as Y.as Z.as)
  hexagon_reverse X Y Z := congrArg (functor r).map (hexagon_reverse X.as Y.as Z.as)

instance [SymmetricCategory C] : SymmetricCategory (CategoryTheory.Quotient r) where
  symmetry X Y := congrArg (functor r).map (SymmetricCategory.symmetry X.as Y.as)

instance : (functor r).Monoidal := CoreMonoidal.toMonoidal {
  εIso := .refl _
  μIso _ _ := .refl _
  μIso_hom_natural_left _ _ := by
    simp only [Iso.refl_hom, id_comp, comp_id]
    rfl
  μIso_hom_natural_right _ _ := by
    simp only [Iso.refl_hom, id_comp, comp_id]
    rfl
  associativity _ _ _ := by
    simp only [Iso.refl_hom, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      id_comp, comp_id]
    rfl
  left_unitality _ := by
    simp only [Iso.refl_hom, id_whiskerRight, id_comp]
    rfl
  right_unitality _ := by
    simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, id_comp]
    rfl
}

lemma mu (x y : C) : LaxMonoidal.μ (functor r) x y = 𝟙 _ := rfl

instance [BraidedCategory C] : (functor r).Braided where
  braided x y := by
    simp only [mu, id_comp, comp_id]
    rfl

end

end OAI.CategoryTheory.Monoidal.TensorQuotient
