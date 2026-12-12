import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
A faithful functor detects symmetric monoidal coherence when its comparison maps lie in a
tensor-closed class of epimorphisms.
-/

namespace OAI.CategoryTheory.FilteredDG.ChangeBounds

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory MonoidalCategory BraidedCategory

universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]

structure TensorEpis (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] where
  mem : ∀ {X Y : D}, (X ⟶ Y) → Prop
  id (X : D) : mem (𝟙 X)
  comp : ∀ {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z}, mem f → mem g → mem (f ≫ g)
  tensor : ∀ {W X Y Z} {f : W ⟶ X} {g : Y ⟶ Z}, mem f → mem g → mem (f ⊗ₘ g)
  epi : ∀ {X Y} {f : X ⟶ Y}, mem f → Epi f

structure TensorLift (F : C ⥤ D) (M : TensorEpis D) where
  unitObj : C
  tensorObj : C → C → C
  map : ∀ {W X Y Z} (_ : W ⟶ X) (_ : Y ⟶ Z), tensorObj W Y ⟶ tensorObj X Z
  ε : 𝟙_ D ⟶ F.obj unitObj
  μ (X Y : C) : F.obj X ⊗ F.obj Y ⟶ F.obj (tensorObj X Y)

  left (X) : tensorObj unitObj X ≅ X
  right (X) : tensorObj X unitObj ≅ X
  assoc (X Y Z) : tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z)
  flip (X Y) : tensorObj X Y ≅ tensorObj Y X

  natural : ∀ {W X Y Z} (f : W ⟶ X) (g : Y ⟶ Z),
    μ _ _ ≫ F.map (map f g) = (F.map f ⊗ₘ F.map g) ≫ μ _ _
  via_left (X) :
    ε ▷ F.obj X ≫ μ _ _ ≫ F.map (left X).hom = (λ_ _).hom
  via_right (X) :
    F.obj X ◁ ε ≫ μ _ _ ≫ F.map (right X).hom = (ρ_ _).hom
  via_assoc (X Y Z) :
    μ _ _ ▷ F.obj Z ≫ μ _ _ ≫ F.map (assoc X Y Z).hom =
      (α_ _ _ _).hom ≫ F.obj X ◁ μ _ _ ≫ μ _ _
  via_flip (X Y) :
    μ _ _ ≫ F.map (flip X Y).hom = (β_ _ _).hom ≫ μ _ _
  good_unit : M.mem ε
  good_tensor (X Y) : M.mem (μ X Y)

namespace TensorLift
variable {F : C ⥤ D} {M : TensorEpis D}

structure CoverObj (_K : TensorLift F M) where
  x : C
  y : D
  edge : y ⟶ F.obj x
  good : M.mem edge

variable {K : TensorLift F M} {p q r s : CoverObj K}

structure CoverMap (p q : CoverObj K) where
  f : p.x ⟶ q.x
  g : p.y ⟶ q.y
  square : p.edge ≫ F.map f = g ≫ q.edge

abbrev CoverObj.id (p : CoverObj K) : CoverMap p p := ⟨𝟙 _, 𝟙 _, by simp⟩

abbrev CoverMap.then (a : CoverMap p q) (b : CoverMap q r) : CoverMap p r :=
  ⟨a.f ≫ b.f, a.g ≫ b.g, by
    rw [F.map_comp, ← Category.assoc, a.square, Category.assoc,
      b.square, Category.assoc]⟩

lemma CoverMap.eq_of_faithful [F.Faithful] (a b : CoverMap p q) (e : a.g = b.g) : a.f = b.f := by
  apply F.map_injective
  have := M.epi p.good
  rw [← cancel_epi p.edge, a.square, b.square, e]

abbrev identityCover (K : TensorLift F M) (X : C) : CoverObj K :=
  ⟨X, F.obj X, 𝟙 _, M.id _⟩

abbrev lift (K : TensorLift F M) {X Y : C} (f : X ⟶ Y) :
    CoverMap (K.identityCover X) (K.identityCover Y) :=
  ⟨f, F.map f, (Category.id_comp _).trans (Category.comp_id _).symm⟩

abbrev tensorUnit (K : TensorLift F M) : CoverObj K :=
  ⟨K.unitObj, 𝟙_ D, K.ε, K.good_unit⟩

abbrev CoverObj.tensorObj (p q : CoverObj K) : CoverObj K :=
  ⟨K.tensorObj p.x q.x, p.y ⊗ q.y, (p.edge ⊗ₘ q.edge) ≫ K.μ p.x q.x,
    M.comp (M.tensor p.good q.good) (K.good_tensor _ _)⟩

abbrev CoverMap.tensor (a : CoverMap p q) (b : CoverMap r s) :
    CoverMap (p.tensorObj r) (q.tensorObj s) where
  f := K.map a.f b.f
  g := a.g ⊗ₘ b.g
  square := by
    dsimp only [CoverObj.tensorObj]
    rw [Category.assoc, natural, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, a.square, b.square]

namespace CoverObj
variable (p q r : CoverObj K)

abbrev left : CoverMap (K.tensorUnit.tensorObj p) p where
  f := (K.left p.x).hom
  g := (λ_ p.y).hom
  square := by
    dsimp only [tensorObj, tensorUnit]
    rw [Category.assoc, tensorHom_def', Category.assoc, via_left, leftUnitor_naturality]

abbrev right : CoverMap (p.tensorObj K.tensorUnit) p where
  f := (K.right p.x).hom
  g := (ρ_ p.y).hom
  square := by
    dsimp only [tensorObj, tensorUnit]
    rw [Category.assoc, tensorHom_def, Category.assoc, via_right, rightUnitor_naturality]

abbrev flip : CoverMap (p.tensorObj q) (q.tensorObj p) where
  f := (K.flip p.x q.x).hom
  g := (β_ p.y q.y).hom
  square := by
    dsimp only [tensorObj]
    rw [Category.assoc, via_flip, braiding_naturality_assoc]

abbrev assoc : CoverMap ((p.tensorObj q).tensorObj r) (p.tensorObj (q.tensorObj r)) where
  f := (K.assoc p.x q.x r.x).hom
  g := (α_ p.y q.y r.y).hom
  square := by
    dsimp only [tensorObj]
    rw [Category.assoc, ← tensorHom_comp_whiskerRight_assoc, via_assoc,
      associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc]

abbrev back : CoverMap (p.tensorObj (q.tensorObj r)) ((p.tensorObj q).tensorObj r) where
  f := (K.assoc p.x q.x r.x).inv
  g := (α_ p.y q.y r.y).inv
  square := by
    rw [Iso.eq_inv_comp, ← Category.assoc]
    have e := (p.assoc q r).square
    dsimp only [assoc] at e
    rw [← e, Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]

end CoverObj

abbrev CoverMap.whiskerLeft (p : CoverObj K) (b : CoverMap q r) :
    CoverMap (p.tensorObj q) (p.tensorObj r) where
  f := K.map (𝟙 _) b.f
  g := p.y ◁ b.g
  square := by rw [← id_tensorHom]; exact (p.id.tensor b).square

abbrev CoverMap.whiskerRight (a : CoverMap p q) (r : CoverObj K) :
    CoverMap (p.tensorObj r) (q.tensorObj r) where
  f := K.map a.f (𝟙 _)
  g := a.g ▷ r.y
  square := by rw [← tensorHom_id]; exact (a.tensor r.id).square

variable (K) [F.Faithful]

local infixr:80 " § " => CoverMap.then

/-- Symmetric monoidal structure lifted to C. -/
abbrev monoidal : MonoidalCategory C where
  tensorObj := K.tensorObj
  tensorUnit := K.unitObj
  tensorHom := K.map
  whiskerLeft X := fun g => K.map (𝟙 X) g
  whiskerRight f Y := K.map f (𝟙 Y)
  leftUnitor := K.left
  rightUnitor := K.right
  associator := K.assoc

  tensorHom_def {_ X Y _} f g :=
    CoverMap.eq_of_faithful ((K.lift f).tensor (K.lift g))
      ((K.lift f).whiskerRight (K.identityCover Y) § (K.lift g).whiskerLeft (K.identityCover X))
      (tensorHom_def _ _)
  id_tensorHom_id X Y :=
    CoverMap.eq_of_faithful ((K.identityCover X).id.tensor (K.identityCover Y).id)
      ((K.identityCover X).tensorObj (K.identityCover Y)).id (id_tensorHom_id _ _)
  tensorHom_comp_tensorHom f g h k :=
    CoverMap.eq_of_faithful
      ((K.lift f).tensor (K.lift g) § (K.lift h).tensor (K.lift k))
      ((K.lift f § K.lift h).tensor (K.lift g § K.lift k))
      (tensorHom_comp_tensorHom _ _ _ _)

  whiskerLeft_id X Y :=
    CoverMap.eq_of_faithful ((K.identityCover Y).id.whiskerLeft (K.identityCover X))
      ((K.identityCover X).tensorObj (K.identityCover Y)).id (whiskerLeft_id _ _)
  id_whiskerRight X Y :=
    CoverMap.eq_of_faithful ((K.identityCover X).id.whiskerRight (K.identityCover Y))
      ((K.identityCover X).tensorObj (K.identityCover Y)).id (id_whiskerRight _ _)

  associator_naturality {X Y Z X' Y' Z'} f g h :=
    CoverMap.eq_of_faithful
      (((K.lift f).tensor (K.lift g)).tensor (K.lift h) §
        (K.identityCover X').assoc (K.identityCover Y') (K.identityCover Z'))
      ((K.identityCover X).assoc (K.identityCover Y) (K.identityCover Z) §
        (K.lift f).tensor ((K.lift g).tensor (K.lift h)))
      (associator_naturality _ _ _)
  leftUnitor_naturality {X Y} f :=
    CoverMap.eq_of_faithful ((K.lift f).whiskerLeft K.tensorUnit § (K.identityCover Y).left)
      ((K.identityCover X).left § K.lift f)
      (leftUnitor_naturality _)
  rightUnitor_naturality {X Y} f :=
    CoverMap.eq_of_faithful ((K.lift f).whiskerRight K.tensorUnit § (K.identityCover Y).right)
      ((K.identityCover X).right § K.lift f)
      (rightUnitor_naturality _)

  pentagon W X Y Z :=
    let p := K.identityCover W
    let q := K.identityCover X
    let r := K.identityCover Y
    let s := K.identityCover Z
    CoverMap.eq_of_faithful
      ((p.assoc q r).whiskerRight s § p.assoc (q.tensorObj r) s § (q.assoc r s).whiskerLeft p)
      ((p.tensorObj q).assoc r s § p.assoc q (r.tensorObj s))
      (pentagon _ _ _ _)

  triangle X Y :=
    let p := K.identityCover X
    let q := K.identityCover Y
    CoverMap.eq_of_faithful
      (p.assoc K.tensorUnit q § q.left.whiskerLeft p)
      (p.right.whiskerRight q)
      (triangle _ _)

abbrev symmetric : letI := K.monoidal; SymmetricCategory C :=
  letI := K.monoidal
  {
    braiding := K.flip
    braiding_naturality_right X := fun {Y Z} f =>
      CoverMap.eq_of_faithful
        ((K.lift f).whiskerLeft (K.identityCover X) § (K.identityCover X).flip (K.identityCover Z))
        ((K.identityCover X).flip (K.identityCover Y) § (K.lift f).whiskerRight (K.identityCover X))
        (braiding_naturality_right _ _)
    braiding_naturality_left := fun {X Y} f Z =>
      CoverMap.eq_of_faithful
        ((K.lift f).whiskerRight (K.identityCover Z) § (K.identityCover Y).flip (K.identityCover Z))
        ((K.identityCover X).flip (K.identityCover Z) § (K.lift f).whiskerLeft (K.identityCover Z))
        (braiding_naturality_left _ _)

    hexagon_forward X Y Z :=
      let p := K.identityCover X
      let q := K.identityCover Y
      let r := K.identityCover Z
      CoverMap.eq_of_faithful
        (p.assoc q r § p.flip (q.tensorObj r) § q.assoc r p)
        ((p.flip q).whiskerRight r § q.assoc p r § (p.flip r).whiskerLeft q)
        (hexagon_forward _ _ _)
    hexagon_reverse X Y Z :=
      let p := K.identityCover X
      let q := K.identityCover Y
      let r := K.identityCover Z
      CoverMap.eq_of_faithful
        (p.back q r § (p.tensorObj q).flip r § r.back p q)
        ((q.flip r).whiskerLeft p § p.back r q § (p.flip r).whiskerRight q)
        (hexagon_reverse _ _ _)

    symmetry X Y :=
      let p := K.identityCover X
      let q := K.identityCover Y
      CoverMap.eq_of_faithful (p.flip q § q.flip p) (p.tensorObj q).id
        (SymmetricCategory.symmetry _ _)
  }

/-- And F is lax braided. -/
abbrev lax :
    letI := K.monoidal
    letI := K.symmetric
    F.LaxBraided :=
  letI := K.monoidal
  letI := K.symmetric
  {
    ε := K.ε
    μ := K.μ
    μ_natural_left f X := by
      simpa only [F.map_id, tensorHom_id] using! (K.natural f (𝟙 X)).symm
    μ_natural_right X f := by
      simpa only [F.map_id, id_tensorHom] using! (K.natural (𝟙 X) f).symm
    left_unitality X := (K.via_left X).symm
    right_unitality X := (K.via_right X).symm
    associativity := K.via_assoc
    braided := K.via_flip
  }

end TensorLift

end

end OAI.CategoryTheory.FilteredDG.ChangeBounds

/-! ## Building lax functors by covers -/

namespace OAI.CategoryTheory.FilteredDG.ChangeBounds

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory MonoidalCategory BraidedCategory

universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]

universe v₃ u₃
variable {B : Type u₃} [Category.{v₃} B] [MonoidalCategory B] [SymmetricCategory B]

open Functor.LaxMonoidal

namespace TensorLift

variable {F : C ⥤ D} {M : TensorEpis D}

/-- Comparison data for lifting lax structure. -/
structure Triangle (K : TensorLift F M)
    (G : B ⥤ D) [G.LaxBraided] (H : B ⥤ C) where
  η : G ⟶ H ⋙ F
  cover (X) : M.mem (η.app X)
  unit : K.unitObj ⟶ H.obj (𝟙_ B)
  mul (X Y : B) : K.tensorObj (H.obj X) (H.obj Y) ⟶ H.obj (X ⊗ Y)
  e_unit : K.ε ≫ F.map unit = Functor.LaxMonoidal.ε G ≫ η.app _
  e_mul (X Y) :
    ((η.app X ⊗ₘ η.app Y) ≫ K.μ _ _) ≫ F.map (mul X Y) =
      Functor.LaxMonoidal.μ G X Y ≫ η.app (X ⊗ Y)

namespace Triangle
variable {K : TensorLift F M} {G : B ⥤ D} [G.LaxBraided] {H : B ⥤ C}
variable (T : Triangle K G H)

abbrev obj (X : B) : CoverObj K :=
  ⟨H.obj X, G.obj X, T.η.app X, T.cover X⟩

abbrev via {X Y : B} (f : X ⟶ Y) :
    CoverMap (T.obj X) (T.obj Y) :=
  ⟨H.map f, G.map f, (T.η.naturality f).symm⟩

abbrev start : CoverMap K.tensorUnit (T.obj (𝟙_ B)) :=
  ⟨T.unit, Functor.LaxMonoidal.ε G, T.e_unit⟩

abbrev pair (X Y : B) :
    CoverMap ((T.obj X).tensorObj (T.obj Y)) (T.obj (X ⊗ Y)) :=
  ⟨T.mul X Y, Functor.LaxMonoidal.μ G X Y, T.e_mul X Y⟩

local infixr:80 " § " => CoverMap.then
variable [F.Faithful]

abbrev lax :
    letI := K.monoidal
    letI := K.symmetric
    H.LaxBraided :=
  letI := K.monoidal
  letI := K.symmetric
  {
    ε := T.unit
    μ := T.mul
    μ_natural_left := fun {X Y} f Z =>
      CoverMap.eq_of_faithful
        ((T.via f).whiskerRight (T.obj Z) § T.pair Y Z)
        (T.pair X Z § T.via (f ▷ Z))
        (μ_natural_left _ _ _)
    μ_natural_right := fun {X Y} Z f =>
      CoverMap.eq_of_faithful
        ((T.via f).whiskerLeft (T.obj Z) § T.pair Z Y)
        (T.pair Z X § T.via (Z ◁ f))
        (μ_natural_right _ _ _)
    left_unitality X :=
      CoverMap.eq_of_faithful (T.obj X).left
        (T.start.whiskerRight (T.obj X) § T.pair _ X § T.via (λ_ X).hom)
        (left_unitality _ _)

    right_unitality X :=
      CoverMap.eq_of_faithful (T.obj X).right
        (T.start.whiskerLeft (T.obj X) § T.pair X _ § T.via (ρ_ X).hom)
        (right_unitality _ _)
    associativity X Y Z :=
      CoverMap.eq_of_faithful
        ((T.pair X Y).whiskerRight (T.obj Z) § T.pair _ Z § T.via (α_ X Y Z).hom)
        ((T.obj X).assoc (T.obj Y) (T.obj Z) §
          (T.pair Y Z).whiskerLeft (T.obj X) § T.pair X _)
        (associativity G X Y Z)
    braided X Y :=
      CoverMap.eq_of_faithful
        (T.pair X Y § T.via (β_ X Y).hom)
        ((T.obj X).flip (T.obj Y) § T.pair Y X)
        (Functor.LaxBraided.braided (F := G) X Y)
  }

end Triangle
end TensorLift

/-- Explicit inverse of a comparison map. -/
structure InverseData {X Y : C} (f : X ⟶ Y) where
  inv : Y ⟶ X
  hom_inv : f ≫ inv = 𝟙 _
  inv_hom : inv ≫ f = 𝟙 _

abbrev InverseData.iso {X Y : C} {f : X ⟶ Y} (r : InverseData f) : X ≅ Y :=
  ⟨f, r.inv, r.hom_inv, r.inv_hom⟩

abbrev InverseData.id (X : C) : InverseData (𝟙 X) :=
  ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩

abbrev toBraidedCore (F : B ⥤ D) [F.LaxBraided]
    (e : InverseData (ε F)) (m : ∀ X Y, InverseData (μ F X Y)) :
    F.CoreMonoidal where
  εIso := e.iso
  μIso X Y := (m X Y).iso
  μIso_hom_natural_left := μ_natural_left F
  μIso_hom_natural_right := μ_natural_right F
  associativity := associativity F
  left_unitality := left_unitality F
  right_unitality := right_unitality F

abbrev toBraided (F : B ⥤ D) [F.LaxBraided]
    (e : InverseData (ε F)) (m : ∀ X Y, InverseData (μ F X Y)) :
    F.Braided where
  toMonoidal := (toBraidedCore F e m).toMonoidal
  braided := Functor.LaxBraided.braided (F := F)

end

end OAI.CategoryTheory.FilteredDG.ChangeBounds
