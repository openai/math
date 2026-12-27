module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Reflect
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor

/-!
# Strict monoidal localization

A localization bijective on objects, at a monoidal class, can be
made strictly monoidal. Moreover, we can prescribe the object tensor,
so at specializations such as `W.Q` the strictness is definitional:
the tensor of images is the image of the tensor, and the structural
isomorphisms are identities.

We obtain this variation of mathlib's monoidal localization theorem by
pulling back and reflecting monoidal structures through a fully faithful
functor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace CategoryTheory.Localization
open _root_.CategoryTheory _root_.CategoryTheory.Localization

open Category _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor _root_.CategoryTheory.Functor MonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal

universe v u

variable {C : Type*} [Category* C] [MonoidalCategory C]
  {D : Type u} [Category.{v} D] (Q : C ⥤ D)

/-- Input to strict monoidal localization. -/
structure StrictTensor where
  bij : Function.Bijective Q.obj
  tensor : D → D → D
  eqn (X Y : C) : tensor (Q.obj X) (Q.obj Y) = Q.obj (X ⊗ Y)

namespace StrictTensor

/-- Auxiliary model: `Q` followed by a fully faithful functor is monoidal. -/
structure Reference where
  E : Type u
  [cat : Category.{v} E]
  [mc : MonoidalCategory E]
  G : D ⥤ E
  [faithful : G.Faithful]
  [full : G.Full]
  monoidal : (Q ⋙ G).Monoidal
  braid [BraidedCategory C] : BraidedCategory E
  law [BraidedCategory C] : letI := braid; letI := monoidal; (Q ⋙ G).BraidedLaw

open Localization.Monoidal in
/-- Use mathlib's monoidal localization as the reference. Opaque because
we don't want its calculations to surface during unification. -/
opaque reference (W : MorphismProperty C) [W.IsMonoidal] [Q.IsLocalization W] :
    Reference Q :=
  { E := LocalizedMonoidal Q W (Iso.refl _)
    cat := inferInstance
    mc := inferInstance
    G := 𝟭 D
    faithful := (inferInstance : (𝟭 D).Faithful)
    full := (inferInstance : (𝟭 D).Full)
    monoidal := (inferInstance : (toMonoidalCategory Q W (Iso.refl _)).Monoidal)
    braid := inferInstance
    law := (toMonoidalCategory Q W (Iso.refl _)).braidedLaw }

namespace Reference

attribute [local instance] cat mc faithful full monoidal braid

variable {Q} (R : Reference Q) (p : StrictTensor Q)

lemma exists_tensorIso :
    ∃ e : (X Y : D) → (R.G.obj X ⊗ R.G.obj Y ≅ R.G.obj (p.tensor X Y)),
      ∀ X Y : C, e (Q.obj X) (Q.obj Y) =
        μIso (Q ⋙ R.G) X Y ≪≫ R.G.mapIso (eqToIso (p.eqn X Y).symm) := by
  let P (xy : D × D) :=
    R.G.obj xy.1 ⊗ R.G.obj xy.2 ≅ R.G.obj (p.tensor xy.1 xy.2)
  let b := Equiv.ofBijective Q.obj p.bij
  let e := b.prodCongr b
  let f : (xy : C × C) → P (e xy) := fun xy =>
    μIso (Q ⋙ R.G) xy.1 xy.2 ≪≫ R.G.mapIso (eqToIso (p.eqn xy.1 xy.2).symm)
  exact ⟨fun X Y => e.piCongrLeft P f (X, Y),
    fun X Y => e.piCongrLeft_apply_apply P f (X, Y)⟩

@[instance_reducible]
def pullback : R.G.MonoidalPullback where
  unit := Q.obj (𝟙_ C)
  tensor := p.tensor
  unitIso := εIso (Q ⋙ R.G)
  tensorIso := (R.exists_tensorIso p).choose

@[instance_reducible]
def lift :
    letI := (R.pullback p).monoidalCategory
    letI := (R.pullback p).monoidal
    Q.MonoidalLift R.G :=
  letI := (R.pullback p).monoidalCategory
  letI := (R.pullback p).monoidal
  { unit := Iso.refl _
    tensor := fun X Y => eqToIso (p.eqn X Y)
    comm_unit := by rw [Iso.refl_hom, R.G.map_id, comp_id]; rfl
    comm_tensor := by
      intro X Y
      change ((R.exists_tensorIso p).choose (Q.obj X) (Q.obj Y)).hom ≫ _ = _
      erw [(R.exists_tensorIso p).choose_spec, Iso.trans_hom, mapIso_hom,
        assoc, ← R.G.map_comp]
      simp }

@[instance_reducible]
def qMonoidal :
    letI := (R.pullback p).monoidalCategory
    Q.Monoidal :=
  letI := (R.pullback p).monoidalCategory
  letI := (R.pullback p).monoidal
  (R.lift p).monoidal

variable [BraidedCategory C]

@[instance_reducible]
def braidedCategory :
    letI := (R.pullback p).monoidalCategory
    BraidedCategory D :=
  letI := (R.pullback p).monoidalCategory
  letI := (R.pullback p).monoidal
  BraidedCategory.ofFullyFaithful R.G

@[instance_reducible]
def braided :
    letI := (R.pullback p).monoidalCategory
    letI := R.braidedCategory p
    Q.Braided :=
  letI := (R.pullback p).monoidalCategory
  letI := (R.pullback p).monoidal
  letI := R.braidedCategory p
  let h := (R.lift p).braidedLaw R.G.braidedLaw_ofFullyFaithful R.law
  letI := R.qMonoidal p
  ⟨h⟩

end Reference

variable {Q} (p : StrictTensor Q)
  (W : MorphismProperty C) [W.IsMonoidal] [Q.IsLocalization W]

attribute [local instance] Reference.cat Reference.mc Reference.faithful Reference.full

/-- The monoidal structure on the target, with prescribed tensor on objects.
The unit is `Q.obj (𝟙_ C)`. -/
@[instance_reducible]
def monoidalCategory : MonoidalCategory D :=
  ((reference Q W).pullback p).monoidalCategory

/-- The localization functor as a strict monoidal functor (`εIso` is
identity, `μIso` is `eqToIso (p.eqn _ _)`). -/
@[instance_reducible]
def monoidal : letI := p.monoidalCategory W; Q.Monoidal :=
  (reference Q W).qMonoidal p

/-- Induced braiding. -/
@[instance_reducible]
def braidedCategory [BraidedCategory C] :
    letI := p.monoidalCategory W
    BraidedCategory D :=
  (reference Q W).braidedCategory p

/-- Compatibility with braiding. -/
@[instance_reducible]
def braided [BraidedCategory C] :
    letI := p.monoidalCategory W
    letI := p.braidedCategory W
    Q.Braided :=
  (reference Q W).braided p

/-- Descent of symmetry. -/
@[instance_reducible]
def symmetricCategory [SymmetricCategory C] :
    letI := p.monoidalCategory W
    SymmetricCategory D :=
  letI := p.monoidalCategory W
  letI := p.braidedCategory W
  letI := p.braided W
  letI := Localization.essSurj Q W
  SymmetricCategory.ofEssSurj Q

end StrictTensor
end CategoryTheory.Localization

namespace CategoryTheory.MorphismProperty
open _root_.CategoryTheory _root_.CategoryTheory.MorphismProperty

open Category _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor _root_.CategoryTheory.Functor MonoidalCategory Localization
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {C : Type*} [Category* C] [MonoidalCategory C] (W : MorphismProperty C)

/-- Object tensor for strict localization. -/
@[instance_reducible]
def strictTensor : StrictTensor W.Q where
  bij := (Construction.objEquiv W).bijective
  tensor X Y := W.Q.obj (X.as.obj ⊗ Y.as.obj)
  eqn _ _ := rfl

variable [W.IsMonoidal]

instance : MonoidalCategory W.Localization := W.strictTensor.monoidalCategory W
instance : W.Q.Monoidal := W.strictTensor.monoidal W
instance [BraidedCategory C] : BraidedCategory W.Localization :=
  W.strictTensor.braidedCategory W
instance [BraidedCategory C] : W.Q.Braided := W.strictTensor.braided W
instance [SymmetricCategory C] : SymmetricCategory W.Localization :=
  W.strictTensor.symmetricCategory W

lemma ε_Q : ε W.Q = 𝟙 _ := rfl
lemma η_Q : η W.Q = 𝟙 _ := rfl
lemma μ_Q (X Y) : μ W.Q X Y = 𝟙 _ := rfl
lemma δ_Q (X Y) : δ W.Q X Y = 𝟙 _ := rfl

lemma Q_map_tensor {X Y Z T : C} (f : X ⟶ Y) (g : Z ⟶ T) :
    W.Q.map (f ⊗ₘ g) = W.Q.map f ⊗ₘ W.Q.map g := by
  rw [map_tensor, W.μ_Q, W.δ_Q]
  erw [id_comp, comp_id]

lemma Q_map_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) :
    W.Q.map (X ◁ f) = W.Q.obj X ◁ W.Q.map f := by
  erw [map_whiskerLeft, μ_Q, δ_Q, id_comp, comp_id]

lemma Q_map_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) :
    W.Q.map (f ▷ Z) = W.Q.map f ▷ W.Q.obj Z := by
  erw [map_whiskerRight, μ_Q, δ_Q, id_comp, comp_id]

lemma Q_map_leftUnitor (X : C) :
    W.Q.map (λ_ X).hom =
      (λ_ (W.Q.obj X)).hom := by
  erw [map_leftUnitor, δ_Q, η_Q, id_whiskerRight, id_comp, id_comp]

lemma Q_mapIso_leftUnitor (X : C) :
    W.Q.mapIso (λ_ X) = λ_ (W.Q.obj X) :=
  Iso.ext (W.Q_map_leftUnitor X)

lemma Q_map_leftUnitor_inv (X : C) :
    W.Q.map (λ_ X).inv =
      (λ_ (W.Q.obj X)).inv :=
  congrArg Iso.inv (W.Q_mapIso_leftUnitor X)

lemma Q_map_rightUnitor (X : C) :
    W.Q.map (ρ_ X).hom =
      (ρ_ (W.Q.obj X)).hom := by
  erw [map_rightUnitor, δ_Q, η_Q, MonoidalCategory.whiskerLeft_id, id_comp, id_comp]

lemma Q_mapIso_rightUnitor (X : C) :
    W.Q.mapIso (ρ_ X) = ρ_ (W.Q.obj X) :=
  Iso.ext (W.Q_map_rightUnitor X)

lemma Q_map_rightUnitor_inv (X : C) :
    W.Q.map (ρ_ X).inv =
      (ρ_ (W.Q.obj X)).inv :=
  congrArg Iso.inv (W.Q_mapIso_rightUnitor X)

lemma Q_map_associator (X Y Z : C) :
    W.Q.map (α_ X Y Z).hom =
      (α_ (W.Q.obj X) (W.Q.obj Y) (W.Q.obj Z)).hom := by
  erw [map_associator, δ_Q, δ_Q, μ_Q, μ_Q, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    id_comp, id_comp, id_comp, comp_id]

lemma Q_mapIso_associator (X Y Z : C) :
    W.Q.mapIso (α_ X Y Z) = α_ (W.Q.obj X) (W.Q.obj Y) (W.Q.obj Z) :=
  Iso.ext (W.Q_map_associator X Y Z)

lemma Q_map_associator_inv (X Y Z : C) :
    W.Q.map (α_ X Y Z).inv =
      (α_ (W.Q.obj X) (W.Q.obj Y) (W.Q.obj Z)).inv :=
  congrArg Iso.inv (W.Q_mapIso_associator X Y Z)

lemma Q_map_braiding [BraidedCategory C] (X Y : C) :
    W.Q.map (β_ X Y).hom =
      (β_ (W.Q.obj X) (W.Q.obj Y)).hom := by
  erw [map_braiding, δ_Q, μ_Q, id_comp, comp_id]

lemma Q_mapIso_braiding [BraidedCategory C] (X Y : C) :
    W.Q.mapIso (β_ X Y) = β_ (W.Q.obj X) (W.Q.obj Y) :=
  Iso.ext (W.Q_map_braiding X Y)

lemma Q_map_braiding_inv [BraidedCategory C] (X Y : C) :
    W.Q.map (β_ X Y).inv =
      (β_ (W.Q.obj X) (W.Q.obj Y)).inv :=
  congrArg Iso.inv (W.Q_mapIso_braiding X Y)

end CategoryTheory.MorphismProperty

/-!
# Monoidal functors descending through localization

Application: the lift of a (braided) monoidal functor to the
strict monoidal localization is (braided) monoidal. This has
definitional structural maps on representatives, unlike the general
(up to iso) results in mathlib which we use to prove the laws.
-/

namespace CategoryTheory
open _root_.CategoryTheory

open Category _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Functor _root_.CategoryTheory.Functor Localization MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]

namespace Functor.Comparisons

variable {F : D ⥤ E} (p : F.Comparisons)
  (Q : C ⥤ D) [Q.Monoidal] (G : C ⥤ E) [G.Monoidal] (e : Q ⋙ F ≅ G)

/-- To test a monoidal structure one can precompose with a localization
surjective on objects. Supply the (prospective) monoidality squares
for the comparison isomorphism to an upstairs monoidal functor. -/
lemma lawful_of_localization (W : MorphismProperty C)
    [W.ContainsIdentities] [Q.IsLocalization W] (hs : Function.Surjective Q.obj)
    (hu : (p.unit.hom ≫ F.map (ε Q)) ≫ e.hom.app _ = ε G)
    (ht : ∀ X Y,
      ((p.tensor (Q.obj X) (Q.obj Y)).hom ≫ F.map (μ Q X Y)) ≫ e.hom.app _ =
      (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ G X Y) : p.Lawful := by
  let : Lifting Q W G F := ⟨e⟩
  let := Localization.Monoidal.functorMonoidalOfComp Q W F G
  have : e.hom.IsMonoidal := Localization.Monoidal.lifting_isMonoidal Q W F G
  apply p.lawful_of_monoidal
  · erw [← cancel_mono (F.map (ε Q)), ← cancel_mono (e.hom.app _), hu]
    exact NatTrans.IsMonoidal.unit (τ := e.hom)
  · intro X Y
    obtain ⟨X, rfl⟩ := hs X
    obtain ⟨Y, rfl⟩ := hs Y
    erw [← cancel_mono (F.map (μ Q X Y)), ← cancel_mono (e.hom.app _), ht]
    exact NatTrans.IsMonoidal.tensor (τ := e.hom) X Y

end Functor.Comparisons

namespace Localization.Construction
open _root_.CategoryTheory.Localization.Construction

variable {W : MorphismProperty C} (F : C ⥤ D) (h : W.IsInvertedBy F)

/-- The defining isomorphism of the lift (identity components). -/
def liftIso : W.Q ⋙ lift F h ≅ F :=
  NatIso.ofComponents (fun X => Iso.refl _) (by
    intro X Y f
    erw [Iso.refl_hom, Iso.refl_hom, comp_id, id_comp]
    have e := Functor.congr_hom (fac F h) f
    change _ = 𝟙 (F.obj X) ≫ F.map f ≫ 𝟙 (F.obj Y) at e
    erw [comp_id, id_comp] at e
    exact e)

omit [MonoidalCategory C] [MonoidalCategory D] in
lemma liftIso_hom_app (X : C) : (liftIso F h).hom.app X = 𝟙 (F.obj X) := rfl

omit [MonoidalCategory C] [MonoidalCategory D] in
lemma lift_map_Q {X Y : C} (f : X ⟶ Y) :
    (lift F h).map (W.Q.map f) = F.map f := by
  have e := (liftIso F h).hom.naturality f
  erw [liftIso_hom_app, liftIso_hom_app, comp_id, id_comp] at e
  exact e

variable [W.IsMonoidal]

section
variable [F.Monoidal]

@[instance_reducible]
def liftComparisons : (lift F h).Comparisons where
  unit := εIso F
  tensor X Y := μIso F X.as.obj Y.as.obj

instance : (lift F h).Monoidal :=
  (liftComparisons F h).monoidal (Comparisons.lawful_of_localization _ W.Q F (liftIso F h) W
    (objEquiv W).surjective
    (by erw [liftIso_hom_app, W.ε_Q, map_id, comp_id, comp_id]; rfl)
    (by
      intro X Y
      erw [liftIso_hom_app, liftIso_hom_app, liftIso_hom_app, W.μ_Q, map_id,
        comp_id, comp_id, id_tensorHom_id, id_comp]
      rfl))

lemma lift_ε : ε (lift F h) = ε F := rfl
lemma lift_η : η (lift F h) = η F := rfl
lemma lift_μ (X Y) : μ (lift F h) (W.Q.obj X) (W.Q.obj Y) = μ F X Y := rfl
lemma lift_δ (X Y) : δ (lift F h) (W.Q.obj X) (W.Q.obj Y) = δ F X Y := rfl

instance : (liftIso F h).hom.IsMonoidal where
  unit := by erw [comp_ε, liftIso_hom_app, comp_id, W.ε_Q, map_id, comp_id, lift_ε]
  tensor X Y := by
    erw [comp_μ, liftIso_hom_app, liftIso_hom_app, liftIso_hom_app, comp_id,
      id_tensorHom_id, id_comp, W.μ_Q, map_id, comp_id, lift_μ]

end

instance [BraidedCategory C] [BraidedCategory D] [F.Braided] : (lift F h).Braided where
  braided X Y := by
    obtain ⟨X, rfl⟩ := W.strictTensor.bij.surjective X
    obtain ⟨Y, rfl⟩ := W.strictTensor.bij.surjective Y
    erw [← W.Q_map_braiding, lift_map_Q]
    exact F.braidedLaw X Y

end Localization.Construction

end CategoryTheory

end OAI.NumberTheory.BirchSwinnertonDyer
