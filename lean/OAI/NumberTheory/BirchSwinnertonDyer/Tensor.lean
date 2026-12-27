module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Localization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Serre.Lift
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Localization.Linear


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category MonoidalCategory
open _root_.CategoryTheory.Functor CategoryTheory.Functor
open BSD.SharedCat

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

namespace CategoryTheory.ObjectProperty
open _root_.CategoryTheory.ObjectProperty

variable (P : ObjectProperty C)

/-- The monoidal lift to a full subcategory, strict on structural data. -/
instance [P.IsMonoidal] (F : D ⥤ C) [F.Monoidal] (h : ∀ X, P (F.obj X)) :
    (P.lift F h).Monoidal :=
  CoreMonoidal.toMonoidal {
    εIso := P.isoMk (Monoidal.εIso F)
    μIso X Y := P.isoMk (Monoidal.μIso F X Y)
    μIso_hom_natural_left f Y := P.ι.map_injective (LaxMonoidal.μ_natural_left F f Y)
    μIso_hom_natural_right X f := P.ι.map_injective (LaxMonoidal.μ_natural_right F X f)
    associativity X Y Z := P.ι.map_injective (LaxMonoidal.associativity F X Y Z)
    left_unitality X := P.ι.map_injective (LaxMonoidal.left_unitality F X)
    right_unitality X := P.ι.map_injective (LaxMonoidal.right_unitality F X)
  }

instance [P.IsMonoidal] [BraidedCategory C] [BraidedCategory D]
    (F : D ⥤ C) [F.Braided] (h : ∀ X, P (F.obj X)) :
    (P.lift F h).Braided where
  braided X Y := P.ι.map_injective (F.braidedLaw X Y)

/-- Stable under both tensor actions. -/
class TensorIdeal : Prop where
  left (X Y : C) (h : P Y) : P (X ⊗ Y)
  right (X Y : C) (h : P X) : P (X ⊗ Y)

lemma TensorIdeal.of_left [BraidedCategory C] [P.IsClosedUnderIsomorphisms]
    (h : ∀ X Y, P Y → P (X ⊗ Y)) : P.TensorIdeal :=
  ⟨h, fun X Y hX => P.prop_of_iso (β_ Y X) (h Y X hX)⟩

variable [Abelian C] [P.IsSerreClass]

open BSD.SharedCat.Serre

instance [TensorExact C] [P.TensorIdeal] : P.isoModSerre.IsMonoidal where
  whiskerLeft X _ _ f hf :=
    (descends_iff ..).mp (descends_of_exact P P (tensorLeft X) (TensorIdeal.left X)) f hf
  whiskerRight f hf Y :=
    (descends_iff ..).mp
      (descends_of_exact P P (tensorRight Y) (fun X => TensorIdeal.right X Y)) f hf

end CategoryTheory.ObjectProperty

namespace BSD.SharedCat

open _root_.CategoryTheory.Functor.Monoidal CategoryTheory.Functor.Monoidal
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

section Reflect
variable (F : C ⥤ D) [F.Monoidal]

lemma TensorFlat.reflect [PreservesFiniteLimits F] [ReflectsFiniteLimits F]
    (X : C) [TensorFlat (F.obj X)] : TensorFlat X where
  leftLim :=
    letI := preservesFiniteLimits_of_natIso (commTensorLeft F X)
    preservesFiniteLimits_of_reflects_of_preserves _ F
  rightLim :=
    letI := preservesFiniteLimits_of_natIso (commTensorRight F X)
    preservesFiniteLimits_of_reflects_of_preserves _ F

lemma TensorRightExact.reflect [PreservesFiniteColimits F] [ReflectsFiniteColimits F]
    [TensorRightExact D] : TensorRightExact C where
  leftColim X :=
    letI := preservesFiniteColimits_of_natIso (commTensorLeft F X)
    preservesFiniteColimits_of_reflects_of_preserves _ F
  rightColim X :=
    letI := preservesFiniteColimits_of_natIso (commTensorRight F X)
    preservesFiniteColimits_of_reflects_of_preserves _ F

lemma TensorExact.reflect [PreservesFiniteLimits F] [ReflectsFiniteLimits F]
    [PreservesFiniteColimits F] [ReflectsFiniteColimits F]
    [TensorExact D] : TensorExact C where
  toTensorRightExact := TensorRightExact.reflect F
  flat := fun _ => TensorFlat.reflect F _

end Reflect

section

variable (P : ObjectProperty C) [P.IsMonoidal]

lemma TensorFlat.fullSubcategory [PreservesFiniteLimits P.ι]
    (X : P.FullSubcategory) [TensorFlat X.obj] : TensorFlat X :=
  @TensorFlat.reflect _ _ _ _ _ _ P.ι _ _ _ X (inferInstanceAs (TensorFlat X.obj))

instance [PreservesFiniteColimits P.ι] [TensorRightExact C] :
    TensorRightExact P.FullSubcategory :=
  TensorRightExact.reflect P.ι

instance [PreservesFiniteLimits P.ι] [PreservesFiniteColimits P.ι] [TensorExact C] :
    TensorExact P.FullSubcategory :=
  TensorExact.reflect P.ι

end

/-- Tensor-left respects isomorphisms in its parameter. -/
def tensorLeftIso {X Y : C} (e : X ≅ Y) : tensorLeft X ≅ tensorLeft Y :=
  (curriedTensor C).mapIso e

/-- Tensor-right respects isomorphisms in its parameter. -/
def tensorRightIso {X Y : C} (e : X ≅ Y) : tensorRight X ≅ tensorRight Y :=
  (curriedTensor C).flip.mapIso e

lemma TensorFlat.of_iso {X Y : C} (e : X ≅ Y) [TensorFlat X] : TensorFlat Y :=
  ⟨preservesFiniteLimits_of_natIso (tensorLeftIso e),
    preservesFiniteLimits_of_natIso (tensorRightIso e)⟩

variable [Abelian C] (P : ObjectProperty C) [P.IsSerreClass]

section
open ObjectProperty.SerreClassLocalization

variable [Abelian D] (Q : C ⥤ D) [Q.IsLocalization P.isoModSerre] [Q.Additive] [Q.Monoidal]

include P Q

lemma TensorFlat.descend (X : C) [TensorFlat X] : TensorFlat (Q.obj X) :=
  letI := preservesFiniteLimits Q P
  ⟨(preservesFiniteLimits_comp_iff Q P _).mp
    (preservesFiniteLimits_of_natIso (commTensorLeft Q X).symm),
   (preservesFiniteLimits_comp_iff Q P _).mp
    (preservesFiniteLimits_of_natIso (commTensorRight Q X).symm)⟩

lemma TensorRightExact.descend [TensorRightExact C] : TensorRightExact D :=
  letI := preservesFiniteColimits Q P
  letI := Localization.essSurj Q P.isoModSerre
  { leftColim := fun X =>
      letI := (preservesFiniteColimits_comp_iff Q P _).mp
        (preservesFiniteColimits_of_natIso (commTensorLeft Q (Q.objPreimage X)).symm)
      preservesFiniteColimits_of_natIso (tensorLeftIso (Q.objObjPreimageIso X))
    rightColim := fun X =>
      letI := (preservesFiniteColimits_comp_iff Q P _).mp
        (preservesFiniteColimits_of_natIso (commTensorRight Q (Q.objPreimage X)).symm)
      preservesFiniteColimits_of_natIso (tensorRightIso (Q.objObjPreimageIso X)) }

lemma TensorExact.descend [TensorExact C] : TensorExact D where
  toTensorRightExact := TensorRightExact.descend P Q
  flat X :=
    letI := Localization.essSurj Q P.isoModSerre
    letI := TensorFlat.descend P Q (Q.objPreimage X)
    TensorFlat.of_iso (Q.objObjPreimageIso X)

end

instance [P.isoModSerre.IsMonoidal] [TensorRightExact C] :
    TensorRightExact P.isoModSerre.Localization :=
  TensorRightExact.descend P P.isoModSerre.Q

instance [P.isoModSerre.IsMonoidal] [TensorExact C] :
    TensorExact P.isoModSerre.Localization :=
  TensorExact.descend P P.isoModSerre.Q

end BSD.SharedCat

namespace CategoryTheory

open Functor.Monoidal

variable [Preadditive C] [Preadditive D]
  (Q : C ⥤ D) (W : MorphismProperty C) [Q.IsLocalization W]
  [MonoidalPreadditive C] [Q.Monoidal]

include Q W in
lemma MonoidalPreadditive.of_isLocalization [W.HasLeftCalculusOfFractions] [Q.Additive] :
    MonoidalPreadditive D := by
  let := Localization.essSurj Q W
  have (X : D) : (tensorLeft X).Additive := by
    have : (tensorLeft (Q.obj (Q.objPreimage X))).Additive :=
      (Localization.functor_additive_iff Q W _).mpr (additive_of_iso (commTensorLeft Q _).symm)
    exact additive_of_iso (tensorLeftIso (Q.objObjPreimageIso X))
  have (X : D) : (tensorRight X).Additive := by
    have : (tensorRight (Q.obj (Q.objPreimage X))).Additive :=
      (Localization.functor_additive_iff Q W _).mpr (additive_of_iso (commTensorRight Q _).symm)
    exact additive_of_iso (tensorRightIso (Q.objObjPreimageIso X))
  exact {
    whiskerLeft_zero := fun {X _ _} => (tensorLeft X).map_zero _ _
    zero_whiskerRight := fun {X _ _} => (tensorRight X).map_zero _ _
    whiskerLeft_add := fun {X _ _} _ _ => (tensorLeft X).map_add
    add_whiskerRight := fun {X _ _} _ _ => (tensorRight X).map_add }

instance [Preadditive W.Localization] [W.Q.Additive] [W.IsMonoidal]
    [W.HasLeftCalculusOfFractions] : MonoidalPreadditive W.Localization :=
  .of_isLocalization W.Q W

variable (R : Type*) [Ring R] [Linear R C] [Linear R D] [MonoidalPreadditive D]
  [MonoidalLinear R C] [Q.Linear R]

include Q W in
lemma MonoidalLinear.of_isLocalization : MonoidalLinear R D := by
  let := Localization.essSurj Q W
  have (X : D) : (tensorLeft X).Linear R := by
    have : (tensorLeft (Q.obj (Q.objPreimage X))).Linear R :=
      (Localization.functor_linear_iff Q W R (Q ⋙ _) _).mp
        (linear_of_iso R (commTensorLeft Q (Q.objPreimage X)).symm)
    exact linear_of_iso R (tensorLeftIso (Q.objObjPreimageIso X))
  have (X : D) : (tensorRight X).Linear R := by
    have : (tensorRight (Q.obj (Q.objPreimage X))).Linear R :=
      (Localization.functor_linear_iff Q W R (Q ⋙ _) _).mp
        (linear_of_iso R (commTensorRight Q (Q.objPreimage X)).symm)
    exact linear_of_iso R (tensorRightIso (Q.objObjPreimageIso X))
  exact ⟨fun X _ _ r f => (tensorLeft X).map_smul r f,
    fun r _ _ f X => (tensorRight X).map_smul r f⟩

instance [Preadditive W.Localization] [W.Q.Additive] [W.IsMonoidal]
    [MonoidalPreadditive W.Localization] : MonoidalLinear R W.Localization :=
  .of_isLocalization W.Q W R

end CategoryTheory

namespace BSD.SharedCat.Serre

variable [Abelian C] (P : ObjectProperty C) [P.IsSerreClass]
  [P.isoModSerre.IsMonoidal]
variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal]

instance (hF : P.isoModSerre.IsInvertedBy F) (hG : P.isoModSerre.IsInvertedBy G)
    (α : F ⟶ G) [α.IsMonoidal] : (liftNatTrans P hF hG α).IsMonoidal where
  unit := NatTrans.IsMonoidal.unit (τ := α)
  tensor X Y := NatTrans.IsMonoidal.tensor (τ := α) X.as.obj Y.as.obj

instance (hF : P.isoModSerre.IsInvertedBy F) (hG : P.isoModSerre.IsInvertedBy G)
    (α : F ≅ G) [α.hom.IsMonoidal] : (liftNatIso P hF hG α).hom.IsMonoidal :=
  inferInstanceAs (liftNatTrans P hF hG α.hom).IsMonoidal

instance (hF : P.isoModSerre.IsInvertedBy F) : (facIso P hF).hom.IsMonoidal :=
  inferInstanceAs (Localization.Construction.liftIso F hF).hom.IsMonoidal

namespace Descends

open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open Localization.Construction

variable {P} [Abelian D] {P' : ObjectProperty D} [P'.IsSerreClass]
  [P'.isoModSerre.IsMonoidal] (h : Descends P P' F)

lemma ε_lower : ε h.lower = P'.isoModSerre.Q.map (ε F) := by
  unfold lower
  erw [lift_ε, comp_ε, MorphismProperty.ε_Q, id_comp]

lemma η_lower : η h.lower = P'.isoModSerre.Q.map (η F) := by
  unfold lower
  erw [lift_η, comp_η, MorphismProperty.η_Q, comp_id]

lemma μ_lower (X Y : C) :
    μ h.lower (P.isoModSerre.Q.obj X) (P.isoModSerre.Q.obj Y) =
      P'.isoModSerre.Q.map (μ F X Y) := by
  unfold lower
  erw [lift_μ, comp_μ, MorphismProperty.μ_Q, id_comp]

lemma δ_lower (X Y : C) :
    δ h.lower (P.isoModSerre.Q.obj X) (P.isoModSerre.Q.obj Y) =
      P'.isoModSerre.Q.map (δ F X Y) := by
  unfold lower
  erw [lift_δ, comp_δ, MorphismProperty.δ_Q, comp_id]

end Descends

end BSD.SharedCat.Serre

end OAI.NumberTheory.BirchSwinnertonDyer
