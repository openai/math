module

/-
Parts of the instance proofs for Ind adapt (with changes)
Mathlib.CategoryTheory.{Preadditive,Abelian}.Indization;
also routine instance reuses the small-category proof from
Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Indization.
Credit notice for the Mathlib sources only (not authorship of this file):
Copyright (c) 2025 Markus Himmel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel

See license copy at `LICENSE` at the repository root.
-/

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Indization

/-!
# Ind and Pro categories of a general abelian category

We use `CategoryTheory.Ind C` and `OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Pro C = (Ind Cᵒᵖ)ᵒᵖ`, for
a category `C` with morphism universe `v`. Objects are (co)filtered diagrams
with `v`-small indexing category (up to equivalence of categories).

This file generalizes the Preadditive, Abelian instances in
`Mathlib.CategoryTheory.Abelian.Indization` from a small abelian category
to an arbitrary abelian category, so in particular we can iterate Ind/Pro.

**Instance policy:** always import this file if using the abelian structure
of an ind-category, *including of a small category*. The corresponding
preadditive instance for small categories in the current Mathlib pin is
not definitionally equal; the generalized instance here takes priority over it
and is used consistently throughout this project.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace CategoryTheory.Ind
open _root_.CategoryTheory _root_.CategoryTheory.Ind
open CategoryTheory Limits Abelian

universe v u
variable {C : Type u} [Category.{v} C]

/-- The embedding into presheaves is the restricted Yoneda functor, objectwise. -/
@[expose]
def restrictionIso (X : Ind C) :
    Ind.yoneda.op ⋙ CategoryTheory.yoneda.obj X ≅ (Ind.inclusion C).obj X :=
  NatIso.ofComponents (fun A =>
    (Ind.inclusion.fullyFaithful.homEquiv.trans <|
      ((yonedaCompInclusion.app A.unop).homCongr (Iso.refl _)).trans yonedaEquiv).toIso) (by
    intro A B f
    apply ConcreteCategory.hom_ext
    intro g
    change yonedaEquiv (yonedaCompInclusion.inv.app B.unop ≫
        (Ind.inclusion C).map (Ind.yoneda.map f.unop ≫ g) ≫ 𝟙 _) =
      ((Ind.inclusion C).obj X).map f (yonedaEquiv (yonedaCompInclusion.inv.app A.unop ≫
        (Ind.inclusion C).map g ≫ 𝟙 _))
    rw [yonedaEquiv_naturality', Functor.map_comp]
    simpa only [Category.comp_id, Category.assoc, Functor.comp_map] using
      congrArg yonedaEquiv (yonedaCompInclusion.inv.naturality_assoc f.unop
        ((Ind.inclusion C).map g)).symm)

instance (X : Ind C) : PreservesFiniteLimits ((Ind.inclusion C).obj X) := by
  have := preservesFiniteLimits_op (Ind.yoneda (C := C))
  exact preservesFiniteLimits_of_natIso X.restrictionIso

attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts in
/-- Implementation of the Preadditive instance. -/
@[instance_reducible]
def preadditive [Preadditive C] [HasFiniteColimits C] :
    Preadditive (Ind C) := Classical.choice -- keep private kernel defeq cheap
  ⟨Preadditive.ofFullyFaithful
    (((Functor.FullyFaithful.ofFullyFaithful
      (ObjectProperty.lift _ (Ind.inclusion C)
        (fun _ => (leftExactFunctor_iff _).mpr inferInstance))).comp
      (AddCommGrpCat.leftExactFunctorForgetEquivalence _).symm.fullyFaithfulFunctor).comp
       (ObjectProperty.fullyFaithfulι _))⟩

instance (priority := 1100) [Preadditive C] [HasFiniteColimits C] :
    Preadditive (Ind C) := preadditive

instance (priority := 1100) [Preadditive C] [HasFiniteColimits C] :
    HasFiniteBiproducts (Ind C) :=
  HasFiniteBiproducts.of_hasFiniteCoproducts

-- Following the small-category argument of Markus Himmel
-- (Mathlib.CategoryTheory.Abelian.Indization).
instance (priority := 1100) abelian [Abelian C] : Abelian (Ind C) := by
  have {X Y : Ind C} (f : X ⟶ Y) : IsIso (coimageImageComparison f) := by
    obtain ⟨I, _, _, F, G, φ, ⟨e⟩⟩ := Ind.exists_nonempty_arrow_mk_iso_ind_lim (f := f)
    refine (Arrow.isIso_iff_isIso_of_isIso
      (coimageImageComparisonFunctor.mapIso e).hom).mpr ?_
    refine (Arrow.isIso_iff_isIso_of_isIso
      (PreservesCoimageImageComparison.iso (Ind.lim I) φ).inv).mpr ?_
    infer_instance
  exact Abelian.ofCoimageImageComparisonIsIso

instance (priority := 1100) {C : Type u} [SmallCategory C] [Abelian C] :
    IsGrothendieckAbelian.{u} (Ind C) where
  hasSeparator := ⟨⟨_, Ind.isSeparator_range_yoneda⟩⟩

instance [Abelian C] : (Ind.yoneda (C := C)).Additive :=
  Functor.additive_of_preserves_binary_products _

end CategoryTheory.Ind

namespace BSD.SharedCat
open _root_.CategoryTheory CategoryTheory Limits

universe v u

/-- The category of `v`-small pro-objects. -/
abbrev Pro (C : Type u) [Category.{v} C] := (Ind Cᵒᵖ)ᵒᵖ

namespace Pro

variable {C : Type u} [Category.{v} C]

/-- Embedding of the constant objects into the pro-category. -/
@[expose]
protected def const : C ⥤ Pro C := Ind.yoneda.rightOp

instance : (Pro.const (C := C)).Full :=
  inferInstanceAs (Ind.yoneda (C := Cᵒᵖ)).rightOp.Full

instance : (Pro.const (C := C)).Faithful :=
  inferInstanceAs (Ind.yoneda (C := Cᵒᵖ)).rightOp.Faithful

instance : PreservesColimits (Pro.const (C := C)) :=
  preservesColimits_rightOp _

instance : PreservesFiniteLimits (Pro.const (C := C)) :=
  preservesFiniteLimits_rightOp _

instance [Abelian C] : (Pro.const (C := C)).Additive :=
  Functor.additive_of_preserves_binary_products _

end Pro
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
