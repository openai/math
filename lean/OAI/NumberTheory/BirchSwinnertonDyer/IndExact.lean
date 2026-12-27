module

/-
Parts of this file (especially the hasPresentation lemmas
and limCompIso) adapt (with changes)
Mathlib.CategoryTheory.Limits.Indization.Category.
Credit notice for the Mathlib source only (not authorship of this file):
Copyright (c) 2024 Markus Himmel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel

See license copy at `LICENSE` at the repository root.
-/

public import OAI.NumberTheory.BirchSwinnertonDyer.Map

/-!
# Exactness on ind- and pro-categories

An extension to the ind-category preserves finite colimits whenever
its restriction to constants does, and similarly for finite limits under AB5.
In particular `Ind.map` preserves these exactness properties.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe v u

namespace CategoryTheory.Ind
open _root_.CategoryTheory.Ind

variable {C : Type u} [Category.{v} C]

/-- A simultaneous presentation of a diagram. -/
def HasPresentation {J : Type*} [Category* J] (F : J ⥤ Ind C) : Prop :=
  ∃ (I : Type v) (_ : SmallCategory I) (_ : IsFiltered I)
    (G : J ⥤ (I ⥤ C)), Nonempty (F ≅ G ⋙ Ind.lim I)

-- From Markus Himmel's arguments in Mathlib.CategoryTheory.Limits.Indization.Category.
theorem hasPresentation_discrete {α : Type v} (F : Discrete α ⥤ Ind C) :
    HasPresentation F := by
  let I : α → Type v := fun a => (F.obj ⟨a⟩).presentation.I
  let G : Discrete α ⥤ ((∀ a, I a) ⥤ C) :=
    Discrete.functor (fun a => Pi.eval I a ⋙ (F.obj ⟨a⟩).presentation.F)
  refine ⟨_, inferInstance, inferInstance, G, ⟨(Discrete.natIso (fun a => ?_)).symm⟩⟩
  refine (Functor.Final.colimitIso (Pi.eval I a.as)
    ((F.obj a).presentation.F ⋙ Ind.yoneda)) ≪≫ ?_
  exact colimitPresentationCompYoneda _

theorem hasPresentation_pair (F : WalkingParallelPair ⥤ Ind C) :
    HasPresentation F := by
  obtain ⟨P⟩ := nonempty_indParallelPairPresentation (F.obj .zero).2
    (F.obj .one).2 ((Ind.inclusion _).map (F.map WalkingParallelPairHom.left))
    ((Ind.inclusion _).map (F.map WalkingParallelPairHom.right))
  exact ⟨_, inferInstance, inferInstance, _,
    ⟨diagramIsoParallelPair _ ≪≫ P.parallelPairIsoParallelPairCompIndYoneda⟩⟩

section

variable {D : Type*} [Category* D] [HasFilteredColimitsOfSize.{v, v} D]
    (H : Ind C ⥤ D) [PreservesFilteredColimitsOfSize.{v, v} H]

open _root_.CategoryTheory.Functor in
/-- Compatibility of an extension with taking the formal colimit. -/
def limCompIso (I : Type v) [SmallCategory I] [IsFiltered I] :
    Ind.lim I ⋙ H ≅ (whiskeringRight I C D).obj (Ind.yoneda ⋙ H) ⋙ colim :=
  isoWhiskerLeft ((whiskeringRight I C (Ind C)).obj Ind.yoneda) (preservesColimitNatIso H) ≪≫
    isoWhiskerRight (whiskeringRightObjCompIso Ind.yoneda H) colim

section Limits

variable [AB5OfSize.{v, v} D]

theorem preservesLimitsOfShape_of_yoneda_comp
    {J : Type*} [SmallCategory J] [FinCategory J]
    [HasLimitsOfShape J C] [HasLimitsOfShape J D]
    [PreservesLimitsOfShape J (Ind.yoneda ⋙ H)]
    (p : ∀ F : J ⥤ Ind C, HasPresentation F) :
    PreservesLimitsOfShape J H where
  preservesLimit {F} := by
    obtain ⟨I, _, _, G, ⟨e⟩⟩ := p F
    have : PreservesLimitsOfShape J (Ind.lim I ⋙ H) :=
      preservesLimitsOfShape_of_natIso (limCompIso H I).symm
    have : PreservesLimit (G ⋙ Ind.lim I) H :=
      preservesLimit_of_preserves_limit_cone
        (isLimitOfPreserves (Ind.lim I) (limit.isLimit G))
        (isLimitOfPreserves (Ind.lim I ⋙ H) (limit.isLimit G))
    exact preservesLimit_of_iso_diagram H e.symm

theorem preservesFiniteProducts_of_yoneda_comp
    [HasFiniteProducts C] [HasFiniteProducts D]
    [PreservesFiniteProducts (Ind.yoneda ⋙ H)] :
    PreservesFiniteProducts H where
  preserves n := by
    have : PreservesLimitsOfShape (Discrete (ULift.{v} (Fin n))) H :=
      preservesLimitsOfShape_of_yoneda_comp H hasPresentation_discrete
    exact preservesLimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift) H

theorem preservesFiniteLimits_of_yoneda_comp
    [HasFiniteLimits C] [HasFiniteLimits D]
    [PreservesFiniteLimits (Ind.yoneda ⋙ H)] :
    PreservesFiniteLimits H :=
  have : PreservesFiniteProducts H := preservesFiniteProducts_of_yoneda_comp H
  have : PreservesLimitsOfShape WalkingParallelPair H :=
    preservesLimitsOfShape_of_yoneda_comp H hasPresentation_pair
  preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts H

end Limits

section Colimits

theorem preservesColimitsOfShape_of_yoneda_comp
    {J : Type*} [SmallCategory J] [FinCategory J]
    [HasColimitsOfShape J C] [HasColimitsOfShape J D]
    [PreservesColimitsOfShape J (Ind.yoneda ⋙ H)]
    (p : ∀ F : J ⥤ Ind C, HasPresentation F) :
    PreservesColimitsOfShape J H where
  preservesColimit {F} := by
    obtain ⟨I, _, _, G, ⟨e⟩⟩ := p F
    have : PreservesColimitsOfShape J (Ind.lim I ⋙ H) :=
      preservesColimitsOfShape_of_natIso (limCompIso H I).symm
    have : PreservesColimit (G ⋙ Ind.lim I) H :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves (Ind.lim I) (colimit.isColimit G))
        (isColimitOfPreserves (Ind.lim I ⋙ H) (colimit.isColimit G))
    exact preservesColimit_of_iso_diagram H e.symm

theorem preservesFiniteCoproducts_of_yoneda_comp
    [HasFiniteCoproducts C] [HasFiniteCoproducts D]
    [PreservesFiniteCoproducts (Ind.yoneda ⋙ H)] :
    PreservesFiniteCoproducts H where
  preserves n := by
    have : PreservesColimitsOfShape (Discrete (ULift.{v} (Fin n))) H :=
      preservesColimitsOfShape_of_yoneda_comp H hasPresentation_discrete
    exact preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift) H

theorem preservesFiniteColimits_of_yoneda_comp
    [HasFiniteColimits C] [HasFiniteColimits D]
    [PreservesFiniteColimits (Ind.yoneda ⋙ H)] :
    PreservesFiniteColimits H :=
  have : PreservesFiniteCoproducts H := preservesFiniteCoproducts_of_yoneda_comp H
  have : PreservesColimitsOfShape WalkingParallelPair H :=
    preservesColimitsOfShape_of_yoneda_comp H hasPresentation_pair
  preservesFiniteColimits_of_preservesCoequalizers_and_finiteCoproducts H

end Colimits

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts in
theorem additive_of_yoneda_comp
    [Abelian C] [Abelian D]
    [(Ind.yoneda ⋙ H).Additive] : H.Additive :=
  have : PreservesFiniteCoproducts H := preservesFiniteCoproducts_of_yoneda_comp H
  Functor.additive_of_preservesBinaryBiproducts _

variable (F : C ⥤ D)

instance [HasFiniteLimits C] [HasFiniteLimits D] [AB5OfSize.{v, v} D]
    [PreservesFiniteLimits F] : PreservesFiniteLimits (extension F) :=
  have := preservesFiniteLimits_of_natIso (yonedaCompExtensionIso F).symm
  preservesFiniteLimits_of_yoneda_comp _

instance [HasFiniteColimits C] [HasFiniteColimits D]
    [PreservesFiniteColimits F] : PreservesFiniteColimits (extension F) :=
  have := preservesFiniteColimits_of_natIso (yonedaCompExtensionIso F).symm
  preservesFiniteColimits_of_yoneda_comp _

instance [Abelian C] [Abelian D] [F.Additive] : (extension F).Additive :=
  have := Functor.additive_of_iso (yonedaCompExtensionIso F).symm
  additive_of_yoneda_comp _

end

section Map

variable {D : Type*} [Category.{v} D] (F : C ⥤ D)

instance [HasFiniteLimits C] [HasFiniteLimits D]
    [PreservesFiniteLimits F] : PreservesFiniteLimits (Ind.map F) :=
  have := preservesFiniteLimits_of_natIso (yonedaCompMapIso F).symm
  preservesFiniteLimits_of_yoneda_comp _

instance [HasFiniteColimits C] [HasFiniteColimits D]
    [PreservesFiniteColimits F] : PreservesFiniteColimits (Ind.map F) :=
  have := preservesFiniteColimits_of_natIso (yonedaCompMapIso F).symm
  preservesFiniteColimits_of_yoneda_comp _

instance [Abelian C] [Abelian D] [F.Additive] : (Ind.map F).Additive :=
  have := Functor.additive_of_iso (yonedaCompMapIso F).symm
  additive_of_yoneda_comp _

end Map

end CategoryTheory.Ind

namespace BSD.SharedCat

section

/- AB5 transfers to AB5-star under opposites, and conversely. -/

variable (J C : Type*) [Category* J] [Category* C]

private def colimLimIso [HasColimitsOfShape Jᵒᵖ C] [HasLimitsOfShape J Cᵒᵖ] :
    (Functor.leftOpRightOpEquiv J C).symm.leftOp.functor ⋙ colim ≅ lim.leftOp :=
  NatIso.ofComponents (fun F => colimitLeftOpIsoUnopLimit F.unop) (by
    intro F G f
    change colimMap (NatTrans.leftOp f.unop) ≫ (colimitLeftOpIsoUnopLimit G.unop).hom =
      (colimitLeftOpIsoUnopLimit F.unop).hom ≫ (limMap f.unop).unop
    apply colimit.hom_ext
    intro j
    simp
    exact congrArg Quiver.Hom.unop (limMap_π f.unop j.unop).symm)

theorem exactLimits_op [HasColimitsOfShape Jᵒᵖ C] [HasLimitsOfShape J Cᵒᵖ]
    [HasExactColimitsOfShape Jᵒᵖ C] :
    HasExactLimitsOfShape J Cᵒᵖ :=
  have := preservesFiniteLimits_of_natIso (colimLimIso J C)
  ⟨preservesFiniteColimits_of_leftOp _⟩

private def colimLimIso' [HasLimitsOfShape Jᵒᵖ C] [HasColimitsOfShape J Cᵒᵖ] :
    colim.leftOp ≅ (Functor.leftOpRightOpEquiv J C).symm.leftOp.functor ⋙ lim :=
  NatIso.ofComponents (fun F => (limitLeftOpIsoUnopColimit F.unop).symm) (by
    intro F G f
    change (colimMap f.unop).unop ≫ (limitLeftOpIsoUnopColimit G.unop).inv =
      (limitLeftOpIsoUnopColimit F.unop).inv ≫ limMap (NatTrans.leftOp f.unop)
    apply limit.hom_ext
    intro j
    simp
    exact congrArg Quiver.Hom.unop (ι_colimMap f.unop j.unop))

theorem exactColimits_op [HasLimitsOfShape Jᵒᵖ C] [HasColimitsOfShape J Cᵒᵖ]
    [HasExactLimitsOfShape Jᵒᵖ C] :
    HasExactColimitsOfShape J Cᵒᵖ :=
  have := preservesFiniteColimits_of_natIso (colimLimIso' J C).symm
  ⟨preservesFiniteLimits_of_leftOp _⟩

instance [HasFilteredColimitsOfSize.{v, u} C] [AB5OfSize.{v, u} C] :
    AB5StarOfSize.{v, u} Cᵒᵖ where
  ofShape _ _ _ := exactLimits_op _ C

instance [HasCofilteredLimitsOfSize.{v, u} C] [AB5StarOfSize.{v, u} C] :
    AB5OfSize.{v, u} Cᵒᵖ where
  ofShape _ _ _ := exactColimits_op _ C

end

namespace Pro

variable {C : Type u} [Category.{v} C]

section

variable {D : Type*} [Category* D] [HasCofilteredLimitsOfSize.{v, v} D]
    (H : Pro C ⥤ D) [PreservesCofilteredLimitsOfSize.{v, v} H]

local instance : PreservesFilteredColimitsOfSize.{v, v} H.rightOp :=
  ⟨fun _ => preservesColimitsOfShape_rightOp _ _⟩

theorem preservesFiniteLimits_of_const_comp [HasFiniteLimits C] [HasFiniteLimits D]
    [PreservesFiniteLimits (Pro.const ⋙ H)] :
    PreservesFiniteLimits H :=
  have : PreservesFiniteColimits (Ind.yoneda ⋙ H.rightOp) :=
    preservesFiniteColimits_op (Pro.const ⋙ H)
  have := Ind.preservesFiniteColimits_of_yoneda_comp H.rightOp
  preservesFiniteLimits_of_rightOp H

theorem preservesFiniteColimits_of_const_comp [AB5StarOfSize.{v, v} D]
    [HasFiniteColimits C] [HasFiniteColimits D]
    [PreservesFiniteColimits (Pro.const ⋙ H)] :
    PreservesFiniteColimits H :=
  have : PreservesFiniteLimits (Ind.yoneda ⋙ H.rightOp) :=
    preservesFiniteLimits_op (Pro.const ⋙ H)
  have := Ind.preservesFiniteLimits_of_yoneda_comp H.rightOp
  preservesFiniteColimits_of_rightOp H

theorem additive_of_const_comp [Abelian C] [Abelian D]
    [(Pro.const ⋙ H).Additive] : H.Additive :=
  have : (Ind.yoneda ⋙ H.rightOp).Additive := inferInstanceAs (Pro.const ⋙ H).op.Additive
  have := Ind.additive_of_yoneda_comp H.rightOp
  inferInstanceAs H.rightOp.leftOp.Additive

variable (F : C ⥤ D)

instance [HasFiniteLimits C] [HasFiniteLimits D]
    [PreservesFiniteLimits F] : PreservesFiniteLimits (extension F) :=
  have := preservesFiniteLimits_of_natIso (constCompExtensionIso F).symm
  preservesFiniteLimits_of_const_comp _

instance [HasFiniteColimits C] [HasFiniteColimits D] [AB5StarOfSize.{v, v} D]
    [PreservesFiniteColimits F] : PreservesFiniteColimits (extension F) :=
  have := preservesFiniteColimits_of_natIso (constCompExtensionIso F).symm
  preservesFiniteColimits_of_const_comp _

instance [Abelian C] [Abelian D] [F.Additive] : (extension F).Additive :=
  have := Functor.additive_of_iso (constCompExtensionIso F).symm
  additive_of_const_comp _

end

section Map

variable {D : Type*} [Category.{v} D] (F : C ⥤ D)

instance [HasFiniteLimits C] [HasFiniteLimits D]
    [PreservesFiniteLimits F] : PreservesFiniteLimits (Pro.map F) :=
  have := preservesFiniteLimits_of_natIso (constCompMapIso F).symm
  preservesFiniteLimits_of_const_comp _

instance [HasFiniteColimits C] [HasFiniteColimits D]
    [PreservesFiniteColimits F] : PreservesFiniteColimits (Pro.map F) :=
  have := preservesFiniteColimits_of_natIso (constCompMapIso F).symm
  preservesFiniteColimits_of_const_comp _

instance [Abelian C] [Abelian D] [F.Additive] : (Pro.map F).Additive :=
  have := Functor.additive_of_iso (constCompMapIso F).symm
  additive_of_const_comp _

end Map

end Pro
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
