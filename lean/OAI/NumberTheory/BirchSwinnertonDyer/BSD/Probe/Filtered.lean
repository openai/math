module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Filtered colimits of reduced sheaves
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.Probe

universe u v w
variable {P : Probe.{u}}

private theorem fullAB5 : AB5 P.RAb where
  ofShape J := by
    intros
    exact HasExactColimitsOfShape.domain_of_functor J P.toSheaf


instance [UnivLE.{v,u}] [UnivLE.{w,u}] : AB5OfSize.{v,w} P.RAb := by
  let : AB5 P.RAb := fullAB5
  exact AB5OfSize_of_univLE.{v,w,u,u} _

instance [UnivLE.{v,u}] : AB4OfSize.{v} P.RAb := AB4.of_AB5 _

namespace RAb

variable {J : Type w} [Category.{v} J] [UnivLE.{v,u}] [UnivLE.{w,u}]
  {F : J ⥤ P.RAb}

/-- Section criterion for a filtered colimit. Every section locally
comes from some stage; two sections at a stage with equal final
images become locally equal at some later stage. -/
structure IsFilteredColimit (c : Cocone F) : Prop where
  surj ⦃U : P.C⦄ (y : c.pt U) :
    Loc (fun a => ∃ j x, c.ι.app j x = c.pt.res a y)
  inj ⦃j : J⦄ ⦃U : P.C⦄ ⦃x y : F.obj j U⦄ :
    c.ι.app j x = c.ι.app j y →
    Loc (fun a => ∃ k, ∃ t : j ⟶ k,
      F.map t ((F.obj j).res a x) = F.map t ((F.obj j).res a y))

private abbrev G (P : Probe.{u}) := P.toSheaf ⋙ sheafToPresheaf _ _

private theorem via_presheaf (c : Cocone F) {d : Cocone (F ⋙ G P)} (h : IsColimit d) :
    Nonempty (IsColimit c) ↔ P.top.W (h.desc ((G P).mapCocone c)) := by
  let S := presheafToSheaf P.top AddCommGrpCat.{u}
  let i : P.toSheaf ≅ G P ⋙ S :=
    Functor.isoWhiskerLeft P.toSheaf (asIso (sheafificationAdjunction _ _).counit).symm
  have : PreservesColimitsOfShape J (G P ⋙ S) := preservesColimitsOfShape_of_natIso i
  have : ReflectsColimitsOfShape J (G P ⋙ S) := reflectsColimitsOfShape_of_natIso i
  have h' := isColimitOfPreserves S h
  let c' := (G P).mapCocone c
  have e : S.map (h.desc c') = h'.desc (S.mapCocone c') :=
    h'.uniq (S.mapCocone c') (S.map (h.desc c')) (fun j => by
      exact (S.map_comp (d.ι.app j) (h.desc c')).symm.trans (congrArg (S.map ·) (h.fac c' j)))
  rw [P.top.W_iff, e]
  refine Iff.trans ?_ (h'.nonempty_isColimit_iff_isIso_desc (t := S.mapCocone c'))
  exact ⟨fun hc => ⟨isColimitOfPreserves (G P ⋙ S) hc.some⟩,
    fun hc => ⟨isColimitOfReflects (G P ⋙ S) hc.some⟩⟩

open Opposite

private theorem criterion_aux [IsFiltered J] (c : Cocone F)
    {d : Cocone (F ⋙ G P)} (h : IsColimit d) :
    Nonempty (IsColimit c) ↔ IsFilteredColimit c := by
  let D := PreAb.ofPresheaf d.pt
  let i (j : J) : PreAb.Hom (F.obj j).toPreAb D := PreAb.ofNat (d.ι.app j)
  let q : PreAb.Hom D c.pt.toPreAb := PreAb.ofNat (h.desc ((G P).mapCocone c))
  have fac {j : J} {U : P.C} (x : F.obj j U) : q (i j x) = c.ι.app j x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (h.fac ((G P).mapCocone c) j) (op U)) x
  have : HasColimitsOfSize.{v,w} AddCommGrpCat.{u} :=
    hasColimitsOfSizeOfUnivLE.{u,u,v,w} _
  have : PreservesFilteredColimitsOfSize.{v,w} (forget AddCommGrpCat.{u}) :=
    preservesFilteredColimitsOfSize_of_univLE.{u,u,v,w} _
  let t (U : P.C) :=
    isColimitOfPreserves ((evaluation _ _).obj (op U) ⋙ forget _) h
  have rep {U : P.C} (x y : D U) : ∃ j x' y', i j x' = x ∧ i j y' = y :=
    Types.FilteredColimit.jointly_surjective_of_isColimit₂ (t U) x y
  have eq {U} {j : J} (x y : F.obj j U) :
      i j x = i j y ↔ ∃ k, ∃ a : j ⟶ k, F.map a x = F.map a y :=
    Types.FilteredColimit.isColimit_eq_iff' (t U) x y
  rw [via_presheaf c h, P.top.W_iff_isLocallyBijective]
  constructor
  · rintro ⟨⟨hinj⟩,⟨hsurj⟩⟩
    constructor
    · intro U y
      have l : Loc (fun a => ∃ x, q x = c.pt.res a y) := @hsurj U y
      apply l.mono
      rintro V a ⟨x,hx⟩
      obtain ⟨j,x',_,rfl,-⟩ := rep x x
      exact ⟨j,x',(fac x').symm.trans hx⟩
    · intro j U x y he
      have l : Loc (fun a => D.res a (i j x) = D.res a (i j y)) :=
        @hinj (op U) (i j x) (i j y) (show q (i j x) = q (i j y) by rw [fac, fac, he])
      apply l.mono
      intro V a e
      rw [← eq, ←(i j).natural, ←(i j).natural]; exact e
  · intro hc
    refine ⟨⟨?_⟩,⟨?_⟩⟩
    · rintro ⟨U⟩ (x y : D U) (he : q x = q y)
      change Loc (fun a => D.res a x = D.res a y)
      obtain ⟨j,x',y',rfl,rfl⟩ := rep x y
      rw [fac, fac] at he
      apply (hc.inj he).mono
      intro V a e
      rw [(i j).natural, (i j).natural, eq]
      exact e
    · rintro U (y : c.pt U)
      change Loc (fun a => ∃ x, q x = c.pt.res a y)
      apply (hc.surj y).mono
      rintro V a ⟨j,x,e⟩
      exact ⟨i j x,(fac x).trans e⟩

theorem isFilteredColimit_iff [IsFiltered J] (c : Cocone F) :
    Nonempty (IsColimit c) ↔ IsFilteredColimit c := by
  have : HasColimitsOfSize.{v,w} AddCommGrpCat.{u} :=
    hasColimitsOfSizeOfUnivLE.{u,u,v,w} _
  exact criterion_aux c (colimit.isColimit _)

theorem isFilteredColimit [IsFiltered J] {c : Cocone F} (h : IsColimit c) :
    IsFilteredColimit c :=
  (isFilteredColimit_iff c).mp ⟨h⟩

noncomputable def IsFilteredColimit.isColimit [IsFiltered J] {c : Cocone F}
    (h : IsFilteredColimit c) : IsColimit c :=
  ((isFilteredColimit_iff c).mpr h).some

end RAb
end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
