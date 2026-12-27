module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Post
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Guard.Map
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange

/-!
# Pointwise star tests

* Shrinking/insertion etc lift to functor categories.
* Passing guards on binary cuts through exact (co)limits, with guard
  cost also on the (co)limit coordinate.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P3.Stars

open SharedCat

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {J C : Type*} [Category* J] [Category* C] [Abelian C]
  {X : Subtype p ⥤ J ⥤ C} {ℓ : ℝ} {bw : ι → ℝ}

omit [Abelian C] in
lemma EpicShrink.of_pointwise (h : ∀ j, EpicShrink (X ⋙ (evaluation _ _).obj j)) :
    EpicShrink X :=
  fun _ _ f hf hr => @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ fun j => h j f hf hr

lemma Subdivision.of_pointwise (h : ∀ j, Subdivision (X ⋙ (evaluation _ _).obj j)) :
    Subdivision X where
  empty A he := (Functor.isZero_iff _).mpr fun j => (h j).empty A he
  pullback c hc := .of_forall_isPullback_app fun j => (h j).pullback c hc

variable [LinearOrder ι]

private lemma exactAt_of_pointwise {s : Finset ι} {Z : _ ⥤ J ⥤ C} {n : ℤ}
    (h : ∀ j, ((cubeFr s).cochain (Z ⋙ (evaluation _ _).obj j)).ExactAt n) :
    ((cubeFr s).cochain Z).ExactAt n := by
  let S := ((cubeFr s).cochain Z).sc n
  change S.Exact
  rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
  intro j
  let F := (evaluation J C).obj j
  have he : (S.map F).Exact :=
    HomologicalComplex.ExactAt.of_iso (h j) ((cubeFr s).cochainIso F Z).symm
  rw [ShortComplex.exact_iff_isZero_homology] at he
  exact he.of_iso (S.mapHomologyIso F).symm

lemma AcyclicShrink.of_pointwise (h : ∀ j, AcyclicShrink (X ⋙ (evaluation _ _).obj j)) :
    AcyclicShrink X :=
  fun _ e n hn => exactAt_of_pointwise fun j => h j e n hn

lemma AcyclicInsert.of_pointwise (h : ∀ j, AcyclicInsert (X ⋙ (evaluation _ _).obj j) ℓ bw) :
    AcyclicInsert X ℓ bw :=
  fun _ e he n hn => exactAt_of_pointwise fun j => h j e he n hn

end BSD.P3.Stars

namespace BSD.P4.Tail

open SharedCat P3.Stars CategoryTheory.Functor

noncomputable section

variable {ι G : Type} [Group G] {p : Aster ι G → Prop}
variable {J C D : Type*} [Category* J] [Category* C] [Category* D]
  (c : BinaryCut ι G) (h : c.Within p)

section

variable {X Y Z : Subtype p ⥤ C}

lemma cutMap_comp (m : X ⟶ Y) (n : Y ⟶ Z) :
    cutMap c h (m ≫ n) = cutMap c h m ≫ cutMap c h n := rfl

lemma guard_cut_factor [Abelian C] (m : X ⟶ Z) (n : X ⟶ Y) (o : Y ⟶ Z)
    (guard : Guard (cutMap c h o)) (e : ∀ A, m.app A = n.app A ≫ o.app A) :
    Guard (cutMap c h m) := by
  rw [show m = n ≫ o from NatTrans.ext (funext e), cutMap_comp]
  exact guard.pre _

lemma guard_cut_factor' [Abelian C] (m : X ⟶ Z) (n : X ⟶ Y) (o : Y ⟶ Z)
    (guard : Guard (cutMap c h n)) (e : ∀ A, m.app A = n.app A ≫ o.app A) :
    Guard (cutMap c h m) := by
  rw [show m = n ≫ o from NatTrans.ext (funext e), cutMap_comp]
  exact guard.post _

lemma guard_cut_whisker [Abelian C] [Abelian D] {m : X ⟶ Y}
    (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (g : Guard (cutMap c h m)) :
    Guard (cutMap c h (whiskerRight m F)) :=
  g.map F

end


variable {X Y : Subtype p ⥤ J ⥤ C}

lemma guard_cut_pointwise [Abelian C] (f : X ⟶ Y)
    (g : ∀ j, Guard (cutMap c h (whiskerRight f ((evaluation _ _).obj j)))) :
    Guard (cutMap c h f) :=
  (Guard.pointwise_iff _).mpr g

set_option backward.isDefEq.respectTransparency false

lemma guard_cut_limit [Abelian C] [HasLimitsOfShape J C] [HasExactLimitsOfShape J C]
    {E : J ⥤ J} (α : E ⟶ 𝟭 _) (f : X ⟶ Y)
    (g : ∀ j, Guard (cutMap c h (whiskerLeft X ((evaluation J C).map (α.app j)) ≫
      whiskerRight f ((evaluation _ _).obj j)))) :
    Guard (cutMap c h (whiskerRight f lim)) := by
  let X' := X ⋙ (whiskeringLeft J J C).obj E
  let tr : X' ⟶ X := whiskerLeft X ((whiskeringLeft J J C).map α)
  have k : Guard (cutMap c h (tr ≫ f)) :=
    guard_cut_pointwise _ _ _ g
  let lift : X ⋙ lim ⟶ X' ⋙ lim :=
    ⟨fun A => limit.pre (X.obj A) E, fun _ _ _ => limit.map_pre _ _⟩
  refine guard_cut_factor _ _ _ lift _ (guard_cut_whisker c h lim k) fun A => ?_
  change lim.map (f.app A) =
    lift.app A ≫ lim.map ((tr.app A) ≫ f.app A)
  rw [lim.map_comp, ← Category.assoc]
  suffices lift.app A ≫ lim.map (tr.app A) = 𝟙 _ by rw [this, Category.id_comp]
  exact (limit.map_pre' (X.obj A) α).symm.trans ((_root_.CategoryTheory.Limits.limit.pre_id _).trans (lim.map_id _))

lemma guard_cut_id_colimit [Abelian C] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
    {E : J ⥤ J} (α : 𝟭 _ ⟶ E)
    (g : ∀ j, Guard (cutMap c h (whiskerLeft X ((evaluation J C).map (α.app j))))) :
    Guard (𝟙 (cutSquare c h (X ⋙ colim))) := by
  let X' := X ⋙ (whiskeringLeft J J C).obj E
  let tr : X ⟶ X' := whiskerLeft X ((whiskeringLeft J J C).map α)
  have k : Guard (cutMap c h tr) := guard_cut_pointwise _ _ _ g
  let r : X' ⋙ colim ⟶ X ⋙ colim :=
    ⟨fun A => colimit.pre (X.obj A) E, fun _ _ _ => (colimit.pre_map _ _).symm⟩
  refine guard_cut_factor' _ _ (𝟙 _) _ r (guard_cut_whisker c h colim k) fun A => ?_
  refine Eq.trans ?_ (colimit.pre_map' (X.obj A) α)
  apply colimit.hom_ext
  intro j
  exact (Category.comp_id _).trans (colimit.ι_pre (X.obj A) (𝟭 _) j).symm

end
end BSD.P4.Tail

end OAI.NumberTheory.BirchSwinnertonDyer
