module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Timed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Single
public import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SplitSquare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesUniversal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.AbsoluteCell

/-!
# Absolute system tests under additive realization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]

open SharedCat

variable [Preadditive C] {X : Subtype p ⥤ C} {ℓ : ℝ} {bw : ι → ℝ}
variable {D : Type u'} [Category.{v'} D] [Preadditive D]

lemma Placid.map (h : Placid X) (U : C ⥤ D) [U.Additive] :
    Placid (X ⋙ U) where
  empty A e := U.map_isZero (h.empty A e)
  pullback c k := by
    have : IsSplitEpi (arrow X c.leftMeet k.left k.meet) :=
      h.split _ rfl rfl
    exact isPullback_map_of_split (h.pullback c k) U
  split := h.split.map U

lemma Subdivision.of_test
    (h : ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], Subdivision (X ⋙ F)) :
    Subdivision X where
  empty A e :=
    IsZero.of_full_of_faithful_of_isZero preadditiveYoneda _ ((Functor.isZero_iff _).mpr
      (fun T => (h (preadditiveCoyoneda.obj T)).empty A e))
  pullback c k :=
    .of_map_of_faithful preadditiveYoneda (.of_forall_isPullback_app
      (fun T => (h (preadditiveCoyoneda.obj T)).pullback c k))

lemma SplitShrink.iff_test : SplitShrink X ↔
    ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], EpicShrink (X ⋙ F) :=
  ⟨fun h F _ => (h.map F).epic,
   fun h _ _ f a r => (isSplitEpi_iff_test _).mpr (fun F _ => h F f a r)⟩

section

variable [LinearOrder ι] [HasFiniteBiproducts C]

lemma AbsShrink.split_single (h : AbsShrink X) ⦃A B⦄ (f : A ⟶ B)
    {i} (s : Single A.val B.val i) : IsSplitEpi (X.map f) := by
  refine s.by_cube (fun _ _ g => IsSplitEpi (X.map g)) (fun e => ?_) f
  exact (CubeFr.absoluteExactAt_one i (e.diagram X)).mp (h e 1 zero_lt_one)

lemma AbsShrink.placid (h : AbsShrink X) (sub : Subdivision X) (hp : Habitat b p) :
    Placid X := by
  refine ⟨sub,hp.by_single (fun _ _ f => IsSplitEpi (X.map f)) ?_ ?_ ?_
    (fun _ _ f _ => h.split_single f)⟩
  · intro A B C f g hs ks; rw [Functor.map_comp]; infer_instance
  · intro A B f e
    exact .mk' ⟨0,(sub.empty B e).eq_of_src _ _⟩
  · intro A B f e
    have : IsIso f := .mk ⟨homOfLE e, Subsingleton.elim .., Subsingleton.elim ..⟩
    infer_instance

lemma Abs12.abs13 (h : Abs12 X ℓ bw) (hp : Habitat b p) :
    Abs13 X ℓ bw :=
  ⟨h.shrink.placid h.toSubdivision hp,h.insert⟩

lemma AbsShrink.map_subdivision (h : AbsShrink X) (sub : Subdivision X)
    (U : C ⥤ D) [U.Additive] : Subdivision (X ⋙ U) where
  empty A e := U.map_isZero (sub.empty A e)
  pullback c k := by
    have : IsSplitEpi (arrow X c.leftMeet k.left k.meet) :=
      h.split_single _ c.single_leftMeet
    exact isPullback_map_of_split (sub.pullback c k) U

section

variable [HasFiniteBiproducts D] (U : C ⥤ D) [U.Additive]

lemma AbsShrink.map (h : AbsShrink X) :
    AbsShrink (X ⋙ U) := by
  intro J e n hn
  change AbsoluteExactAt ((cubeFr J).cochain ((e.diagram X) ⋙ U)) _
  exact (cubeFr J).absoluteExactAt_map U (h e n hn)

lemma AbsInsert.map (h : AbsInsert X ℓ bw) :
    AbsInsert (X ⋙ U) ℓ bw := by
  intro J e a n hn
  change AbsoluteExactAt ((cubeFr J).cochain ((e.diagram X) ⋙ U)) _
  exact (cubeFr J).absoluteExactAt_map U (h e a n hn)

lemma Abs12.map (h : Abs12 X ℓ bw) :
    Abs12 (X ⋙ U) ℓ bw :=
  ⟨h.shrink.map_subdivision h.toSubdivision U,h.shrink.map U,h.insert.map U⟩

lemma Abs13.map (h : Abs13 X ℓ bw) :
    Abs13 (X ⋙ U) ℓ bw :=
  ⟨h.toPlacid.map U,h.insert.map U⟩

end

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

lemma AbsShrink.iff_test : AbsShrink X ↔
    ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], AcyclicShrink (X ⋙ F) := by
  refine ⟨fun h F _ => (h.map F).acyclic,?_⟩
  intro h J e n hn
  exact ((cubeFr J).absoluteExactAt_iff_test ..).mpr (fun F _ => h F e n hn)

lemma AbsInsert.iff_test : AbsInsert X ℓ bw ↔
    ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], AcyclicInsert (X ⋙ F) ℓ bw := by
  refine ⟨fun h F _ => (h.map F).acyclic,?_⟩
  intro h J e a n hn
  exact ((cubeFr J).absoluteExactAt_iff_test ..).mpr (fun F _ => h F e a n hn)

lemma Abs12.iff_test : Abs12 X ℓ bw ↔
    ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], Tests12 (X ⋙ F) ℓ bw :=
  ⟨fun h F _ => (h.map F).tests12,
   fun h => ⟨.of_test (fun F _ => (h F).toSubdivision),
     AbsShrink.iff_test.mpr (fun F _ => (h F).shrink),
     AbsInsert.iff_test.mpr (fun F _ => (h F).insert)⟩⟩

lemma Abs13.iff_test : Abs13 X ℓ bw ↔
    ∀ (F : C ⥤ AddCommGrpCat.{v}) [F.Additive], Tests13 (X ⋙ F) ℓ bw :=
  ⟨fun h F _ => (h.map F).tests13,
   fun h => ⟨⟨.of_test (fun F _ => (h F).toSubdivision),
     SplitShrink.iff_test.mpr (fun F _ => (h F).epic)⟩,
     AbsInsert.iff_test.mpr (fun F _ => (h F).insert)⟩⟩

end

variable [FDel C]

lemma FastPlacid.placid (h : FastPlacid X) : Placid X :=
  .of_fixed (fun i => (h.fixed i).map (Fast.forget C))

lemma FastPlacid.map [FDel D] (h : FastPlacid X) (U : C ⥤ D) [U.Additive] [PreservesDel U] :
    FastPlacid (X ⋙ U) :=
  ⟨h.timed.map U, fun i => (h.fixed i).map (Fast.map U)⟩

lemma FastPlacid.section (h : FastPlacid X) ⦃A B⦄ (f : A ⟶ B)
    (e : A.val.face = B.val.face) (r : A.val.root = B.val.root) :
    ∃ s, Del 0 s ∧ s ≫ X.map f = 𝟙 _ := by
  let u : (⟨_,A.property,r⟩ : Subtype (Fixed p B.val.root)) ⟶ ⟨_,B.property,rfl⟩ :=
    homOfLE (leOfHom f)
  obtain ⟨⟨⟨s,w⟩⟩⟩ := (h.fixed _).split u e r
  exact ⟨_, s.fast, congrArg Fast.Hom.f w⟩

/-- Detect delay on a binary subdivision. -/
lemma FastPlacid.delay (h : FastPlacid X) (c : BinaryCut ι G) (k : c.Within p)
    {T} {f : T ⟶ X.obj ⟨_,k.parent⟩} {d}
    (hl : Del d (f ≫ arrow X c.toLeft k.parent k.left))
    (hr : Del d (f ≫ arrow X c.toRight k.parent k.right)) :
    Del d f := by
  let Y := h.timed.fixed c.parent.root
  have : IsSplitEpi (arrow Y c.leftMeet k.fixed.left k.fixed.meet) :=
    (h.fixed c.parent.root).split _ rfl rfl
  let S := SplitSquare.ofIsPullback ((h.fixed c.parent.root).pullback c k.fixed)
  rw [← (S.map (Fast.forget C)).reassemble f]
  exact (hl.comp_zero S.a.fast).add (hr.comp_zero S.b.fast)

variable [LinearOrder ι] [HasFastSums C]

attribute [local instance] HasFastSums.hasFiniteBiproducts

lemma Fast12.abs12 (h : Fast12 X ℓ bw) : Abs12 X ℓ bw :=
  .of_fixed (fun i => (h.fixed i).map (Fast.forget C))

lemma Fast13.abs13 (h : Fast13 X ℓ bw) : Abs13 X ℓ bw :=
  .of_fixed (fun i => (h.fixed i).map (Fast.forget C))

lemma Fast12.fast13 (h : Fast12 X ℓ bw) (hp : Habitat b p) :
    Fast13 X ℓ bw :=
  ⟨h.timed, fun i => (h.fixed i).abs13 (hp.fixed i)⟩

variable [FDel D] [HasFastSums D]

lemma Fast12.map (h : Fast12 X ℓ bw) (U : C ⥤ D) [U.Additive] [PreservesDel U] :
    Fast12 (X ⋙ U) ℓ bw :=
  ⟨h.timed.map U, fun i => (h.fixed i).map (Fast.map U)⟩

lemma Fast13.map (h : Fast13 X ℓ bw) (U : C ⥤ D) [U.Additive] [PreservesDel U] :
    Fast13 (X ⋙ U) ℓ bw :=
  ⟨h.timed.map U, fun i => (h.fixed i).map (Fast.map U)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
