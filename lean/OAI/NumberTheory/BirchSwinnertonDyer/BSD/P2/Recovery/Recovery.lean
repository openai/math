module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocCh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bump
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CalcCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Square.Square
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.CechCRT
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CohomTotal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cech.CechAug
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.CategoryTheory.Limits.Fubini

/-!
# Recovery via localization

Implementation of the localization and field recovery lemmas.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2.Recovery
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped Cut

variable {I T : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {W : Type} [AddCommGroup W] [PartialOrder W] (r : RayData I W T)
section sheaf
variable [IsOrderedAddMonoid W]
variable {C : Type*} [Category* C]

set_option backward.isDefEq.respectTransparency false in
private lemma interleave {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    {C : Type*} [Category* C]
    {J : Type*} [Category* J] (a b : J ⥤ T) (F : T ⥤ C)
    {s : Cocone (a ⋙ F)} {t : Cocone (b ⋙ F)} (hs : IsColimit s) (ht : IsColimit t)
    (u : J ⥤ J) (e : ∀ j, j ⟶ u.obj j)
    (h : ∀ j, a.obj j ⟶ b.obj j) (k : ∀ j, b.obj j ⟶ a.obj (u.obj j))
    (f : s.pt ⟶ t.pt)
    (comm : ∀ j, s.ι.app j ≫ f = F.map (h j) ≫ t.ι.app j) :
    IsIso f := by
  let m : b ⟶ u ⋙ a := { app := k }
  let c : Cocone (b ⋙ F) :=
    { pt := s.pt, ι := Functor.whiskerRight m F ≫ (s.whisker u).ι }
  refine ⟨ht.desc c,hs.hom_ext (fun j => ?_),ht.hom_ext (fun j => ?_)⟩
  · rw [← Category.assoc, comm, Category.assoc, ht.fac, Category.comp_id]
    change F.map _ ≫ F.map _ ≫ _ = _
    rw [← F.map_comp_assoc]
    exact s.w (e j)
  · rw [← Category.assoc, ht.fac, Category.comp_id]
    change (F.map _ ≫ s.ι.app _) ≫ _ = _
    rw [Category.assoc,comm,← F.map_comp_assoc]
    exact t.w (e j)

variable [Abelian C] [HasColimitsOfShape (Cut W) C]
variable (F : T ⥤ C)

private lemma weak : r.IsWeak (r.loc F) where
  invert d c i b hb w :=
    let p := r.rayCut i b w
    let e := d + p.val
    let f : d ⟶ e := homOfLE (le_add_of_nonneg_right p.2)
    interleave (r.path d c) (r.path e c) F (colimit.isColimit _) (colimit.isColimit _)
      (Monotone.functor (f := (· + w)) (fun _ _ h => add_le_add_left h w))
      (fun x => homOfLE (le_add_of_nonneg_right w.2)) (r.riseMap f c)
      (fun x => homOfLE (by
        change d + p.val + r.bump c x.val ≤ d + r.bump c (x.val + w.val)
        rw [map_add,add_right_comm,← add_assoc]
        apply add_le_add_right
        let := Fintype.ofFinite I
        rw [r.bump_eq]
        exact le_trans (Finset.single_le_sum (f := fun b => r.ray i b w)
          (fun _ _ => map_nonneg _ w.2) ((c i).mem_toFinset b |>.mpr hb))
            (Finset.single_le_sum (f := fun i => ∑ b ∈ (c i).toFinset, r.ray i b w)
              (fun _ _ =>
              Finset.sum_nonneg (fun _ _ => map_nonneg _ w.2)) (Finset.mem_univ i))))
      _ (r.locι_map f c)

omit [IsOrderedAddMonoid W] in
lemma bump_bound [IsOrderedAddMonoid W]
    {x y c : Chart I} (h : y ≤ x ⊔ c) (w : Cut W) :
    r.bump y w ≤ r.bump c w + r.bump x w := by
  let := Fintype.ofFinite I
  refine (r.bump_mono h w.2).trans ?_
  rw [r.bump_eq, r.bump_eq, r.bump_eq, add_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have : ((x ⊔ c) i).toFinset = (x i).toFinset ∪ (c i).toFinset := by
    ext b; simp
  rw [← Finset.sum_union_inter,this]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => map_nonneg _ w.2)

local notation "J" => Cut W × Cut W

private def advance : J ⥤ J where
  obj j := (j.1 + j.2, j.2)
  map f := (homOfLE (add_le_add f.1.le f.2.le), f.2)

lemma isSheaf_loc : r.IsSheaf (r.loc F) where
  toIsWeak := weak r F
  localizes d c := by
    intro x y f h
    let g := r.path d c
    let z (x : Chart I) : J ⥤ T := Functor.uncurry.obj (g ⋙ r.paths ⋙ (evaluation _ _).obj x)
    let col (x : Chart I) := isColimitCoconeOfHasColimitCurryCompColim (z x ⋙ F)
    let l := (g ⋙ r.loc F).flip
    have k (j : J) : (z y).obj j ≤ (z x).obj (advance.obj j) := by
      change d + r.bump c j.1.val + r.bump y j.2.val ≤
        d + r.bump c (j.1.val + j.2.val) + r.bump x j.2.val
      rw [map_add,← add_assoc,add_assoc _ (r.bump c j.2.val)]
      exact add_le_add_right (bump_bound _ h _) _
    refine interleave _ _ _ (col x) (col y) advance
      (fun j => (homOfLE le_self_add,𝟙 j.2)) (fun j => r.riseChart f _ _)
      (fun j => homOfLE (k j)) (colimMap (l.map f)) ?_
    intro j
    change (r.locι F (g.obj j.1) x j.2 ≫ colimit.ι (l.obj x) j.1) ≫ colimMap (l.map f) = _
    erw [Category.assoc,ι_colimMap]
    exact r.locι_chart_assoc f _ _ (colimit.ι (l.obj y) j.1)

end sheaf

variable {C : Type*} [Category* C] [Abelian C]
open Functor _root_.HomologicalComplex HomologicalComplex

section
variable [LinearOrder I] (R : ChDiagram T C)

private def stage (w : Cut W) : Sh I T T :=
  r.paths ⋙ (whiskeringRight _ _ _).obj ((evaluation _ _).obj w)

private def window (w : Cut W) : Sh I T (CochainComplex C ℤ) :=
  stage r w ⋙ (whiskeringRight _ _ _).obj R

private def pack (w : Cut W) :
    R ⟶ window r R w ⋙ (cech I).totalFunctor where
  app d := Cech.aug (r.bumpCone R d w)
  naturality d d' f := Cech.aug_naturality (r.bumpCone R d w)
    (r.bumpCone R d' w) ((window r R w).map f) (R.map f) (fun c => by
      change R.map _ ≫ R.map _ = R.map _ ≫ R.map _
      rw [← R.map_comp, ← R.map_comp]
      rfl)

variable {r R}

private lemma qi (h : r.Recovers R) (w d) : QuasiIso ((pack r R w).app d) := by
  let := Fintype.ofFinite I
  apply Cech.quasiIso_aug_increments (fun i b => r.rayCut i b w) R
    (r.bumpCone (𝟭 T) d w)
  · intro c
    change d + r.bump c w.val = _
    rw [r.bump_eq]
    rfl
  · intro i v hv
    have k : Square.Shape (r.rayCut i false w) (r.rayCut i true w) v :=
      ⟨hv false ∅ (by decide),hv true ∅ (by decide),
        hv true {false} (by decide)⟩
    exact (Square.acyclic R k).mp (h _ _ _ _)

/-- Augmentation to the bumped diagram computes the field for every finite width. -/
lemma bump_aug (h : r.Recovers R) (w : Cut W) (d : T) :
    QuasiIso (Cech.aug (r.bumpCone R d w)) :=
  qi h w d

variable {J : Type*} [Category* J]
local notation "K" => CochainComplex C ℤ

private lemma change {F G : K ⥤ K} (a : F ⟶ G)
    (X : Sh I J K) (h : ∀ j c, QuasiIso (a.app ((X.obj j).obj c))) :
    DQRel ((Sh.push F).obj X ⋙ (cech I).totalFunctor)
      ((Sh.push G).obj X ⋙ (cech I).totalFunctor) :=
  .step (whiskerRight (whiskerLeft X ((whiskeringRight _ _ _).map a)) (cech I).totalFunctor)
    (fun j => (cech I).quasiIso_totalMap (whiskerLeft (X.obj j) a) (h j))

lemma centered (X : Sh I J K) (h : ∀ j c, InZero ((X.obj j).obj c))
    {Y : Sh I J C} (e : (Sh.push (homologyFunctor _ _ 0)).obj X ≅ Y) :
    DQRel (X ⋙ (cech I).totalFunctor) (RΓ Y) :=
  (change (Reduce.incl C 0) X (fun j c => Reduce.qi_incl _ _ (h j c).2)).symm.trans <|
    (change (Reduce.toPoint C 0) X (fun j c => Reduce.qi_toPoint _ _ (h j c).1)).trans <|
      .iso (isoWhiskerLeft ((Sh.push (homologyFunctor _ _ 0)).obj X) (cech I).totalSingle₀Nat ≪≫
        RΓiso e)

variable {p : T → Prop} {V : Subtype p ⥤ C}

lemma model (h : Outputs V R) (hr : r.Recovers R) (t : J ⥤ T)
    (tour : J ⥤ Chart I ⥤ Subtype p) (w : Cut W)
    (hw : tour ⋙ (whiskeringRight _ _ _).obj (includePred p) =
      t ⋙ r.paths ⋙ (whiskeringRight _ _ _).obj ((evaluation _ _).obj w)) :
    DQRel (RΓ (tour ⋙ (whiskeringRight _ _ _).obj V)) (t ⋙ R) := by
  refine DQRel.symm ((DQRel.step (whiskerLeft t (pack r R w)) (fun j => qi hr w _)).trans ?_)
  change DQRel ((t ⋙ r.paths ⋙ (whiskeringRight _ _ _).obj ((evaluation _ _).obj w)) ⋙
    (whiskeringRight _ _ _).obj R ⋙ (cech I).totalFunctor) _
  rw [← hw]
  exact centered (tour ⋙ (whiskeringRight _ _ _).obj (includePred p ⋙ R))
    (fun j c => h.conc _ ((tour.obj j).obj c).2)
    (isoWhiskerLeft tour ((whiskeringRight _ _ _).mapIso h.iso.some))

end

variable {r} {R : ChDiagram T C} {n : ℤ}

lemma ge (h : r.Recovers R) (d : T) (w : Cut W)
    (hb : ∀ c, (R.obj (d + r.bump c w.val)).IsGE n) : (R.obj d).IsGE n := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  rw [← zero_add n]
  exact ((QRel.step _ (qi h w d)).isGE _).mpr ((cech I).isGE_total_add
    ((window r R w).obj d) _ _ Chart.deg_nonneg hb)

lemma le (h : r.Recovers R) (d : T) (w : Cut W)
    (hb : ∀ c, (R.obj (d + r.bump c w.val)).IsLE n) : (R.obj d).IsLE (n + Nat.card I) := by
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  have k (c : Chart I) : (cech I).deg c ≤ Nat.card I := by
    let := Fintype.ofFinite I
    simpa [Nat.card_eq_fintype_card] using Finset.card_le_univ c.both
  rw [add_comm]
  exact ((QRel.step _ (qi h w d)).isLE _).mpr ((cech I).isLE_total_add
    ((window r R w).obj d) _ _ k hb)


lemma qi_leg {J : Type*} [Category* J] [IsFiltered J]
    [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
    {F : ChDiagram J C} {s : Cocone F} (hs : IsColimit s) (j : J)
    (h : ∀ k (f : j ⟶ k), QuasiIso (F.map f)) :
    QuasiIso (s.ι.app j) := by
  constructor
  intro n
  let H := homologyFunctor C (.up ℤ) n
  have e : (F ⋙ H).IsEventuallyConstantFrom j := by
    intro k f
    exact inferInstanceAs (IsIso (homologyMap (F.map f) n))
  exact (quasiIsoAt_iff_isIso_homologyMap ..).mpr
    (e.isIso_ι_of_isColimit (isColimitOfPreserves H hs))

variable (r)
variable [HasColimitsOfShape (Cut W) C] [IsOrderedAddMonoid W]
variable [LinearOrder I]

private def leg (R : ChDiagram T C) : window r R 0 ⟶ r.loc R where
  app d := {
    app := fun c => r.locι R d c 0
    naturality := fun _ _ f => (r.locι_chart f d 0).symm }
  naturality _ _ f := NatTrans.ext (funext fun c => (r.locι_map f c 0).symm)

variable [HasExactColimitsOfShape (Cut W) C] [IsDirectedOrder W]

omit [IsDirectedOrder W] in
private lemma qi_loc [IsDirectedOrder W] (d) (h : ∀ w, QuasiIso ((pack r R w).app d)) :
    QuasiIso ((cech I).totalMap ((leg r R).app d)) := by
  let Y := (r.paths.obj d ⋙ (whiskeringRight _ _ _).obj R).flip
  apply qi_leg (isColimitOfPreserves (cech I).totalFunctor (pointwiseIsColimit Y)) 0
  intro w f
  erw [← quasiIso_iff_comp_left ((pack r R 0).app d)]
  have e := Cech.aug_naturality (r.bumpCone R d 0) (r.bumpCone R d w)
    (Y.map f) (𝟙 _) (fun c => by
      change 𝟙 _ ≫ R.map _ = R.map _ ≫ R.map _
      rw [Category.id_comp,← R.map_comp]
      rfl)
  erw [Category.id_comp] at e
  change QuasiIso (Cech.aug _ ≫ (cech I).totalMap _)
  erw [← e]
  exact h w


lemma loc_tail_rel {J : Type*} [Category* J] (t : J ⥤ T)
    (h : ∀ j w, QuasiIso (Cech.aug (r.bumpCone R (t.obj j) w)))
    (hc : r.ConcentratedHigh R) :
    DQRel (t ⋙ R) (t ⋙ RΓ (r.loc (H0 R))) :=
  (DQRel.step (whiskerLeft t (pack r R 0)) (fun j => h j 0)).trans <|
    (DQRel.step (whiskerLeft t (whiskerRight (leg r R) (cech I).totalFunctor))
      (fun j => qi_loc r (t.obj j) (h j))).trans <|
        centered (t ⋙ r.loc R) (fun _ c => RayData.inZero_loc hc _ c)
          (isoWhiskerLeft t (r.locCohom R 0))

lemma loc_rel (h : r.Sound R) : DQRel R (RΓ (r.loc (H0 R))) :=
  loc_tail_rel r (𝟭 T) (fun j w => qi h.recovers w j) h.high

end BSD.P2.Recovery

end OAI.NumberTheory.BirchSwinnertonDyer
