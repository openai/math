module

public import OAI.NumberTheory.Langlands.AG.Motion
public import OAI.NumberTheory.Langlands.AG.Grass.Pullback
public import OAI.NumberTheory.Langlands.AG.Arrow
public import OAI.NumberTheory.Langlands.AG.ELine.Line
public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic

/-! # Reindex Grass bundles -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y}
  {A B : CommAlgCat.{0} k}
  (r : ℕ) {f : X ⟶ Y} {g : Y ⟶ Z}

namespace Grass
variable {E : QC X} {F : QC Y} {N : QC Z} (e : (QC.pull f).obj F ≅ E)

def reindex : Grass E r ⟶ Grass F r :=
  over r f (QC.Surjective.of_isIso e.hom)

lemma reindex_π : reindex r e ≫ π F r = π E r ≫ f := rfl

def reindexIso : (QC.pull (reindex r e)).obj (Q F r) ≅ Q E r :=
  liftIso (π E r ≫ f) F (hasRank_Q E r) _
    (((QC.Surjective.of_isIso e.hom).pull (π E r)).comp (surjective_q E r))

lemma reindexIso_q :
    (QC.pull (reindex r e)).map (q F r) ≫ (reindexIso r e).hom =
      (QC.pull (π E r)).map e.hom ≫ q E r :=
  liftIso_hom (π E r ≫ f) F (hasRank_Q E r) _
    (((QC.Surjective.of_isIso e.hom).pull (π E r)).comp (surjective_q E r))

lemma reindex_comp (j : (QC.pull g).obj N ≅ F)
    (l : (QC.pull (f ≫ g)).obj N ≅ E) (h : l.hom = (QC.pull f).map j.hom ≫ e.hom) :
    reindex r l = reindex r e ≫ reindex r j :=
  over_comp _ _ _ _ _ _ h

lemma reindex_id (l : (QC.pull (𝟙 X)).obj E ≅ E) (h : l.hom = 𝟙 E) :
    reindex r l = 𝟙 _ :=
  over_id _ _ h


lemma reindex_refl (f : X ⟶ Y) (F : QC Y) :
    reindex r (f:=f) (F:=F) (Iso.refl _) = pullback f F r :=
  lift_pull (pullback f F r)

lemma reindex_iso {F : QC X} (i : F ≅ E) :
    IsIso (reindex r (f:=𝟙 X) (F:=F) i) := by
  let g {F E : QC X} (i : F ≅ E) := reindex r (f:=𝟙 X) (F:=F) i
  have k {F E : QC X} (i : F ≅ E) : g i ≫ g i.symm = 𝟙 _ :=
    (reindex_comp r (f:=𝟙 X) (g:=𝟙 X) (F:=F) (N:=E) i i.symm (Iso.refl _)
      i.inv_hom_id.symm).symm.trans (reindex_id r (E:=E) (Iso.refl _) rfl)
  exact ⟨g i.symm,k i,k i.symm⟩

lemma reindex_pb : IsPullback (reindex r e) (π E r) (π F r) f := by
  have a := reindex_comp r (f:=𝟙 X) (g:=f) (F:=(QC.pull f).obj F) (N:=F)
    e (Iso.refl _) e (Category.id_comp _).symm
  rw [reindex_refl] at a
  have := reindex_iso r e
  have sq : IsPullback (reindex r (f:=𝟙 X) (F:=(QC.pull f).obj F) e)
      (π E r) (π _ r) (𝟙 X) := IsPullback.of_horiz_isIso ⟨rfl⟩
  change reindex r e = _ at a
  rw [a]
  exact sq.paste_horiz (isPullback f F r)

end Grass

namespace EQC
open Grass

variable {E : EQC G} {F : EQC H} {u : GD.Map G H f}
    (e : (pull u).obj F ≅ E)

def under : (QC.pull f).obj F.val ≅ E.val := (forget G).mapIso e

def gPay : (pull ((E.grassMap r).trans u)).obj F ⟶ E.grassQ r :=
  (pull (E.grassMap r)).map e.hom ≫ E.grassProj r

lemma gMotion :
    (F.grassAction r).Motion (reindex r (under e)) ((E.grassMap r).trans u) :=
  grass_motion (gPay r e) (reindexIso r (under e)) (reindexIso_q ..)

/-- Lift a prescribed iso, strictly. -/
def forceIso {P Q : EQC G} (i : P.val ≅ Q.val)
    (h : ∃ j : P ≅ Q, j.hom.hom = i.hom) : P ≅ Q where
  hom := ⟨i.hom,by
    obtain ⟨j,e⟩ := h
    rw [←e]; exact j.hom.app_act⟩
  inv := ⟨i.inv,by
    obtain ⟨j,e⟩ := h
    have q : (forget G).mapIso j = i := Iso.ext e
    rw [← q]; intro _ _ _ _ h; exact j.inv.app_act h⟩
  hom_inv_id := hom_ext i.hom_inv_id
  inv_hom_id := hom_ext i.inv_hom_id

def gIso : (pull (gMotion r e).map).obj (F.grassQ r) ≅ E.grassQ r :=
  forceIso (reindexIso r (under e)) (grass_motion_iso (t:=reindex r (under e)) (u:=(E.grassMap r).trans u)
    (gPay r e) (reindexIso r (under e)) (reindexIso_q ..))

lemma gIso_hom : (gIso r e).hom.hom = (reindexIso r (under e)).hom :=
  rfl

abbrev O1 (E : EQC G) : ELine (E.grassGD 1) :=
  ⟨E.grassQ 1, hasRank_Q _ 1⟩

lemma O1_val : E.O1.val = ProjB.O1 E.val := rfl

end EQC
end OAI.NumberTheory.Langlands.AG
