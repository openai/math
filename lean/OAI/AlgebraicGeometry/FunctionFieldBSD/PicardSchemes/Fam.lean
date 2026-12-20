module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Lines
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.Families

/-!
# Bridge to Fam in the seed
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits

variable {k K : Type} [Field k] [Field K] {X Y : SchFT k} {X' : SchFT K}
  {T U V : Over (Sp k)} {Z : Scheme.{0}}
  {x : star k ⟶ X}
  {Y' : SchFT K} {T' U' : Over (Sp K)} {i : Sp K ⟶ Sp k}

attribute [local implicit_reducible] SFT.prod SFT.baseChange
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli

def toFam (X : SchFT k) : Lines X T →+ Fam X T :=
  Scheme.Pic.lift Fam.ofLine Fam.mul (fun _ _ => Fam.of_iso)

lemma toFam_pic (L : (prod X T).Line) :
    toFam X ((prod X T).pic L) = Fam.ofLine L :=
  Scheme.Pic.lift_pic ..

lemma toFam_surjective : Function.Surjective (toFam X (T := T)) := by
  intro p
  obtain ⟨L,rfl⟩ := Fam.rep p
  exact ⟨_,toFam_pic L⟩

lemma toFam_eq (p q : Lines X T) :
    toFam X p = toFam X q ↔ ∃ r : T.left.Pic, p = q + twist X r := by
  obtain ⟨L,rfl⟩ := (prod X T).pic_surjective p
  obtain ⟨M,rfl⟩ := (prod X T).pic_surjective q
  rw [toFam_pic, toFam_pic, Fam.eq_iff, T.left.pic_surjective.exists]
  exact exists_congr fun _ => ((prod X T).pic_eq).symm

lemma toFam_specialize (g : T ⟶ U) (p : Lines X U) :
    toFam X (specializeLine X g p) = Fam.pull g (toFam X p) := by
  obtain ⟨L,rfl⟩ := (prod X U).pic_surjective p
  rw [toFam_pic, Fam.pull_ofLine]
  exact toFam_pic ((act X g).lineMap L)

lemma toFam_normalize (x : star k ⟶ X) (p : Lines X T) :
    toFam X (normalize x p) = toFam X p :=
  (toFam_eq ..).mpr ⟨- atBase x p, by rw [normalize_apply, map_neg, sub_eq_add_neg]⟩

lemma Based.toFam_ext {p q : Lines X T} (hp : Based X x p) (hq : Based X x q)
    (h : toFam X p = toFam X q) : p = q := by
  obtain ⟨r,e⟩ := (toFam_eq ..).mp h
  rw [← hp.normalize_eq, e, map_add, normalize_twist, add_zero, hq.normalize_eq]

lemma toFam_injective_of_unique [Unique T.left] :
    Function.Injective (toFam X (T := T)) := by
  intro p q h
  obtain ⟨r,e⟩ := (toFam_eq ..).mp h
  rwa [T.left.pic_subsingleton.elim r 0, map_zero, add_zero] at e

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
