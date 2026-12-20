module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Spec

/-!
# API for families of lines
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits

variable {k K : Type} [Field k] [Field K] {X Y : SchFT k} {X' : SchFT K}
  {T U V : Over (Sp k)} {Z : Scheme.{0}}
  {x : star k ⟶ X}

@[reassoc (attr := simp)] lemma changeParam_fst (X : SchFT k) (f : T ⟶ U) :
    changeParam X f ≫ pullback.fst .. = pullback.fst .. :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] lemma changeParam_snd (X : SchFT k) (f : T ⟶ U) :
    changeParam X f ≫ pullback.snd .. = pullback.snd .. ≫ f.left :=
  pullback.lift_snd ..

@[simp] lemma specializeLine_id (L : Lines X T) :
    specializeLine X (𝟙 T) L = L := by
  rw [specializeLine, show changeParam X (𝟙 T) = 𝟙 _ from pullback.hom_ext (by simp) (by simp)]
  simp

@[simp] lemma specializeLine_specializeLine (f : T ⟶ U) (g : U ⟶ V) (L : Lines X V) :
    specializeLine X f (specializeLine X g L) = specializeLine X (f ≫ g) L := by
  simp only [specializeLine, Scheme.Hom.picMap_picMap]
  congr 2
  exact pullback.hom_ext (by simp) (by simp)

/-- Restrict (on X). -/
def restrictObj (f : Y ⟶ X) (T : Over (Sp k)) :
    pullback Y.π T.hom ⟶ pullback X.π T.hom :=
  pullback.lift (pullback.fst .. ≫ f.hom) (pullback.snd ..)
    (by rw [Category.assoc, f.over]; exact pullback.condition)

def restrictLine (f : Y ⟶ X) : Lines X T →+ Lines Y T :=
  (restrictObj f T).picMap

@[reassoc (attr := simp)] lemma restrictObj_fst (f : Y ⟶ X) (T : Over (Sp k)) :
    restrictObj f T ≫ pullback.fst .. = pullback.fst .. ≫ f.hom :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] lemma restrictObj_snd (f : Y ⟶ X) (T : Over (Sp k)) :
    restrictObj f T ≫ pullback.snd .. = pullback.snd .. :=
  pullback.lift_snd ..

@[simp] lemma restrictLine_id (L : Lines X T) :
    restrictLine (𝟙 X) L = L := by
  rw [restrictLine, show restrictObj (𝟙 X) T = 𝟙 _ from pullback.hom_ext (by simp) (by simp)]
  simp

@[simp] lemma restrictLine_restrictLine {W : SchFT k} (f : W ⟶ Y) (g : Y ⟶ X) (L : Lines X T) :
    restrictLine f (restrictLine g L) = restrictLine (f ≫ g) L := by
  simp only [restrictLine, Scheme.Hom.picMap_picMap]
  congr 2
  exact pullback.hom_ext (by simp) (by simp)

lemma specialize_restrict (g : T ⟶ U) (f : Y ⟶ X) (L : Lines X U) :
    specializeLine Y g (restrictLine f L) = restrictLine f (specializeLine X g L) := by
  simp only [specializeLine, restrictLine, Scheme.Hom.picMap_picMap]
  congr 2
  exact pullback.hom_ext (by simp) (by simp)

/-- Restrict to the left basepoint. -/
def atBase (x : star k ⟶ X) : Lines X T →+ T.left.Pic :=
  (sliceLeft X x T).picMap

lemma based_iff (L : Lines X T) : Based X x L ↔ atBase x L = 0 := .rfl

@[reassoc (attr := simp)] lemma sliceLeft_fst (x : star k ⟶ X) (T : Over (Sp k)) :
    sliceLeft X x T ≫ pullback.fst .. = T.hom ≫ x.hom :=
  pullback.lift_fst ..

@[reassoc (attr := simp)] lemma sliceLeft_snd (x : star k ⟶ X) (T : Over (Sp k)) :
    sliceLeft X x T ≫ pullback.snd .. = 𝟙 _ :=
  pullback.lift_snd ..

lemma atBase_specialize (g : T ⟶ U) (L : Lines X U) :
    atBase x (specializeLine X g L) = g.left.picMap (atBase x L) := by
  simp only [atBase, specializeLine, Scheme.Hom.picMap_picMap]
  congr 2
  exact pullback.hom_ext (by simp) (by simp)

lemma Based.specialize (g : T ⟶ U) {L : Lines X U} (h : Based X x L) :
    Based X x (specializeLine X g L) := by
  rw [based_iff, atBase_specialize, (based_iff L).mp h, map_zero]

lemma atBase_restrict (y : star k ⟶ Y) (f : Y ⟶ X) (L : Lines X T) :
    atBase y (restrictLine f L) = atBase (y ≫ f) L := by
  simp only [atBase, restrictLine, Scheme.Hom.picMap_picMap]
  congr 2
  exact pullback.hom_ext (by simp) (by simp)

lemma Based.restrict {y : star k ⟶ Y} {f : Y ⟶ X} (hf : y ≫ f = x)
    {L : Lines X T} (h : Based X x L) : Based Y y (restrictLine f L) := by
  rwa [based_iff, atBase_restrict, hf]

lemma based_of_unique {x : star k ⟶ X} [Unique T.left] (L : Lines X T) : Based X x L :=
  T.left.pic_subsingleton.elim _ _

/-- Twist from the base. -/
def twist (X : SchFT k) : T.left.Pic →+ Lines X T := (pullback.snd X.π T.hom).picMap

@[simp] lemma atBase_twist (x : star k ⟶ X) (M : T.left.Pic) :
    atBase x (twist X (T := T) M) = M := by
  simp [atBase, twist]

@[simp] lemma specialize_twist (g : T ⟶ U) (M : U.left.Pic) :
    specializeLine X g (twist X M) = twist X (g.left.picMap M) := by
  simp [specializeLine, twist]

/-- Retract onto the based subfunctor. -/
def normalize (x : star k ⟶ X) : Lines X T →+ Lines X T :=
  .id _ - (twist X).comp (atBase x)

lemma normalize_apply (x : star k ⟶ X) (L : Lines X T) :
    normalize x L = L - twist X (atBase x L) := rfl

lemma based_normalize (x : star k ⟶ X) (L : Lines X T) : Based X x (normalize x L) := by
  simp [based_iff, normalize_apply]

lemma Based.normalize_eq {L : Lines X T} (h : Based X x L) : normalize x L = L := by
  simp [normalize_apply, (based_iff L).mp h]

@[simp] lemma normalize_twist (x : star k ⟶ X) (M : T.left.Pic) :
    normalize x (twist X (T := T) M) = 0 := by
  simp [normalize_apply]

lemma specialize_normalize (x : star k ⟶ X) (g : T ⟶ U) (L : Lines X U) :
    specializeLine X g (normalize x L) = normalize x (specializeLine X g L) := by
  simp [normalize_apply, atBase_specialize]

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
