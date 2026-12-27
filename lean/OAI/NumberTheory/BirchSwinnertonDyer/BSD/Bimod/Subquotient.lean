module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BimodBasic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Sub- and quotient bimodules. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bimod

open CategoryTheory

variable {C : Type*} [Category C] [Preadditive C]

structure Sub (B : Bimod C) where
  group (X Y : C) : AddSubgroup (B.Hom X Y)
  pre {X Y Z : C} {a : B.Hom Y Z} : a ∈ group Y Z → ∀ f : X ⟶ Y, B.pre f a ∈ group X Z
  post {X Y Z : C} {a : B.Hom X Y} : a ∈ group X Y → ∀ f : Y ⟶ Z, B.post a f ∈ group X Z

namespace Sub

variable {B : Bimod C} (S : B.Sub)

@[instance_reducible]
def bimod : Bimod C where
  Hom X Y := S.group X Y
  pre f a := ⟨_,S.pre a.prop f⟩
  post a f := ⟨_,S.post a.prop f⟩
  id_pre := by intros; exact Subtype.ext (B.id_pre ..)
  post_id := by intros; exact Subtype.ext (B.post_id ..)
  comp_pre := by intros; exact Subtype.ext (B.comp_pre ..)
  pre_post := by intros; exact Subtype.ext (B.pre_post ..)
  post_post := by intros; exact Subtype.ext (B.post_post ..)
  add_pre := by intros; exact Subtype.ext (B.add_pre ..)
  add_post := by intros; exact Subtype.ext (B.add_post ..)
  pre_add := by intros; exact Subtype.ext (B.pre_add ..)
  post_add := by intros; exact Subtype.ext (B.post_add ..)

variable {X Y Z : C}

abbrev Q (X Y : C) := B.Hom X Y ⧸ S.group X Y

def preQ (f : X ⟶ Y) : S.Q Y Z →+ S.Q X Z :=
  QuotientAddGroup.map _ _ (B.preLeft f Z) (fun _ ha => S.pre ha f)

def postQ (f : Y ⟶ Z) : S.Q X Y →+ S.Q X Z :=
  QuotientAddGroup.map _ _ (B.postRight X f) (fun _ ha => S.post ha f)

def mkQ : B.Hom X Y →+ S.Q X Y := QuotientAddGroup.mk' _

@[instance_reducible]
def quotient : Bimod C where
  Hom X Y := S.Q X Y
  pre f := S.preQ f
  post a f := S.postQ f a
  id_pre a :=
    QuotientAddGroup.induction_on a fun a => congrArg S.mkQ (B.id_pre a)
  post_id a :=
    QuotientAddGroup.induction_on a fun a => congrArg S.mkQ (B.post_id a)
  comp_pre f g a :=
    QuotientAddGroup.induction_on a fun a => congrArg S.mkQ (B.comp_pre f g a)
  pre_post f a g :=
    QuotientAddGroup.induction_on a fun a => congrArg S.mkQ (B.pre_post f a g)
  post_post a f g :=
    QuotientAddGroup.induction_on a fun a => congrArg S.mkQ (B.post_post a f g)
  add_pre f g a :=
    QuotientAddGroup.induction_on a fun a => congrArg S.mkQ (B.add_pre f g a)
  post_add a f g :=
    QuotientAddGroup.induction_on a fun a => congrArg S.mkQ (B.post_add a f g)
  add_post a b f := map_add (S.postQ f) a b
  pre_add f a b := map_add (S.preQ f) a b

def π : B.Hom X Y →+ S.quotient.Hom X Y := S.mkQ

lemma π_surj : Function.Surjective (S.π (X := X) (Y := Y)) :=
  QuotientAddGroup.mk'_surjective _

lemma π_eq_zero (a : B.Hom X Y) : S.π a = 0 ↔ a ∈ S.group X Y :=
  QuotientAddGroup.eq_zero_iff _

lemma π_eq (a b : B.Hom X Y) : S.π a = S.π b ↔ a - b ∈ S.group X Y := by
  rw [← π_eq_zero,map_sub,sub_eq_zero]

lemma pre_π (f : X ⟶ Y) (a : B.Hom Y Z) :
    S.quotient.pre f (S.π a) = S.π (B.pre f a) := rfl

lemma post_π (a : B.Hom X Y) (f : Y ⟶ Z) :
    S.quotient.post (S.π a) f = S.π (B.post a f) := rfl

end Sub
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bimod
