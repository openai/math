module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGPair
public import Mathlib.CategoryTheory.Functor.Category

/-!
# Functorial theories

By a `Theory` we mean simply cochain complexes contravariantly functorial
on a category, here concretely in the `DG` model. We also consider natural
(cochain-level) maps and pairings of theories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

structure Theory (C : Type u) [Category.{v} C] where
  obj : C → DG
  pull : ∀ {X Y : C}, (X ⟶ Y) → (obj Y).Hom (obj X)
  pull_id (X) (x) : pull (𝟙 X) x = x
  pull_comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) (z) :
    pull (f ≫ g) z = pull f (pull g z)

namespace Theory

attribute [simp] pull_id pull_comp

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

structure Hom (T U : Theory C) (k : ℤ := 0) where
  app : ∀ X, (T.obj X).Hom (U.obj X) k
  natural {X Y : C} (f : X ⟶ Y) (x) :
    app X (T.pull f x) = U.pull f (app Y x)

structure Pair (T U V : Theory C) where
  app : ∀ X, DG.Pair (T.obj X) (U.obj X) (V.obj X)
  natural {X Y : C} (f : X ⟶ Y) (x) (y) :
    V.pull f (app Y x y) = app X (T.pull f x) (U.pull f y)

class Linear (T : Theory C) (R : Type) [CommRing R] [∀ X, Module R (T.obj X)] : Prop where
  obj (X) : (T.obj X).Linear R
  pull {X Y : C} (f : X ⟶ Y) : (T.pull f).Linear R

attribute [instance] Linear.obj

variable {T U V W : Theory C} {k l : ℤ}
  {R S : Type} [CommRing R] [CommRing S]

@[simp] lemma pull_smul (T : Theory C) [∀ X, Module R (T.obj X)] [T.Linear R]
    {X Y} (f : X ⟶ Y) (r : R) (x) : T.pull f (r • x) = r • T.pull f x :=
  Linear.pull f r x

lemma pull_linear (T : Theory C) (R : Type) [CommRing R]
    [∀ X, Module R (T.obj X)] [T.Linear R] {X Y} (f : X ⟶ Y) :
    (T.pull f).Linear R :=
  Linear.pull f

instance (T : Theory C) : T.Linear ℤ where
  obj _ := inferInstance
  pull _ := DG.Hom.linear_int _

/-- Restrict a theory along a functor. -/
@[instance_reducible] def pre (T : Theory C) (F : C' ⥤ C) : Theory C' where
  obj X := T.obj (F.obj X)
  pull f := T.pull (F.map f)
  pull_id X x := by rw [F.map_id, T.pull_id]
  pull_comp f g _ := by rw [F.map_comp, T.pull_comp]

lemma pre_pre (T : Theory C) (F : C' ⥤ C) (G : C'' ⥤ C') :
    (T.pre F).pre G = T.pre (G ⋙ F) := rfl

lemma pre_identity (T : Theory C) : T.pre (𝟭 _) = T := rfl

lemma pre_obj (T : Theory C) (F : C' ⥤ C) (X) : (T.pre F).obj X = T.obj (F.obj X) := rfl

lemma pre_pull (T : Theory C) (F : C' ⥤ C) {X Y} (f : X ⟶ Y) :
    (T.pre F).pull f = T.pull (F.map f) := rfl

instance preModule (T : Theory C) (F : C' ⥤ C) [∀ X, Module R (T.obj X)] (X) :
    Module R ((T.pre F).obj X) :=
  (inferInstance : Module R (T.obj (F.obj X)))

instance (T : Theory C) (F : C' ⥤ C) [∀ X, Module R (T.obj X)] [T.Linear R] :
    (T.pre F).Linear R where
  obj X := (inferInstance : (T.obj (F.obj X)).Linear R)
  pull f := T.pull_linear R (F.map f)

namespace Hom

@[ext] lemma ext {α β : T.Hom U k} (h : ∀ X x, α.app X x = β.app X x) : α = β := by
  have e : α.app = β.app := funext fun X => DG.Hom.ext (h X)
  cases α; cases β
  congr

/-- Objectwise semilinearity. -/
def Semilinear (α : T.Hom U k) [∀ X, Module R (T.obj X)] [∀ X, Module S (U.obj X)]
    (σ : R →+* S) : Prop :=
  ∀ X, (α.app X).Semilinear σ

abbrev Linear (α : T.Hom U k) (R : Type) [CommRing R]
    [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)] : Prop :=
  α.Semilinear (.id R)

lemma Semilinear.map_smul {α : T.Hom U k} [∀ X, Module R (T.obj X)] [∀ X, Module S (U.obj X)]
    {σ : R →+* S} (h : α.Semilinear σ) (X) (r : R) (x) :
    α.app X (r • x) = σ r • α.app X x :=
  h X r x

lemma Linear.map_smul {α : T.Hom U k} [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)]
    (h : α.Linear R) (X) (r : R) (x) :
    α.app X (r • x) = r • α.app X x :=
  h X r x

@[instance_reducible] def pre (α : T.Hom U k) (F : C' ⥤ C) : (T.pre F).Hom (U.pre F) k where
  app X := α.app (F.obj X)
  natural f x := α.natural (F.map f) x

lemma pre_app (α : T.Hom U k) (F : C' ⥤ C) (X) :
    (α.pre F).app X = α.app (F.obj X) := rfl

lemma Semilinear.pre {α : T.Hom U k} [∀ X, Module R (T.obj X)] [∀ X, Module S (U.obj X)]
    {σ : R →+* S} (h : α.Semilinear σ) (F : C' ⥤ C) :
    (α.pre F).Semilinear σ :=
  fun X => h (F.obj X)

def cast (α : T.Hom U k) (e : k = l) : T.Hom U l where
  app X := (α.app X).cast e
  natural f x := α.natural f x

def compose (β : U.Hom V l) (α : T.Hom U k) : T.Hom V (k+l) where
  app X := (β.app X).compose (α.app X)
  natural f x := by simp [α.natural, β.natural]

def composeLeft (β : U.Hom V) (α : T.Hom U k) : T.Hom V k :=
  (β.compose α).cast (add_zero k)

def composeRight (β : U.Hom V k) (α : T.Hom U) : T.Hom V k :=
  (β.compose α).cast (zero_add k)

def comp (β : U.Hom V) (α : T.Hom U) : T.Hom V :=
  β.compose α

@[simp] lemma cast_app (α : T.Hom U k) (e : k = l) (X) :
    (α.cast e).app X = (α.app X).cast e := rfl

@[simp] lemma compose_app (β : U.Hom V l) (α : T.Hom U k) (X) :
    (β.compose α).app X = (β.app X).compose (α.app X) := rfl

@[simp] lemma composeLeft_app (β : U.Hom V) (α : T.Hom U k) (X) :
    (β.composeLeft α).app X = (β.app X).composeLeft (α.app X) := rfl

@[simp] lemma composeRight_app (β : U.Hom V k) (α : T.Hom U) (X) :
    (β.composeRight α).app X = (β.app X).composeRight (α.app X) := rfl

@[simp] lemma comp_app (β : U.Hom V) (α : T.Hom U) (X) :
    (β.comp α).app X = (β.app X).comp (α.app X) := rfl

section

variable {R' : Type} [CommRing R']
  [∀ X, Module R (T.obj X)] [∀ X, Module S (U.obj X)] [∀ X, Module R' (V.obj X)]
  {σ : R →+* S} {τ : S →+* R'}

lemma Semilinear.compose {β : U.Hom V l} {α : T.Hom U k}
    (hβ : β.Semilinear τ) (hα : α.Semilinear σ) :
    (β.compose α).Semilinear (τ.comp σ) :=
  fun X => (hβ X).compose (hα X)

lemma Semilinear.composeLeft {β : U.Hom V} {α : T.Hom U k}
    (hβ : β.Semilinear τ) (hα : α.Semilinear σ) :
    (β.composeLeft α).Semilinear (τ.comp σ) :=
  fun X => (hβ X).composeLeft (hα X)

lemma Semilinear.composeRight {β : U.Hom V k} {α : T.Hom U}
    (hβ : β.Semilinear τ) (hα : α.Semilinear σ) :
    (β.composeRight α).Semilinear (τ.comp σ) :=
  fun X => (hβ X).composeRight (hα X)

lemma Semilinear.comp {β : U.Hom V} {α : T.Hom U}
    (hβ : β.Semilinear τ) (hα : α.Semilinear σ) :
    (β.comp α).Semilinear (τ.comp σ) :=
  fun X => (hβ X).comp (hα X)

end
end Hom

def id (T : Theory C) : T.Hom T where
  app X := (T.obj X).id
  natural _ _ := rfl

@[simp] lemma id_app (T : Theory C) (X) : T.id.app X = (T.obj X).id := rfl

lemma id_linear (T : Theory C) (R : Type) [CommRing R] [∀ X, Module R (T.obj X)] :
    T.id.Linear R :=
  fun _ _ _ => rfl

/-- Pull back along a natural transformation. -/
@[instance_reducible] def nat (T : Theory C) {F G : C' ⥤ C} (η : F ⟶ G) :
    (T.pre G).Hom (T.pre F) where
  app X := T.pull (η.app X)
  natural {X Y} f x := by
    change T.pull _ (T.pull (G.map f) _) = T.pull (F.map f) (T.pull _ _)
    rw [← T.pull_comp, ← T.pull_comp, η.naturality]

lemma nat_app (T : Theory C) {F G : C' ⥤ C} (η : F ⟶ G) (X) :
    (T.nat η).app X = T.pull (η.app X) := rfl

lemma nat_linear (T : Theory C) (R : Type) [CommRing R] [∀ X, Module R (T.obj X)] [T.Linear R]
    {F G : C' ⥤ C} (η : F ⟶ G) : (T.nat η).Linear R :=
  fun X => T.pull_linear R (η.app X)

namespace Pair

@[ext] lemma ext {p q : T.Pair U V} (h : ∀ X x y, p.app X x y = q.app X x y) : p = q := by
  have e : p.app = q.app := funext fun X => DG.Pair.ext (h X)
  cases p; cases q
  congr

def Bilinear (p : T.Pair U V) (R : Type) [CommRing R]
    [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)] [∀ X, Module R (V.obj X)] : Prop :=
  ∀ X, (p.app X).Bilinear R

variable {T' U' V' : Theory C}

/-- Compatibility of pairings with given morphisms on the two inputs and the output. -/
def CommSq (p : T.Pair U V) (q : T'.Pair U' V')
    (α : T.Hom T') (β : U.Hom U') (γ : V.Hom V') : Prop :=
  ∀ X x y, γ.app X (p.app X x y) = q.app X (α.app X x) (β.app X y)

@[instance_reducible] def pre (p : T.Pair U V) (F : C' ⥤ C) :
    (T.pre F).Pair (U.pre F) (V.pre F) where
  app X := p.app (F.obj X)
  natural f x y := p.natural (F.map f) x y

lemma pre_app (p : T.Pair U V) (F : C' ⥤ C) (X) :
    (p.pre F).app X = p.app (F.obj X) := rfl

lemma Bilinear.pre {p : T.Pair U V}
    [∀ X, Module R (T.obj X)] [∀ X, Module R (U.obj X)] [∀ X, Module R (V.obj X)]
    (h : p.Bilinear R) (F : C' ⥤ C) : (p.pre F).Bilinear R :=
  fun X => h (F.obj X)

lemma commSq_nat (p : T.Pair U V) {F G : C' ⥤ C} (η : F ⟶ G) :
    (p.pre G).CommSq (p.pre F) (T.nat η) (U.nat η) (V.nat η) :=
  fun X x y => p.natural (η.app X) x y

namespace CommSq

variable {p : T.Pair U V} {q : T'.Pair U' V'}
  {α : T.Hom T'} {β : U.Hom U'} {γ : V.Hom V'}

lemma pre (h : p.CommSq q α β γ) (F : C' ⥤ C) :
    (p.pre F).CommSq (q.pre F) (α.pre F) (β.pre F) (γ.pre F) :=
  fun X x y => h (F.obj X) x y

lemma trans {T'' U'' V'' : Theory C} {r : T''.Pair U'' V''}
    {α' : T'.Hom T''} {β' : U'.Hom U''} {γ' : V'.Hom V''}
    (h : p.CommSq q α β γ) (h' : q.CommSq r α' β' γ') :
    p.CommSq r (α'.comp α) (β'.comp β) (γ'.comp γ) := by
  intro X x y
  simp only [Hom.comp_app, DG.Hom.comp_apply]
  rw [h X, h' X]

end CommSq
end Pair
end Theory
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
