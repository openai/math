module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Pair.EvalPair

/-!
# Routes between theories

An interface for maps on the cohomology of all diagrams, natural in all degrees.
Can originate e.g. from a zigzag of quasi-isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

open Dia

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {D E K L : Dia C} {k l m n : ℤ}
  {T U V W : Theory C}
  {R S : Type} [CommRing R] [CommRing S]
  {T' U' V' T'' U'' V'' : Theory C}

namespace Theory

structure Route (T U : Theory C) where
  ev : ∀ D : Dia C, (D.ev T).Hom (D.ev U)
  natural : ∀ {D E : Dia C} {k} (f : D.Hom E k) x, ev D (f.ev T x) = f.ev U (ev E x)

@[instance_reducible] def Hom.route (α : T.Hom U) : T.Route U where
  ev := α.ev
  natural := α.ev_natural

lemma Hom.route_ev (α : T.Hom U) (D : Dia C) :
    α.route.ev D = α.ev D := rfl

namespace Route

@[ext] lemma ext {a b : T.Route U} (h : ∀ D x, a.ev D x = b.ev D x) : a = b := by
  have e : a.ev = b.ev := funext fun D => DG.Hom.ext (h D)
  cases a; cases b; congr

/-- The map on singletons. -/
@[instance_reducible] def vertex (a : T.Route U) (X : C) :
    (T.obj X).H.Hom (U.obj X).H :=
  a.ev (of X)

lemma vertex_natural (a : T.Route U) {X Y} (f : X ⟶ Y) (y) :
    a.vertex X ((T.pull f).H y) = (U.pull f).H (a.vertex Y y) :=
  a.natural (ofHom f) y

@[instance_reducible] def pre (a : T.Route U) (F : C' ⥤ C) :
    (T.pre F).Route (U.pre F) where
  ev D := a.ev (D.map F)
  natural f := a.natural (f.map F)

lemma pre_ev (a : T.Route U) (F : C' ⥤ C) (D : Dia C') :
    (a.pre F).ev D = a.ev (D.map F) := rfl

lemma pre_natural (a : T.Route U) {F G : C' ⥤ C} (η : F ⟶ G) (D : Dia C') (x) :
    (a.pre F).ev D ((T.nat η).ev D x) = (U.nat η).ev D ((a.pre G).ev D x) :=
  a.natural (D.nat η) x

@[instance_reducible] def id (T : Theory C) : T.Route T where
  ev D := (D.ev T).id
  natural _ _ := rfl

@[simp] lemma id_ev (T : Theory C) (D : Dia C) : (id T).ev D = (D.ev T).id := rfl

@[instance_reducible] def comp (b : U.Route V) (a : T.Route U) : T.Route V where
  ev D := (b.ev D).comp (a.ev D)
  natural f x := by simp [natural]

@[simp] lemma comp_ev (b : U.Route V) (a : T.Route U) (D : Dia C) (x) :
    (b.comp a).ev D x = b.ev D (a.ev D x) := rfl

def Bijective (a : T.Route U) : Prop :=
  ∀ D, Function.Bijective (a.ev D)

variable {a : T.Route U} {b : U.Route V}

lemma Bijective.comp (hb : b.Bijective) (ha : a.Bijective) : (b.comp a).Bijective :=
  fun D => (hb D).comp (ha D)

lemma Bijective.pre (ha : a.Bijective) (F : C' ⥤ C) : (a.pre F).Bijective :=
  fun D => ha (D.map F)

def inverse (a : T.Route U) (ha : a.Bijective) : U.Route T where
  ev D := (a.ev D).inverse₀ (ha D)
  natural {D _ _} f x := (ha D).1 (by rw [natural]; simp)

@[simp] lemma inverse_apply (ha : a.Bijective) (D : Dia C) (x) :
    (a.inverse ha).ev D (a.ev D x) = x :=
  DG.Hom.inverse₀_apply ..

@[simp] lemma apply_inverse (ha : a.Bijective) (D : Dia C) (x) :
    a.ev D ((a.inverse ha).ev D x) = x :=
  DG.Hom.apply_inverse₀ ..

lemma Bijective.inverse (ha : a.Bijective) : (a.inverse ha).Bijective :=
  fun D => Function.bijective_iff_has_inverse.mpr
    ⟨_, apply_inverse ha D, inverse_apply ha D⟩

def Semilinear (a : T.Route U) (σ : R →+* S)
    [∀ X, Module R (T.obj X)] [T.Linear R]
    [∀ X, Module S (U.obj X)] [U.Linear S] : Prop :=
  ∀ D, (a.ev D).Semilinear σ

abbrev Linear (a : T.Route U) (R : Type) [CommRing R]
    [∀ X, Module R (T.obj X)] [T.Linear R]
    [∀ X, Module R (U.obj X)] [U.Linear R] : Prop :=
  a.Semilinear (RingHom.id R)

section

variable {S' : Type} [CommRing S'] {σ : R →+* S} {τ : S →+* S'}
  [∀ X, Module R (T.obj X)] [T.Linear R]
  [∀ X, Module S (U.obj X)] [U.Linear S]
  [∀ X, Module S' (V.obj X)] [V.Linear S']

lemma Semilinear.pre (h : a.Semilinear σ) (F : C' ⥤ C) : (a.pre F).Semilinear σ :=
  fun D => h (D.map F)

lemma Semilinear.comp (hb : b.Semilinear τ) (ha : a.Semilinear σ) :
    (b.comp a).Semilinear (τ.comp σ) :=
  fun D => (hb D).comp (ha D)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Hom.Semilinear.route
    {α : T.Hom U} (h : α.Semilinear σ) : α.route.Semilinear σ :=
  h.ev

end

section

variable [∀ X, Module R (T.obj X)] [T.Linear R]
  [∀ X, Module R (U.obj X)] [U.Linear R]
  [∀ X, Module R (V.obj X)] [V.Linear R]

lemma Linear.pre (h : a.Linear R) (F : C' ⥤ C) : (a.pre F).Linear R :=
  Semilinear.pre h F

lemma Linear.comp (hb : b.Linear R) (ha : a.Linear R) :
    (b.comp a).Linear R :=
  without_expected_type Semilinear.comp hb ha

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Theory.Hom.Linear.route
    {α : T.Hom U} (h : α.Linear R) : α.route.Linear R :=
  h.ev

lemma Linear.inverse (h : a.Linear R) (ha : a.Bijective) :
    (a.inverse ha).Linear R :=
  fun D => DG.Hom.Linear.inverse (h D) (ha D)

end

/-- Commutation with a unary operation (e.g. conjugation or a coefficient change). -/
def Square (a : T.Route U) (a' : T'.Route U') (α : T.Hom T' k) (β : U.Hom U' k) : Prop :=
  ∀ D x, a'.ev D (α.ev D x) = β.ev D (a.ev D x)

namespace Square

variable {a' : T'.Route U'} {b' : U'.Route V'}
  {α : T.Hom T' k} {β : U.Hom U' k} {γ : V.Hom V' k}

lemma pre (h : a.Square a' α β) (F : C' ⥤ C) :
    (a.pre F).Square (a'.pre F) (α.pre F) (β.pre F) :=
  fun D => h (D.map F)

lemma comp (hb : b.Square b' β γ) (ha : a.Square a' α β) :
    (b.comp a).Square (b'.comp a') α γ :=
  fun D x => by rw [comp_ev, comp_ev, ha, hb]

lemma inverse (h : a.Square a' α β) (ha : a.Bijective) (ha' : a'.Bijective) :
    (a.inverse ha).Square (a'.inverse ha') β α :=
  fun D x => (ha' D).1 (by rw [apply_inverse, h, apply_inverse])

lemma route {f : T.Hom U} {f' : T'.Hom U'}
    (h : ∀ X x, f'.app X (α.app X x) = β.app X (f.app X x)) :
    f.route.Square f'.route α β := by
  have e : f'.composeLeft α = β.composeRight f := Hom.ext h
  intro D x
  simpa [Hom.route_ev] using congrArg (fun z => z.ev D x) e

end Square
end Route

variable [ProdCat C] [ProdCat C']

namespace Pair

/-- Compatibility of routes with pairings. -/
def Transport (p : T.Pair U V) (q : T'.Pair U' V')
    (a : T.Route T') (b : U.Route U') (c : V.Route V') : Prop :=
  ∀ D E x y, c.ev (D.tensor E) (p.ev D E x y) = q.ev D E (a.ev D x) (b.ev E y)

lemma CommSq.route
    {p : T.Pair U V} {q : T'.Pair U' V'}
    {α : T.Hom T'} {β : U.Hom U'} {γ : V.Hom V'}
    (h : p.CommSq q α β γ) :
    p.Transport q α.route β.route γ.route :=
  h.ev

namespace Transport

variable {p : T.Pair U V} {q : T'.Pair U' V'} {r : T''.Pair U'' V''}
  {a : T.Route T'} {b : U.Route U'} {c : V.Route V'}
  {a' : T'.Route T''} {b' : U'.Route U''} {c' : V'.Route V''}

lemma comp (h' : q.Transport r a' b' c') (h : p.Transport q a b c) :
    p.Transport r (a'.comp a) (b'.comp b) (c'.comp c) :=
  fun D E x y => by simp [h D E, h' D E]

lemma inverse (h : p.Transport q a b c)
    (ha : a.Bijective) (hb : b.Bijective) (hc : c.Bijective) :
    q.Transport p (a.inverse ha) (b.inverse hb) (c.inverse hc) :=
  fun D E x y => (hc _).1 (by simp [h D E])

lemma pre (h : p.Transport q a b c) (F : C' ⥤ C) :
    (p.pre F).Transport (q.pre F) (a.pre F) (b.pre F) (c.pre F) := by
  intro D E x y
  rw [ev_pre, ev_pre, Route.pre_ev, Route.pre_ev, Route.pre_ev]
  erw [c.natural, h]
  rfl

lemma vertex (h : p.Transport q a b c) (X : C) (x y) :
    c.vertex X ((p.app X).H x y) = (q.app X).H (a.vertex X x) (b.vertex X y) := by
  rw [← ev_diag, ← ev_diag]
  erw [Route.vertex, Route.vertex, Route.vertex, c.natural, h]
  rfl

end Transport
end Pair
end Theory
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
