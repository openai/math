module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff

/-! # Relative operations on coefficients -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

variable {X Y Z : Spc}

namespace Coeff

@[instance_reducible]
def Arrow (u : Y ⟶ X) (A : Coeff X) (B : Coeff Y) := Hom (A.pull u) B

namespace Arrow

def id (A : Coeff X) : Arrow (𝟙 X) A A := A.id

variable {u : Y ⟶ X} {v : Z ⟶ Y} {A : Coeff X} {B : Coeff Y} {C : Coeff Z}

instance : AddCommGroup (Arrow u A B) := inferInstanceAs (AddCommGroup ((A.pull u).Hom B))

abbrev hom (f : Arrow u A B) : (A.pull u).Hom B := f

def comp (g : Arrow v B C) (f : Arrow u A B) : Arrow (v ≫ u) A C :=
  g.hom.comp (f.hom.pull v)

lemma comp_app (g : Arrow v B C) (f : Arrow u A B) {U} (w : U ⟶ Z) :
    (g.comp f).app w = (g.app w).comp (f.app (w ≫ v)) := rfl

def Cartesian (f : Arrow u A B) : Prop :=
  ∀ ⦃U⦄ (w : U ⟶ Y) (i), Function.Bijective ((f.app w).f i)

end Arrow

abbrev Hom.arrow {A B : Coeff X} (f : A.Hom B) : Arrow (𝟙 X) A B := f

def Pair.Compatible {A B C : Coeff X} {A' B' C' : Coeff Y}
    {u : Y ⟶ X} (p : Pair A B C) (p' : Pair A' B' C')
    (f : Arrow u A A') (g : Arrow u B B') (h : Arrow u C C') : Prop :=
  (p.pull u).Comm p' f g h

end Coeff

open Coeff (Arrow)

structure Op where
  obj {X : Spc} : Coeff X → Coeff X
  map {X Y : Spc} {u : Y ⟶ X} {A B} :
    Arrow u A B →+ Arrow u (obj A) (obj B)
  pair {X : Spc} {A B C : Coeff X} :
    A.Pair B C → (obj A).Pair (obj B) (obj C)
  map_id {X : Spc} (A : Coeff X) : map (Arrow.id A) = Arrow.id (obj A)
  map_comp {X Y Z : Spc} {u : Y ⟶ X} {v : Z ⟶ Y} {A B C}
    (g : Arrow v B C) (f : Arrow u A B) : map (g.comp f) = (map g).comp (map f)
  cartesian {X Y : Spc} {u : Y ⟶ X} {A B} {f : Arrow u A B} :
    f.Cartesian → (map f).Cartesian
  compatible {X Y : Spc} {A B C : Coeff X} {A' B' C' : Coeff Y} {u : Y ⟶ X}
    {p : A.Pair B C} {p' : A'.Pair B' C'}
    {f : Arrow u A A'} {g : Arrow u B B'} {h : Arrow u C C'} :
    p.Compatible p' f g h → (pair p).Compatible (pair p') (map f) (map g) (map h)

namespace Op

variable (S T : Op)
variable {A B C : Coeff X}

def mapX : A.Hom B →+ (S.obj A).Hom (S.obj B) := S.map (u := 𝟙 X)

lemma mapX_id : S.mapX A.id = (S.obj A).id := S.map_id A

lemma mapX_comp (g : B.Hom C) (f : A.Hom B) :
    S.mapX (g.comp f) = (S.mapX g).comp (S.mapX f) :=
  S.map_comp g.arrow f.arrow

lemma comm {A' B' C' : Coeff X} {p : A.Pair B C} {p' : A'.Pair B' C'}
    {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'}
    (hc : p.Comm p' f g h) :
    (S.pair p).Comm (S.pair p') (S.mapX f) (S.mapX g) (S.mapX h) :=
  S.compatible (f := f.arrow) (g := g.arrow) (h := h.arrow) hc

@[instance_reducible]
def identity : Op where
  obj A := A
  map := AddMonoidHom.id _
  pair p := p
  map_id _ := rfl
  map_comp _ _ := rfl
  cartesian h := h
  compatible h := h

@[instance_reducible]
def comp : Op where
  obj A := S.obj (T.obj A)
  map := S.map.comp T.map
  pair p := S.pair (T.pair p)
  map_id A := by rw [AddMonoidHom.comp_apply, T.map_id, S.map_id]
  map_comp g f := by simp [map_comp]
  cartesian h := S.cartesian (T.cartesian h)
  compatible h := S.compatible (T.compatible h)

@[ext]
structure Hom where
  app {X : Spc} (A : Coeff X) : (S.obj A).Hom (T.obj A)
  natural {X Y : Spc} {A B} {u : Y ⟶ X} (f : Arrow u A B) :
    (T.map f).comp (app A).arrow = (app B).arrow.comp (S.map f)
  pair {X : Spc} {A B C : Coeff X} (p : A.Pair B C) :
    (S.pair p).Comm (T.pair p) (app A) (app B) (app C)

def id : S.Hom S where
  app _ := Coeff.id _
  natural _ := rfl
  pair _ _ _ _ _ _ _ _ _ := rfl

namespace Hom

variable {S T} (h : S.Hom T)

lemma natural_app {B : Coeff Y} {u : Y ⟶ X} (f : Arrow u A B)
    {U} (w : U ⟶ Y) (i) (x) :
    ((T.map f).app w).f i (((h.app A).app (w ≫ u)).f i x) =
      ((h.app B).app w).f i (((S.map f).app w).f i x) :=
  congrArg (fun g => (g.app w).f i x) (h.natural f)

lemma naturalX (f : A.Hom B) :
    (T.mapX f).comp (h.app A) = (h.app B).comp (S.mapX f) :=
  h.natural f.arrow

def comp {R : Op} (k : T.Hom R) (h : S.Hom T) : S.Hom R where
  app A := (k.app A).comp (h.app A)
  natural {X Y A B u} f := by
    apply Coeff.Hom.ext
    funext U w
    ext i x
    change ((R.map f).app w).f i (((k.app A).app (w ≫ u)).f i
      (((h.app A).app (w ≫ u)).f i x)) = _
    rw [natural_app, natural_app]
    rfl
  pair p := by
    intro U w i j n e x y
    simp only [Coeff.Hom.comp_app, Cx.Hom.comp_f, AddMonoidHom.comp_apply, h.pair p w e, k.pair p w e]

def whisker (R : Op) : (R.comp S).Hom (R.comp T) where
  app A := R.mapX (h.app A)
  natural {_ _ A B _} f :=
    (R.map_comp _ (h.app A).arrow).symm.trans <|
      (congrArg R.map (h.natural f)).trans (R.map_comp (h.app B).arrow _)
  pair p := R.comm (h.pair p)

variable {R : Op} (η : identity.Hom R)

def insert : S.Hom (R.comp S) where
  app A := η.app (S.obj A)
  natural f := η.natural (S.map f)
  pair p := η.pair (S.pair p)

lemma whisker_id : (S.id).whisker R = (R.comp S).id :=
  Hom.ext (funext fun _ => funext fun _ => R.mapX_id)

lemma whisker_comp {V : Op} (k : T.Hom V) :
    (k.comp h).whisker R = (k.whisker R).comp (h.whisker R) :=
  Hom.ext (funext fun _ => funext fun _ => R.mapX_comp ..)

lemma whisker_insert :
    (h.whisker R).comp η.insert = η.insert.comp h :=
  Hom.ext (funext fun _ => funext fun A => η.naturalX (h.app A))

end Hom
end Op
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
