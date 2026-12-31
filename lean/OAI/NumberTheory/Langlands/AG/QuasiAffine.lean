module

public import OAI.NumberTheory.Langlands.AG.ProjectiveDefs

/-!
# Quasi-affine schemes and morphisms

We include quasi-compactness and define via ampleness. Equivalence with
quasi-compact open subschemes of affines follows in `AmpleAPI`.
-/

@[expose] public section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k]

/-- Quasi-affine (includes quasi-compact). -/
def IsQuasiAffine (X : Space k) : Prop :=
  Ample (.one X)

variable {X Y : Space k}

/-- Quasi-affine morphism (includes quasi-compact). -/
def QuasiAffine (f : X ⟶ Y) : Prop :=
  RelAmple f (.one X)

variable {f : X ⟶ Y}

lemma IsQuasiAffine.ample_one (h : IsQuasiAffine X) : Ample (.one X) := h

lemma QuasiAffine.relAmple_one (h : QuasiAffine f) : RelAmple f (.one X) := h

lemma QuasiAffine.isQuasiAffine (h : QuasiAffine f) (hy : IsAffine Y) : IsQuasiAffine X :=
  h.relAmple_one.ample hy

lemma QuasiAffine.base {X' Y' : Space k} {g : X' ⟶ X} {f' : X' ⟶ Y'} {g' : Y' ⟶ Y}
    (h : QuasiAffine f) (s : IsPullback g f' f g') : QuasiAffine f' :=
  h.relAmple_one.base s

end OAI.NumberTheory.Langlands.AG
