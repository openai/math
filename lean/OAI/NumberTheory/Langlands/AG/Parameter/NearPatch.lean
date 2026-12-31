module

public import OAI.NumberTheory.Langlands.AG.VDivNear

/-! # Split cover: choices plus open -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Parameter
open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X U : Space k} {G : GD X}
    {A B : CommAlgCat.{0} k}

variable (t : Parameter G) (f : U ⟶ X)

def Fresh (x : X A) := IsUnit (t.val x)

lemma fresh_map {x : X A} (hx : t.Fresh x) (φ : A ⟶ B) :
    t.Fresh (X.map φ x) := by
  rw [Fresh, ← t.map]; exact IsUnit.map φ.hom hx

def split (_ : U ⟶ X) : Space k where
  obj A := U A ⊕ {x : X A // t.Fresh x}
  map φ
    | .inl u => .inl (U.map φ u)
    | .inr x => .inr ⟨_, t.fresh_map x.2 φ⟩
  map_id
    | .inl _ => congrArg Sum.inl (U.map_id _)
    | .inr _ => congrArg Sum.inr (Subtype.ext (X.map_id _))
  map_comp _ _
    | .inl _ => congrArg Sum.inl (U.map_comp ..)
    | .inr _ => congrArg Sum.inr (Subtype.ext (X.map_comp ..))

def pour : t.split f ⟶ X where
  app
    | .inl u => f.app u
    | .inr x => x.val
  naturality φ
    | .inl u => f.naturality φ u
    | .inr _ => rfl

def inChoice : U ⟶ t.split f where
  app := Sum.inl
  naturality _ _ := rfl

abbrev RestrictV (L : VLine t) := L.pull (G.restrictMap f) (t.choicesAway f)

variable {t f}

lemma fresh_iff {x y : X A} {a} (e : G.Edge a x y) : t.Fresh x ↔ t.Fresh y := by
  rw [Fresh,Fresh,t.inv e]

lemma choices_fresh {x : t.split f A} :
    (∃ u, x = Sum.inl u) ∨ t.Fresh ((t.pour f).app x) := by
  cases x
  · exact .inl ⟨_,rfl⟩
  · rename_i y
    exact .inr y.2

lemma ZarNear.pour (h : t.ZarNear f) : ZarSurj (t.pour f) := by
  intro A x p
  by_cases hp : t.val x ∈ p.asIdeal
  · refine (h x p hp).mono ?_
    rintro _ _ ⟨u,e⟩
    exact ⟨Sum.inl u,e⟩
  · refine ⟨t.val x,hp,fun _ φ hφ => ⟨Sum.inr ⟨_,?_⟩,rfl⟩⟩
    rw [Fresh,← t.map]; exact hφ

lemma choice_edge {x y : U A} {a} (e : G.Edge a (f.app x) (f.app y)) :
    (G.restrict f).Edge ⟨x,y,a,e⟩ x y := ⟨rfl,rfl⟩

end OAI.NumberTheory.Langlands.AG.Parameter
