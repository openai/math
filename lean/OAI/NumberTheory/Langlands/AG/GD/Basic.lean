module

public import OAI.NumberTheory.Langlands.AG.SpaceBasic

/-!
# Groupoid spaces

For equivariant and local calculations. We make no ambient stack assumptions:
just use presentations.
-/

@[expose] public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
variable {k : Type} [CommRing k]

/-- Groupoid structure on a space. -/
structure GD (X : Space k) where
  arr : Space k
  src : arr ⟶ X
  tgt : arr ⟶ X
  id : X ⟶ arr
  inv : arr ⟶ arr
  comp {A} (a b : arr A) (h : tgt.app a = src.app b) : arr A
  map_comp {A B} (φ : A ⟶ B) (a b : arr A) (h) :
    arr.map φ (comp a b h) = comp (arr.map φ a) (arr.map φ b) (by simp [h])
  src_id {A} (x : X A) : src.app (id.app x) = x
  tgt_id {A} (x : X A) : tgt.app (id.app x) = x
  src_inv {A} (a : arr A) : src.app (inv.app a) = tgt.app a
  tgt_inv {A} (a : arr A) : tgt.app (inv.app a) = src.app a
  src_comp {A} (a b : arr A) (h) : src.app (comp a b h) = src.app a
  tgt_comp {A} (a b : arr A) (h) : tgt.app (comp a b h) = tgt.app b
  id_comp {A} (x : X A) (a : arr A) (h) : comp (id.app x) a h = a
  comp_id {A} (a : arr A) (x : X A) (h) : comp a (id.app x) h = a
  comp_inv {A} (a : arr A) (h) : comp a (inv.app a) h = id.app (src.app a)
  inv_comp {A} (a : arr A) (h) : comp (inv.app a) a h = id.app (tgt.app a)
  assoc {A} (a b c : arr A) (h i) :
    comp (comp a b h) c i =
      comp a (comp b c (by rwa [tgt_comp] at i)) (by rwa [src_comp])

namespace GD
variable {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}

attribute [simp] map_comp src_id tgt_id src_inv tgt_inv src_comp tgt_comp id_comp comp_id
  comp_inv inv_comp

/-- Functor -/
structure Map (G : GD X) (H : GD Y) (f : X ⟶ Y) where
  arr : G.arr ⟶ H.arr
  src {A} (a : G.arr A) : H.src.app (arr.app a) = f.app (G.src.app a)
  tgt {A} (a : G.arr A) : H.tgt.app (arr.app a) = f.app (G.tgt.app a)
  comp {A} (a b : G.arr A) (h) :
    arr.app (G.comp a b h) = H.comp (arr.app a) (arr.app b) (by rw [src, tgt, h])

attribute [simp] Map.src Map.tgt Map.comp

variable {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Identity -/
def refl (G : GD X) : Map G G (𝟙 X) where
  arr := 𝟙 _
  src _ := rfl
  tgt _ := rfl
  comp _ _ _ := rfl

/-- Composition -/
def Map.trans (u : Map G H f) (v : Map H I g) : Map G I (f ≫ g) where
  arr := u.arr ≫ v.arr
  src _ := by simp
  tgt _ := by simp
  comp _ _ _ := by simp

variable {A B : CommAlgCat.{0} k}

/-- Specified endpoints (for avoiding casts) -/
structure Edge (G : GD X) (a : G.arr A) (x y : X A) : Prop where
  src : G.src.app a = x
  tgt : G.tgt.app a = y

variable {x y z : X A} {a b : G.arr A}

lemma edge_id (G : GD X) (x : X A) : G.Edge (G.id.app x) x x := ⟨by simp,by simp⟩

lemma Edge.link (h : G.Edge a x y) (i : G.Edge b y z) :
    G.tgt.app a = G.src.app b := h.tgt.trans i.src.symm

lemma Edge.comp (h : G.Edge a x y) (i : G.Edge b y z) :
    G.Edge (G.comp a b (h.link i)) x z := ⟨by simp [h.src], by simp [i.tgt]⟩

lemma Edge.inv (h : G.Edge a x y) : G.Edge (G.inv.app a) y x :=
  ⟨by simp [h.tgt], by simp [h.src]⟩

lemma Edge.map (h : G.Edge a x y) (φ : A ⟶ B) :
    G.Edge (G.arr.map φ a) (X.map φ x) (X.map φ y) :=
  ⟨by simp [h.src], by simp [h.tgt]⟩

lemma Edge.push (h : G.Edge a x y) (u : Map G H f) :
    H.Edge (u.arr.app a) (f.app x) (f.app y) :=
  ⟨by simp [h.src], by simp [h.tgt]⟩

end GD
end OAI.NumberTheory.Langlands.AG
