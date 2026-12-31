module

public import OAI.NumberTheory.Langlands.AG.GD.SimplicialPair
public import OAI.NumberTheory.Langlands.AG.ZariskiDefs
public import OAI.NumberTheory.Langlands.AG.Acyclic

/-! # Groupoids presenting their equivariant operational theory acyclically -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD
open Space

variable {k : Type} [CommRing k] {X Y U V S T : Space k} {G : GD X} {H : GD Y}

variable {c : U ⟶ T} {f : U ⟶ X}

def Map.cross {A} (M : Map (pair c) G f) (x y : U A)
    (h : c.app x = c.app y) : G.arr A := M.arr.app ⟨(x,y),h⟩

lemma Map.cross_edge {A} (M : Map (pair c) G f) (x y : U A) (h) :
    G.Edge (M.cross x y h) (f.app x) (f.app y) :=
  ⟨M.src _, M.tgt _⟩

/-- Splitting descent data by a single object after a base change. -/
structure Cone (M : Map (pair c) G f) (p : S ⟶ T) (y : S ⟶ X) where
  leg {A} (u : U A) (s : S A) (h : c.app u = p.app s) : G.arr A
  edge {A} (u : U A) (s : S A) (h) : G.Edge (leg u s h) (f.app u) (y.app s)
  natural {A B} (φ : A ⟶ B) (u s h) :
    G.arr.map φ (leg u s h) = leg (U.map φ u) (S.map φ s) (by simp [h])
  comp {A} (u v : U A) (s : S A) (h i) :
    G.comp (M.cross u v h) (leg v s i) ((M.cross_edge u v h).link (edge v s i)) =
      leg u s (h.trans i)

variable [BM (Space k)] [Biv (Space k)]

structure Acyclic (G : GD X) : Prop where
  obj : Zariski X
  arr : Zariski G.arr
  src : BAcyclic G.src
  lift {U T : Space k} {c : U ⟶ T} {f : U ⟶ X} (hc : ZarSurj c)
    (M : Map (pair c) G f) {S : Space k} [Good S] (p : S ⟶ T) :
    ∃ (V : Space k) (a : V ⟶ S) (y : V ⟶ X),
      BAcyclic a ∧ Nonempty (Cone M (a ≫ p) y)

end OAI.NumberTheory.Langlands.AG.GD
