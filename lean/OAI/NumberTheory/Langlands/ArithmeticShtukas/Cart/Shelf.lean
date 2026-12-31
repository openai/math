module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Invoice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Walk.Lane

/-!
# Following EP sales

A system of sales acts on seed representations via the trails.
An account functioning uniformly has a stronger property than
following each trail walk: one common system of vertex isomorphisms
works for all good and payable invoices.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT _root_.CategoryTheory DG

variable {I J : Type} {M : Machine I} {N : Machine J}
    {π : J → I} {H : Hedge M} {K : Hedge N} {B : Bridge M N}

variable {x y : Sparse H} {f : (sparse H).graph.edge x y}

namespace Invoice

variable (c : Invoice π K f) (r : Honors π H K)

abbrev trail : Trail K.grove.graph (r.vertex x) (r.vertex y) :=
  .zag (x' := r.vertex c.x') (z := r.vertex c.z) (y' := r.vertex c.y')
    c.i c.a c.b c.j

variable {C : Type} [SmallCategory C]

def Paid (R : K.grove.graph.Rep C) : Prop :=
  IsIso (R.map (show K.grove.graph.edge (r.vertex c.z) (r.vertex c.x') from c.a)) ∧
  IsIso (R.map (show K.grove.graph.edge (r.vertex y) (r.vertex c.y') from c.j))

end Invoice

/-- A choice of one sale per edge. -/
structure Shelf (π : J → I) (H : Hedge M) (K : Hedge N) where
  sale {x y : Sparse H} (f : (sparse H).graph.edge x y) : Invoice π K f

@[instance_reducible]
def Shelf.walk (s : Shelf π H K) (r : Honors π H K) :
    Walk (sparse H).graph K.grove.graph where
  obj := r.vertex
  path f := (s.sale f).trail r

variable {G G' : Graph} {C : Type} [SmallCategory C]
variable {X : ((sparse H).graph.box G).Rep C} {Y : (K.grove.graph.box G').Rep C}

/-- Acceptable shelf at a given right representation. -/
structure Shelf.Valid (s : Shelf π H K) (B : Bridge M N) (r : Honors π H K)
    (Y : (K.grove.graph.box G').Rep C) : Prop where
  good {x y : Sparse H} (f : (sparse H).graph.edge x y) : (s.sale f).Good B
  paid {x y : Sparse H} (f : (sparse H).graph.edge x y) (d) : (s.sale f).Paid r (Y.row d)

abbrev Honors.index (r : Honors π H K) (g : G.Map G') (v : ((sparse H).graph.box G).Obj) :
    (K.grove.graph.box G').Obj :=
  (r.vertex v.1, g.obj v.2)

structure Account (B : Bridge M N) (r : Honors π H K) (g : G.Map G')
    (X : ((sparse H).graph.box G).Rep C) (Y : (K.grove.graph.box G').Rep C) where
  iso (v) : X.obj v ≅ Y.obj (r.index g v)
  vertical (x : Sparse H) {d d'} (e : G.edge d d') :
    (iso (x,d)).inv ≫ X.map (.vertical (G := (sparse H).graph) x e) ≫ (iso (x,d')).hom =
      Y.map (.vertical (G := K.grove.graph) (r.vertex x) (g.map e))
  horizontal {x y : Sparse H} {f : (sparse H).graph.edge x y} (c : Invoice π K f) (d) :
    c.Good B → c.Paid r (Y.row (g.obj d)) →
    (c.trail r).Costs (Y.row (g.obj d))
      ((iso (x,d)).inv ≫ X.map (.horizontal f d) ≫ (iso (y,d)).hom)

variable {r : Honors π H K} {g : G.Map G'}

lemma Account.follows (a : Account B r g X Y) {s} (h : Shelf.Valid s B r Y) :
    ((s.walk r).box g).Follows X Y := by
  refine ⟨⟨a.iso,?_⟩⟩
  intro x y e
  cases e with
  | vertical x f => exact a.vertical x f
  | horizontal f d =>
    exact Trail.costs_map.mpr (a.horizontal (s.sale f) d (h.good f) (h.paid f _))

lemma shift_conj {G : Graph} {Z Z' : G.Rep C} (i : Z' ≅ Z)
    {x y} (e : G.edge x y) {x' y'} (l : Z.obj x ≅ x') (r : Z.obj y ≅ y') :
    (Graph.Rep.isoAt i x ≪≫ l).inv ≫ Z'.map e ≫ (Graph.Rep.isoAt i y ≪≫ r).hom =
    l.inv ≫ Z.map e ≫ r.hom := by
  have n : Z'.map e ≫ (Graph.Rep.isoAt i y).hom = (Graph.Rep.isoAt i x).hom ≫ Z.map e :=
    i.hom.naturality e
  rw [Iso.trans_inv, Iso.trans_hom, Category.assoc, ← Category.assoc (Z'.map e), n,
    Category.assoc, Iso.inv_hom_id_assoc]

def Account.left {X'} (a : Account B r g X Y) (i : X' ≅ X) :
    Account B r g X' Y where
  iso v := Graph.Rep.isoAt i v ≪≫ a.iso v
  vertical x _ _ e := (shift_conj i _ _ _).trans (a.vertical x e)
  horizontal c d p q := by erw [shift_conj i]; exact a.horizontal c d p q

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
