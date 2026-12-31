module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Lading

/-! # Sending invoices after relaxing the source hedge

In wage comparisons, we have to work with movements at a larger guard height,
with more restrictions on the edges. Transport an invoice to the standard
bare guard height.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications PIT DG

variable {I J : Type} {M : Machine I} {N : Machine J}

structure SendsTo (H H' : Hedge M) : Prop where
  grown {a} : H.Grown a → H'.Grown a
  legal {a b} (ha : H.Grown a) (hb : H.Grown b) {f : Shoot M a b} : H.Legal f → H'.Legal f

variable {π : J → I} {H H' : Hedge M} {K : Hedge N} (u : SendsTo H H')

abbrev SendsTo.graph : H.grove.graph.Map H'.grove.graph where
  obj x := ⟨x.val,u.grown x.property⟩
  map {x y} f := ⟨f.shoot,u.legal x.property y.property f.legal⟩

abbrev SendsTo.short : (sparse H).graph.Map (sparse H').graph where
  obj x := ⟨x.val,u.grown x.property⟩
  map f := u.graph.map ((useSparse H).map f)

lemma SendsTo.square (G : Graph) :
    ((useSparse H).box (.id G)).comp (u.graph.box (.id _)) =
      (u.short.box (.id G)).comp ((useSparse H').box (.id _)) :=
  (Graph.Map.box_comp _ _ _ _).trans (Graph.Map.box_comp u.short (.id G) (useSparse _) (.id G)).symm

def Invoice.send {x y : Sparse H} {f : (sparse H).graph.edge x y}
    (c : Invoice π K f) : Invoice π K (u.short.map f) where
  x' := u.short.obj c.x'
  y' := u.short.obj c.y'
  z := u.short.obj c.z
  f' := u.short.map c.f'
  i := c.i
  a := c.a
  b := c.b
  j := c.j

lemma Invoice.Good.send {x y : Sparse H} {f : (sparse H).graph.edge x y}
    {c : Invoice π K f} {B} (h : c.Good B) : (c.send u).Good B where
  width_x := h.width_x
  width_z := h.width_z
  width_y := h.width_y
  square := h.square
  triangle := h.triangle

abbrev Shelf.send (s : Shelf π H K) : Lading π K u.short where
  sale f := (s.sale f).send u

open _root_.CategoryTheory

variable {D ι : Type} [AddCommGroup D] {L : Lab ι}
  {X : Lobby M D ι} {Y : Lobby N D ι} {m : Market π X Y}

-- Avoid expanding DG objects on market centers.
set_option backward.isDefEq.lazyProjDelta false

lemma push_sent {s : Shelf π H Y.hedge} {r}
    (h : s.Valid m.bridge r (Y.win L)) {f} (v : m.Travels L f)
    (A : Scene L) {u g} (l : Direct A (X.scene L) u g)
    {e : ((sparse H).graph.box X.yaw).Map A.seed}
    (d : SendsTo H X.hedge) (sq : e.comp u = (d.short.box (.id _)).comp X.widen) :
    Push A (Y.scene L) e ((s.walk r).box m.map) (g ≫ f) :=
  Lading.push (c := s.send d) (fun f => (h.good f).send d) (fun f _ => h.paid f _) v l sq

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
