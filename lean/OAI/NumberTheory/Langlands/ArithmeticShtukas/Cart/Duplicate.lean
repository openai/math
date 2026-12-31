module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Lading
public import OAI.NumberTheory.Langlands.LatticeModifications.Clone

/-! # Duplicating EP invoices under inclusion -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications PIT DG

variable {I J : Type} {π : J → I} {M : Machine I} {N : Machine J}
    {R : M.Revision} {S : N.Revision} {H : Hedge M} {K : Hedge N}
    {H' : Hedge (M.revise R)} {K' : Hedge (N.revise S)}
    (u : H.Includes H') (v : K.Includes K') (r : Honors π H K)

abbrev dupSparse : (sparse H).graph.Map (sparse H').graph where
  obj x := ⟨x.val, u.grown x.property⟩
  map e := u.graph.map ((useSparse H).map e)

lemma dupSparse_square (G : Graph) :
    ((useSparse H).box (.id G)).comp (u.graph.box (.id G)) =
    ((dupSparse u).box (.id G)).comp ((useSparse H').box (.id G)) :=
  (Graph.Map.box_comp _ _ _ _).trans
    (Graph.Map.box_comp (dupSparse u) (.id G) (useSparse _) (.id G)).symm

abbrev dupEdge (x y : Sparse H) :
    Edge K (x.val.reweave π) (y.val.reweave π) →
    Edge K' (x.val.reweave π) (y.val.reweave π) :=
  v.graph.map (i := r.vertex x) (j := r.vertex y)

def Invoice.duplicate {x y : Sparse H} {f : (sparse H).graph.edge x y}
    (c : Invoice π K f) : Invoice π K' ((dupSparse u).map f) where
  x' := (dupSparse u).obj c.x'
  z := (dupSparse u).obj c.z
  y' := (dupSparse u).obj c.y'
  f' := (dupSparse u).map c.f'
  i := dupEdge v r x c.x' c.i
  a := dupEdge v r c.z c.x' c.a
  b := dupEdge v r c.z c.y' c.b
  j := dupEdge v r y c.y' c.j

/-- The EP clearance obligation on a pair of inclusions. -/
def Duplicates (B : Bridge M N) (B' : Bridge (M.revise R) (N.revise S)) :=
  ∀ {x y : Sparse H} {f : (sparse H).graph.edge x y}
    (c : Invoice π K f), c.Good B → (c.duplicate u v r).Good B'

def Shelf.duplicate (s : Shelf π H K) : Lading π K' (dupSparse u) where
  sale f := (s.sale f).duplicate u v r

lemma Shelf.walk_duplicate (s : Shelf π H K) (r' : Honors π H' K') (G : Graph) :
    ((s.walk r).box (.id G)).post (v.graph.box (.id _)) =
      ((s.duplicate u v r).walk r').box (.id G) := Walk.box_post ..

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
