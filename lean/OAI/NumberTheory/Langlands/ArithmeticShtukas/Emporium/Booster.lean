module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Turns
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Stores
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Visit
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender

/-!
# Pivoting a shelf

Invoice pivots by vacancy yield payments on the EP scene, assuming
production there and the turn guarantee (live isomorphism on reading).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open LatticeModifications PIT Cart DG _root_.CategoryTheory

variable {I J D ι : Type} [AddCommGroup D]
  {M : Machine I} {N : Machine J} {π : J → I}
  {L : Lab ι} {Y : Lobby N D ι}

variable {H : Hedge M} {lamp : Lamps N}

-- Factor out the representation at definitionally equal graph presentations.
private structure Flies {G : Graph} {C : Type} [SmallCategory C]
    (R : G.Rep C) {x y} (e : G.edge x y) : Prop where
  iso : IsIso (R.map e)

private theorem flies [CanvasLaw] [CastLaw] {B : Playbill N D ι}
    {b} (p : B.Production L b) {x y} (e : B.seeds.edge x y)
    (h : ∀ t, B.roll.live x t → B.roll.live y t → IsIso (B.roll.stroke e t)) :
    Flies ((B.scene L).gen .direct) e := by
  exact ⟨p.map_iso .direct e h⟩

private theorem paid_mk {G : Graph} {K : Hedge N}
    {x y} {f : (sparse H).graph.edge x y} {c : Invoice π K f}
    {C : Type} [SmallCategory C] {R : (K.grove.graph.box G).Rep C} {d}
    {r : Honors π H K}
    (a : Flies R (show (K.grove.graph.box G).edge
      (r.vertex c.z,d) (r.vertex c.x',d) from .horizontal c.a d))
    (b : Flies R (show (K.grove.graph.box G).edge
      (r.vertex y,d) (r.vertex c.y',d) from .horizontal c.j d)) :
    c.Paid r (R.row d) :=
  ⟨a.iso,b.iso⟩

theorem Turns.paid [CanvasLaw] [CastLaw] (t : Turns Y.full lamp)
    {b} (prod : Y.full.Production L b)
    {x y} {f : (sparse H).graph.edge x y} {c : Invoice π Y.hedge f}
    (p : c.Pivots lamp) (r : Honors π H Y.hedge) (d) :
    c.Paid r ((Y.win L).row d) := by
  refine paid_mk (R := (Y.full.scene L).gen .direct) ?_ ?_
  · refine flies prod (x := (r.vertex c.z,d)) (y := (r.vertex c.x',d)) (.horizontal c.a d) ?_
    exact (t (r c.z) (r c.x') (f := c.a) p.via d)
  · refine flies prod (x := (r.vertex y,d)) (y := (r.vertex c.y',d)) (.horizontal c.j d) ?_
    exact (t (r y) (r c.y') (f := c.j) p.right d)

/-- Obtain a valid shelf with the extra guarantee of vacancy pivots. -/
theorem Turns.shelf [CanvasLaw] [CastLaw] (t : Turns Y.full lamp)
    {b} (prod : Y.full.Production L b) {B}
    (s : Sells H Y.hedge π B lamp) (h : Supplied H) :
    ∃ r : Shelf π H Y.hedge, r.Valid B s.honors (Y.win L) ∧
      ∀ {x y} (f : (sparse H).graph.edge x y), (r.sale f).Pivots lamp := by
  let r : Shelf π H Y.hedge := ⟨fun f => (s.invoice h f).choose⟩
  refine ⟨r,⟨fun f => (s.invoice h f).choose_spec.1,fun f d => ?_⟩,
    fun f => (s.invoice h f).choose_spec.2⟩
  exact Turns.paid (Y := Y) t prod (s.invoice h f).choose_spec.2 s.honors d

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
