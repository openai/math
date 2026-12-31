module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Visit

/-!
# Reusing invoices

Given a graph to the sparse vertices of a market, annotate the edges
with invoices. This is used when relabelling vertices (e.g. moving to a
larger asset deck): invoices can serve again for the relabelled vertices.

In particular we give a commuting square criterion (`Lading.square`) for
motions on the two sides. No need to check pivots of the new invoices
in this criterion: the pivots are already paid as the right side has
followed the original walk.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT DG

variable {I J : Type} {M : Machine I} {N : Machine J} {π : J → I}
  {H : Hedge M} {K : Hedge N} {G : Graph}

structure Lading (π : J → I) (K : Hedge N) (p : G.Map (sparse H).graph) where
  sale {x y} (f : G.edge x y) : Invoice π K (p.map f)

namespace Lading

variable {p : G.Map (sparse H).graph} (c : Lading π K p)

def Good (B : Bridge M N) : Prop :=
  ∀ {x y} (f : G.edge x y), (c.sale f).Good B

abbrev walk (r : Honors π H K) : Walk G K.grove.graph :=
  ⟨r.vertex ∘ p.obj, fun f => (c.sale f).trail r⟩

open _root_.CategoryTheory

variable {F F' : Graph} {C : Type} [SmallCategory C]

def Paid (r : Honors π H K) (v : F.Map F') (Y : (K.grove.graph.box F').Rep C) : Prop :=
  ∀ {x y} (f : G.edge x y) d, (c.sale f).Paid r (Y.row (v.obj d))

variable {c} {Y : (K.grove.graph.box F').Rep C} {r : Honors π H K} {v : F.Map F'}

lemma paid {Z : (G.box F).Rep C} (h : ((c.walk r).box v).Follows Z Y) :
    c.Paid r v Y := by
  intro x y f d
  obtain ⟨a,j,_⟩ := h.some.costs (.horizontal f d)
  exact ⟨a,j⟩

lemma follows {B} (d : c.Good B) (q : c.Paid r v Y)
    {X} (a : Account B r v X Y) :
    ((c.walk r).box v).Follows (X.pre (p.box (.id _))) Y := by
  refine ⟨⟨fun (x,t) => a.iso (p.obj x,t),?_⟩⟩
  intro x y e
  cases e with
  | vertical x f => exact a.vertical (p.obj x) f
  | horizontal f t =>
    exact Trail.costs_map.mpr (a.horizontal (c.sale f) t (d f) (q f t))

end Lading

namespace Lading

open _root_.CategoryTheory

variable {D ι : Type} [AddCommGroup D] {L : Lab ι}
  {X : Lobby M D ι} {Y : Lobby N D ι}
  {m : Market π X Y} {p : G.Map (sparse X.hedge).graph} {c : Lading π Y.hedge p}

abbrev path (c : Lading π Y.hedge p) (m : Market π X Y) :=
  (c.walk m.honors).box m.map

variable {A : Scene L} {f : Away (X.scene L) (Y.scene L)}

-- Avoid expanding DG objects on market centers.
set_option backward.isDefEq.lazyProjDelta false

lemma push (d : c.Good m.bridge) (q : c.Paid m.honors m.map (Y.win L)) (v : m.Travels L f)
    {u g} (l : Direct A (X.scene L) u g) {e : (G.box X.yaw).Map A.seed}
    (h : e.comp u = (p.box (.id _)).comp X.widen) :
    Push A (Y.scene L) e (c.path m) (g ≫ f) :=
  Push.pre ⟨v.fare, follows d q v.has.some⟩ l h

theorem square [SealLaw] (d : c.Good m.bridge) (v : m.Travels L f)
    {u g} (l : Direct A (X.scene L) u g) {e : (G.box X.yaw).Map A.seed}
    (h : e.comp u = (p.box (.id _)).comp X.widen)
    {B : Scene L} {w k} (b : Push A B e w k) {z t} (r : Direct B (Y.scene L) z t)
    (walk : w.post z = c.path m)
    (a : Trim A) (y : Trim (Y.scene L)) (dense : A.Dense .direct e) :
    g ≫ f = k ≫ t := by
  have q := b.post r
  rw [walk] at q
  exact (push d (paid q.follows) v l h).unique q a y dense

end Lading
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
