module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sail
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Visit
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneTender
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Enamel.Polish

/-! # What to prove in a comparison to run the sale system -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT _root_.CategoryTheory DG Roll

-- Keep DG object definitions folded during unification.
set_option backward.isDefEq.lazyProjDelta false

variable {I J : Type} {M : Machine I} {N : Machine J}
    {π : J → I} {H : Hedge M} {K : Hedge N} {B : Bridge M N}
variable {G G' : Graph} {r : Honors π H K} {g : G.Map G'}
    {x y : Sparse H} {f : (sparse H).graph.edge x y}

variable {C T A : Type} [SmallCategory C] [SmallCategory T] [SmallCategory A]
variable {L : Roll ((sparse H).graph.box G) T A} {R : Roll (K.grove.graph.box G') T A}

/-- Rein compares the sale system: each vertical and each good paid horizontal offer
can be used as a bid for a single edge. -/
structure Offers (B : Bridge M N) (r : Honors π H K) (g : G.Map G')
    (w : Rein L R (r.index g)) (Y : (K.grove.graph.box G').Rep C) : Prop where
  vertical (x : Sparse H) {d d'} (e : G.edge d d') :
    Tuned Y (w.cable (.vertical (G := (sparse H).graph) x e))
      (Y.map (.vertical (G := K.grove.graph) (r.vertex x) (g.map e)))
  horizontal {x y : Sparse H} {f : (sparse H).graph.edge x y} (c : Invoice π K f) (d) :
    c.Good B → c.Paid r (Y.row (g.obj d)) →
    ∃ v, Tuned Y (w.cable (.horizontal f d)) v ∧
      (c.trail r).Costs (Y.row (g.obj d)) v

variable {w : Rein L R (r.index g)} {Y : (K.grove.graph.box G').Rep C}

lemma Offers.bid (o : Offers B r g w Y) {s} (h : Shelf.Valid s B r Y) :
    ∃ k : Bid (r.index g) Y, k.Solves w := by
  have t {x y} (e : ((sparse H).graph.box G).edge x y) :
      ∃ v, Tuned Y (w.cable e) v := by
    cases e with
    | vertical x e => exact ⟨_,o.vertical x e⟩
    | horizontal f d =>
      obtain ⟨_,p,_⟩ := o.horizontal (s.sale f) d (h.good f) (h.paid f _)
      exact ⟨_,p⟩
  exact ⟨⟨fun e => (t e).choose⟩, fun e => (t e).choose_spec⟩

namespace Offers

variable {C' : Type} [SmallCategory C']
    {X : ((sparse H).graph.box G).Rep C'} {F : C' ⥤ C} {l : Filter T}

lemma carries_eq (z : w.Route X Y l F) {x y} (e : ((sparse H).graph.box G).edge x y)
    {v} (h : Tuned Y (w.cable e) v) :
    (z.app x).inv ≫ (X.post F).map e ≫ (z.app y).hom = v := by
  have p := z.carries_tuned h
  change (X.post F).map e ≫ _ = _ at p
  rw [p]
  exact (z.app x).inv_hom_id_assoc v

def account (o : Offers B r g w Y) (z : w.Route X Y l F) : Account B r g (X.post F) Y where
  iso := z.app
  vertical x _ _ e := carries_eq z _ (o.vertical x e)
  horizontal {x y f} c d p q := by
    obtain ⟨v,H,C⟩ := o.horizontal c d p q
    exact (carries_eq z _ H) ▸ C

end Offers
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

/-! # EP sale comparison in the room -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications PIT _root_.CategoryTheory DG

-- Avoid unfolding DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable {I J D ι : Type} [AddCommGroup D] {M : Machine I} {N : Machine J}
    {B : Bridge M N} {T : Type} [SmallCategory T]

lemma Bridge.Matched.identity {x : Grain M.N} {y : Grain N.N}
    (h : B.Wrapped x.box y.box) :
    B.Matched (Shoot.id M x).mx (Shoot.id N y).mx := by
  rw [Shoot.mx_id, Shoot.mx_id]
  exact h.mono fun _ => Enamel.Matched.id

/-- Leg data apart from the seed map. -/
structure Way (M : Machine I) (D : Type) [AddCommGroup D]
    (T : Type) [SmallCategory T] where
  count : Abacus M D T
  allow : Allow M D

abbrev Way.run (a : Way M D T) (P : Playbill M D ι) :
    Leg P P.seeds T :=
  ⟨.id _,a.count,a.allow⟩

variable {X : Lobby M D ι} {Y : Lobby N D ι} {π : J → I}
    {r : Honors π X.hedge Y.hedge} {g : X.yaw.Map Y.yaw}
variable {a : Way M D T} {b : Way N D T}

abbrev Way.enter (a : Way M D T) (X : Lobby M D ι) :
    Leg X.full X.short.seeds T :=
  ⟨X.widen,a.count,a.allow⟩

theorem Trip.offers
    (t : Trip B (r.index g) (a.enter X) (b.run Y.full))
    {m} (ready : X.full.Stocked m) {C : Type} [SmallCategory C]
    (R : Y.full.seeds.Rep C) :
    Offers B r g t.rein R where
  vertical x d _ e :=
    t.direct _ _ (.identity (t.seed (x,d)).wrapped)
  horizontal {x y f} c d p q := by
    let x' : X.short.seeds.Obj := (c.x',d)
    let y' : X.short.seeds.Obj := (c.y',d)
    let z : X.short.seeds.Obj := (c.z,d)
    let i : Y.full.seeds.edge (r.index g (x,d)) (r.index g x') := .horizontal c.i _
    let j : Y.full.seeds.edge (r.index g (y,d)) (r.index g y') := .horizontal c.j _
    let A : Y.full.seeds.edge (r.index g z) (r.index g x') := .horizontal c.a _
    let b' : Y.full.seeds.edge (r.index g z) (r.index g y') := .horizontal c.b _
    have : IsIso (R.map A) := q.1
    have : IsIso (R.map j) := q.2
    have refl : X.edict.head.eff (d - d) := by
      rw [sub_self]
      exact ready.basic.heading.zero
    let id : X.short.seeds.edge z z := .vertical _ ⟨refl⟩
    refine ⟨R.map i ≫ inv (R.map A) ≫ R.map b' ≫ inv (R.map j), ?_, q.1,q.2,rfl⟩
    let l := a.enter X
    exact t.zigzag ready (x' := x') (y' := y') (z := z)
      (.horizontal f d) (.horizontal c.f' d) i j A b' id (Shoot.mx_id ..) p.square p.triangle
      (l.coLive p.width_x rfl) (l.coLive p.width_y rfl) (l.coLive p.width_z rfl)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

/-!
# Starting an EP visit by the chamber comparison

The market supplies some good paid sale for every edge.
The route registered here with the visit will also give the peg comparison
(`carries_ratio`).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT Probe _root_.CategoryTheory DG

-- Avoid expanding stage-dependent DG objects.
set_option backward.isDefEq.lazyProjDelta false

variable {I J D ι : Type} [AddCommGroup D] {M : Machine I} {N : Machine J}
    {π : J → I} {L : Lab ι}
    {X : Lobby M D ι} {Y : Lobby N D ι}

namespace Market

variable {σ : Type} [Fintype σ] {d : σ → ℕ} {m : Market π X Y}
    {a : Way M D (Line ℚ d)} {b : Way N D (Line ℚ d)}

lemma start [SailLaw]
    (t : Trip m.bridge (m.honors.index m.map) (a.enter X) (b.run Y.full))
    (h : t.Fair L) (o : m.Open L) (dense : X.SparseDense L) :
    ∃ f, m.Travels L f ∧ Nonempty
      (t.rein.Route ((X.win L).pre X.widen) (Y.win L) (probeHigh d) f.h) := by
  obtain ⟨_,s⟩ := o
  obtain ⟨_,p⟩ := h.1
  have z := t.offers p.toStocked (Y.win L)
  obtain ⟨k,solve⟩ := z.bid s
  obtain ⟨f,q,i⟩ := (SailLaw.sail .direct h).2 dense k solve
  let r := Trip.route h solve f i.some
  exact ⟨f, ⟨q, ⟨z.account r⟩⟩, ⟨r⟩⟩

lemma setup [SailLaw] [SealLaw]
    {t : Trip m.bridge (m.honors.index m.map) (a.enter X) (b.run Y.full)}
    (h : t.Fair L) (o : m.Open L)
    (dense : X.SparseDense L)
    (u : Trim (X.scene L)) (v : Trim (Y.scene L)) {f} (p : m.Travels L f) :
    Nonempty (t.rein.Route ((X.win L).pre X.widen) (Y.win L) (probeHigh d) f.h) := by
  obtain ⟨g,q,k⟩ := start t h o dense
  rw [p.unique q u v dense o]
  exact k

end Market
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
