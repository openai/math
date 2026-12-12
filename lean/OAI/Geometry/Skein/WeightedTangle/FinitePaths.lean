import OAI.Geometry.Skein.WeightedTangle.SimultaneousAction

/-!
Transport along paths with finite weight fibers preserves composition and parallelism of arrows in a
commuting square.
-/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Function
open FramedFamily PhasedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}
  {X Y Z : Labels} {d e : Prop} {s : Site M}
  {t : ∀ i, Site (L i)} {a : Site N} {C : Interpretation X} {E : Interpretation Y}
  {F : TermMap X Y True}

open _root_.CategoryTheory

section Families
variable {s : P → Site M} {a : P → Site N} {t : P → ∀ i, Site (L i)}

structure FinitePlot (d : Prop) (x : ∀ i, Term X True (t i) (s i)) : Prop where
  plot : TermPlot x
  hasFiniteFibers (i) : (x i).HasFiniteFibers d

lemma TermPath.HasFiniteFibers.finitePlot {p q} {x : TermPath X True t s p q}
    (h : x.HasFiniteFibers d) :
    FinitePlot d x.atP := ⟨x.plot, h⟩

lemma TermPlot.finitePlot {x : ∀ i, Term X True (t i) (s i)} (h : TermPlot x) :
    FinitePlot False x := ⟨h, fun i => (x i).hasFiniteFibers_false⟩

namespace FinitePlot
variable {x : ∀ i, Term X True (t i) (s i)}

lemma const {s : Site M} {t : ∀ i, Site (L i)} {x : Term X True t s} (h : x.HasFiniteFibers d) :
    FinitePlot d (fun _ : P => x) := ⟨.const x, fun _ => h⟩

lemma reindex (h : FinitePlot d x) (f : Q ⟶ P) :
    FinitePlot d (fun q => x (f q)) :=
  ⟨h.plot.reindex f, fun q => h.hasFiniteFibers (f q)⟩

lemma plug (h : FinitePlot d x) {y : ∀ p i, ClosedTerm X True (t p i)}
    (k : ∀ i, FinitePlot d (fun p => y p i)) :
    FinitePlot d (fun p => (x p).plug (y p)) :=
  ⟨h.plot.plug (fun i => (k i).plot), fun p => (h.hasFiniteFibers p).plug
      fun i => (k i).hasFiniteFibers p⟩

lemma partialSubstitution (h : FinitePlot d x) {y : ∀ p i, ClosedTerm X True (t p i)}
    (k : ∀ i, FinitePlot d (fun p => y p i)) (i : I) :
    FinitePlot d (fun p => (x p).partialSubstitution (y p) i) :=
  ⟨h.plot.partialSubstitution (fun j => (k j).plot) i,
   fun p => (h.hasFiniteFibers p).partialSubstitution (fun j => (k j).hasFiniteFibers p) i⟩

lemma fill {m : ∀ p, Context X True (a p) (s p)} (h : FinitePlot d m)
    {y : ∀ p, ClosedTerm X True (a p)} (k : FinitePlot d y) :
    FinitePlot d (fun p => (m p).fill (y p)) :=
  h.plug fun _ => k

def termPath (h : FinitePlot d x) (p q : P) : TermPath X True t s p q :=
  ⟨x, h.plot, (x p).disjointWeights, (x q).disjointWeights⟩

lemma hasFiniteFibers_termPath (h : FinitePlot d x) (p q : P) :
    (h.termPath p q).HasFiniteFibers d :=
  h.hasFiniteFibers

end FinitePlot

lemma PreservesRestrictedTransport.finitePlot {R : RestrictedHomMap C E F d}
    {D : RestrictedTransport C d} {V : RestrictedTransport E e}
    (ink : PreservesRestrictedTransport R D V)
    {x : ∀ p, ClosedTerm X True (s p)} (h : FinitePlot d x) :
    FinitePlot e (fun p => F.mapRegular (x p)) :=
  ⟨F.plot h.plot, fun p => ink.preservesFiniteness (h.hasFiniteFibers p)⟩

namespace RestrictedTransport

section Trail
variable {p q : P}

def Relates (D : RestrictedTransport C d) (x y : ClosedPath X True s p q)
    (u : Arrow C (s p)) (v : Arrow C (s q)) :=
  ∃ f : C.homology x.lo y.lo, u = C.arrow x.lo y.lo f ∧
    v = C.arrow x.hi y.hi (D.move x y f)

lemma relates (D : RestrictedTransport C d) (x y : ClosedPath X True s p q)
    (f : C.homology x.lo y.lo) :
    D.Relates x y (C.arrow x.lo y.lo f) (C.arrow x.hi y.hi (D.move x y f)) :=
  ⟨_, rfl, rfl⟩

namespace Relates
variable {D : RestrictedTransport C d} {x y z : ClosedPath X True s p q}
  {u : Arrow C (s p)} {v : Arrow C (s q)}

lemma start (h : D.Relates x y u v) : u.Route x.lo y.lo := by
  obtain ⟨_, rfl, _⟩ := h; exact C.route_arrow ..

lemma finish (h : D.Relates x y u v) : v.Route x.hi y.hi := by
  obtain ⟨_, _, rfl⟩ := h; exact C.route_arrow ..

lemma unique (h : D.Relates x y u v) {w} (k : D.Relates x y u w) : v = w := by
  obtain ⟨_, rfl, rfl⟩ := h; obtain ⟨_, e, rfl⟩ := k
  rw [C.arrow_injective _ _ e]

lemma refl (D : RestrictedTransport C d) (x y : ClosedPath X True s p p)
    (hx : x.HasFiniteFibers d) (hy : y.HasFiniteFibers d)
    (h : u.Route x.lo y.lo) : D.Relates x y u u := by
  obtain ⟨f, rfl⟩ := h.write
  have := D.relates x y f
  rw [D.move_self x y f hx hy] at this
  exact this

lemma trans (D : RestrictedTransport C d) (x y : ClosedPath X True s p q) (hx : x.HasFiniteFibers d)
    (hy : y.HasFiniteFibers d)
    (r : P) {w} {a b}
    (h : D.Relates (x.front r a) (y.front r b) u w)
    (k : D.Relates (x.back r a) (y.back r b) w v) :
    D.Relates x y u v := by
  obtain ⟨f, rfl, rfl⟩ := h
  rw [k.unique (D.relates (x.back r a) (y.back r b)
    (D.move (x.front r a) (y.front r b) f)),
    D.move_split x y r a b f hx hy]
  exact D.relates x y f

lemma idArrow (D : RestrictedTransport C d) (x : ClosedPath X True s p q)
    (hx : x.HasFiniteFibers d) :
    D.Relates x x (C.idArrow x.lo) (C.idArrow x.hi) := by
  have := D.relates x x (C.one _)
  rw [D.move_one x hx] at this
  exact this

lemma grade (h : D.Relates x y u v) {g} (k : u.grade g) : v.grade g := by
  obtain ⟨_, rfl, rfl⟩ := h
  exact (D.move x y).map_degree k

lemma mul (h : D.Relates y z u v) {a b} (k : D.Relates x y a b)
    (hx : x.HasFiniteFibers d) (hy : y.HasFiniteFibers d) (hz : z.HasFiniteFibers d) :
    D.Relates x z (u * a) (v * b) := by
  obtain ⟨f, rfl, rfl⟩ := h
  obtain ⟨g, rfl, rfl⟩ := k
  have := D.relates x z (f ⋄ g)
  rwa [D.move_mul x y z f g hx hy hz, Interpretation.arrow_mul, Interpretation.arrow_mul] at this

lemma applyContext (h : D.Relates x y u v) (m : MovingContext X True s a p q)
    (hm : m.HasFiniteFibers d) (hx : x.HasFiniteFibers d) (hy : y.HasFiniteFibers d) :
    D.Relates (m.fill x) (m.fill y) (D.applyContext m.lo u) (D.applyContext m.hi v) := by
  obtain ⟨f, rfl, rfl⟩ := h
  have := D.relates (m.fill x) (m.fill y) (D.act (x := x.lo) (y := y.lo) m.lo f)
  rw [D.move_act m x y f hm hx hy] at this
  exact this

lemma roll (h : D.Relates x y u v)
    {R : RestrictedHomMap C E F d} {V : RestrictedTransport E e}
    (ink : PreservesRestrictedTransport R D V) (hx : x.HasFiniteFibers d)
      (hy : y.HasFiniteFibers d) :
    V.Relates (F.closedPath x) (F.closedPath y) (R.mapArrow u) (R.mapArrow v) := by
  obtain ⟨f, rfl, rfl⟩ := h
  have := V.relates (F.closedPath x) (F.closedPath y) (R.map (x := x.lo) (y := y.lo) f)
  rw [← ink.closedPath x y f hx hy] at this
  exact this

lemma pull (D : RestrictedTransport C d) (j : Q ⟶ P) {l r : Q}
    (x y : ClosedPath X True s (j l) (j r))
    {u v} (h : D.Relates x y u v) (hx : x.HasFiniteFibers d) (hy : y.HasFiniteFibers d) :
    D.Relates (x.pull j) (y.pull j) u v := by
  obtain ⟨f, rfl, rfl⟩ := h
  have := D.relates (x.pull j) (y.pull j) f
  rw [D.move_pull j x y f hx hy] at this
  exact this

end Relates
end Trail

structure Parallel (D : RestrictedTransport C d)
    (x y : ∀ p, ClosedTerm X True (s p)) (p q : P)
    (u : Arrow C (s p)) (v : Arrow C (s q)) : Prop where
  src : FinitePlot d x
  tgt : FinitePlot d y
  rel : D.Relates (src.termPath p q) (tgt.termPath p q) u v

variable {D : RestrictedTransport C d} {x y z : ∀ p, ClosedTerm X True (s p)} {p q r : P}
  {u : Arrow C (s p)} {v : Arrow C (s q)}

lemma parallel_move (D : RestrictedTransport C d)
    (x y : ClosedPath X True s p q) (f : C.homology x.lo y.lo) (hx : x.HasFiniteFibers d)
      (hy : y.HasFiniteFibers d) :
    D.Parallel x.atP y.atP p q (C.arrow x.lo y.lo f)
      (C.arrow x.hi y.hi (D.move x y f)) :=
  ⟨hx.finitePlot, hy.finitePlot, D.relates x y f⟩

private lemma spans_closedPath (D : RestrictedTransport C d)
    (x y : ClosedPath X True s p q) (hx : x.HasFiniteFibers d) (hy : y.HasFiniteFibers d) :
    Arrow.InducedByHomMap x.lo y.lo x.hi y.hi (D.Parallel x.atP y.atP p q) :=
  ⟨D.move x y, fun f => D.parallel_move x y f hx hy⟩

lemma spans_parallel (D : RestrictedTransport C d)
    (hx : FinitePlot d x) (hy : FinitePlot d y) (p q : P) :
    Arrow.InducedByHomMap (x p) (y p) (x q) (y q) (D.Parallel x y p q) :=
  D.spans_closedPath (hx.termPath p q) (hy.termPath p q)
    (hx.hasFiniteFibers_termPath _ _) (hy.hasFiniteFibers_termPath _ _)

namespace Parallel

lemma start (h : D.Parallel x y p q u v) : u.Route (x p) (y p) := by
  exact h.rel.start

lemma finish (h : D.Parallel x y p q u v) : v.Route (x q) (y q) := by
  exact h.rel.finish

lemma unique (h : D.Parallel x y p q u v) {w} (k : D.Parallel x y p q u w) : v = w := by
  exact h.rel.unique k.rel

lemma exists_next (D : RestrictedTransport C d) (hx : FinitePlot d x) (hy : FinitePlot d y) (q : P)
    (h : u.Route (x p) (y p)) : ∃ v, D.Parallel x y p q u v := by
  obtain ⟨_, rfl⟩ := h.write
  exact ⟨_, (D.spans_parallel hx hy p q).lift_rel _⟩

lemma refl (D : RestrictedTransport C d) (hx : FinitePlot d x) (hy : FinitePlot d y)
    (h : u.Route (x p) (y p)) : D.Parallel x y p p u u := by
  exact ⟨hx, hy, Relates.refl D _ _ (hx.hasFiniteFibers_termPath p p)
      (hy.hasFiniteFibers_termPath p p) h⟩

lemma id {v'} (h : D.Parallel x y p p u v') : v' = u :=
  h.unique (refl D h.src h.tgt h.start)

lemma trans (h : D.Parallel x y p q u v) {w} (k : D.Parallel x y q r v w) :
    D.Parallel x y p r u w := by
  exact ⟨h.src, h.tgt, Relates.trans D (h.src.termPath p r) (h.tgt.termPath p r)
    (h.src.hasFiniteFibers_termPath _ _) (h.tgt.hasFiniteFibers_termPath _ _) q
    (a := (x q).disjointWeights) (b := (y q).disjointWeights) h.rel k.rel⟩

lemma symm (h : D.Parallel x y p q u v) : D.Parallel x y q p v u := by
  obtain ⟨w, k⟩ := exists_next D h.src h.tgt p h.finish
  rwa [(h.trans k).id] at k

lemma idArrow (D : RestrictedTransport C d) (hx : FinitePlot d x) (p q : P) :
    D.Parallel x x p q (C.idArrow (x p)) (C.idArrow (x q)) := by
  exact ⟨hx, hx, Relates.idArrow D _ (hx.hasFiniteFibers_termPath p q)⟩

lemma grade (h : D.Parallel x y p q u v) {g} (k : u.grade g) : v.grade g := by
  exact h.rel.grade k

lemma mul (h : D.Parallel y z p q u v) {a b} (k : D.Parallel x y p q a b) :
    D.Parallel x z p q (u * a) (v * b) := by
  exact ⟨k.src, h.tgt, h.rel.mul k.rel (k.src.hasFiniteFibers_termPath p q)
    (h.src.hasFiniteFibers_termPath p q) (h.tgt.hasFiniteFibers_termPath p q)⟩

lemma pairing (h : D.Parallel x y p q u v) {a b} (k : D.Parallel y x p q a b)
    (hp : u.InversePair a) :
    v.InversePair b := by
  refine ⟨h.grade hp.grade, k.grade hp.grade', ?_, ?_, ?_⟩
  · rw [h.finish.1, h.finish.2]; exact k.finish
  · have := h.mul k
    rw [hp.cancel, h.start.2] at this
    rw [h.finish.2]
    exact this.unique (idArrow D h.tgt p q)
  · have := k.mul h
    rw [hp.cancel', h.start.1] at this
    rw [h.finish.1]
    exact this.unique (idArrow D h.src p q)

lemma rev (h : D.Parallel x y p q u v) (hu : u.IsIso) :
    D.Parallel y x p q u.reverseOrZero v.reverseOrZero := by
  obtain ⟨b, k⟩ := exists_next D h.tgt h.src q h.start.reverseOrZero
  exact (h.pairing k hu.pair).reverseOrZero_eq.symm ▸ k

lemma iso (h : D.Parallel x y p q u v) (hu : u.IsIso) : v.IsIso :=
  ⟨_, h.pairing (h.rev hu) hu.pair⟩

lemma applyContext (h : D.Parallel x y p q u v)
    {m : ∀ p, Context X True (s p) (a p)} (hm : FinitePlot d m) :
    D.Parallel (fun p => (m p).fill (x p)) (fun p => (m p).fill (y p)) p q
      (D.applyContext (m p) u) (D.applyContext (m q) v) := by
  exact ⟨hm.fill h.src, hm.fill h.tgt,
    h.rel.applyContext (hm.termPath p q) (hm.hasFiniteFibers_termPath p q)
      (h.src.hasFiniteFibers_termPath p q) (h.tgt.hasFiniteFibers_termPath p q)⟩

lemma roll (h : D.Parallel x y p q u v) {R : RestrictedHomMap C E F d} {V : RestrictedTransport E e}
    (ink : PreservesRestrictedTransport R D V) :
    V.Parallel (fun p => F.mapRegular (x p)) (fun p => F.mapRegular (y p)) p q
      (R.mapArrow u) (R.mapArrow v) :=
  ⟨ink.finitePlot h.src, ink.finitePlot h.tgt,
   h.rel.roll ink (h.src.hasFiniteFibers_termPath p q) (h.tgt.hasFiniteFibers_termPath p q)⟩

lemma pull (j : Q ⟶ P) {l r : Q} {u v}
    (h : D.Parallel x y (j l) (j r) u v) :
    D.Parallel (fun p => x (j p)) (fun p => y (j p)) l r u v :=
  ⟨h.src.reindex j, h.tgt.reindex j,
   Relates.pull D j (l := l) (r := r)
      (h.src.termPath (j l) (j r)) (h.tgt.termPath (j l) (j r)) h.rel (h.src.hasFiniteFibers_termPath _ _) (h.tgt.hasFiniteFibers_termPath _ _)⟩

lemma of_pull (j : Q ⟶ P) {l r : Q} {u v}
    (hx : FinitePlot d x) (hy : FinitePlot d y)
    (h : D.Parallel (fun p => x (j p)) (fun p => y (j p)) l r u v) :
    D.Parallel x y (j l) (j r) u v := by
  obtain ⟨w, k⟩ := exists_next D hx hy (p := j l) (j r) h.start
  exact ((k.pull j).unique h) ▸ k

lemma const (D : RestrictedTransport C d)
    {s : Site M} {u : Arrow C s} {x y : ClosedTerm X True s} (p q : P)
    (ru : u.Route x y) (hx : x.HasFiniteFibers d) (hy : y.HasFiniteFibers d) :
    D.Parallel (fun _ => x) (fun _ => y) p q u u :=
  (refl D (p := p) (.const hx) (.const hy) ru).pull (Topology.Prism.const P p) (l := p) (r := q)

lemma square {w : ∀ p, ClosedTerm X True (s p)} {a b c a' b' c'}
    (hu : D.Parallel x y p q u v)
    (ha : D.Parallel x z p q a a')
    (hb : D.Parallel y w p q b b')
    (hc : D.Parallel z w p q c c')
    (sq : Arrow.Square a b u c) :
    Arrow.Square a' b' v c' := by
  constructor
  · rw [ha.finish.1, hb.finish.1]; exact hu.finish
  · rw [ha.finish.2, hb.finish.2]; exact hc.finish
  have := hb.mul hu
  rw [sq.comm] at this
  exact this.unique (hc.mul ha)

end Parallel
end RestrictedTransport
end Families

namespace RestrictedTransport
variable {x y : P → ClosedTerm X True s}

open scoped Classical in
def transportId (D : RestrictedTransport C d) (x : P → ClosedTerm X True s) (p q : P) :
    Arrow C s :=
  C.arrow (x p) (x q)
    (if h : FinitePlot d x then
      (D.spans_parallel (.const (h.hasFiniteFibers p)) h p q).lift (C.one _)
    else 0)

lemma transportId_parallel (D : RestrictedTransport C d) (hx : FinitePlot d x) (p q : P) :
    D.Parallel (fun _ => x p) x p q (C.idArrow (x p)) (D.transportId x p q) := by
  rw [transportId, dite_eq_left hx]
  exact (D.spans_parallel (.const (hx.hasFiniteFibers p)) hx p q).lift_rel _

lemma transportId_iso (D : RestrictedTransport C d) (hx : FinitePlot d x) (p q : P) :
    (D.transportId x p q).IsIso :=
  (D.transportId_parallel hx p q).iso (.point ..)

lemma transportId_const (D : RestrictedTransport C d) (x : ClosedTerm X True s)
    (hx : x.HasFiniteFibers d)
    (p q : P) :
    D.transportId (fun _ => x) p q = C.idArrow x :=
  (D.transportId_parallel (.const hx) p q).unique (Parallel.idArrow D (.const hx) p q)

lemma transportId_follow (D : RestrictedTransport C d) (hx : FinitePlot d x) (p q : P)
    {a : ClosedTerm X True s} (ha : a.HasFiniteFibers d) {u : Arrow C s}
    (r : u.Route a (x p)) :
    D.Parallel (fun _ => a) x p q u (D.transportId x p q * u) := by
  have := (D.transportId_parallel hx p q).mul (Parallel.const D p q r ha (hx.hasFiniteFibers p))
  rwa [r.after] at this

lemma transportId_trans (D : RestrictedTransport C d) (hx : FinitePlot d x) (p q r : P) :
    D.transportId x q r * D.transportId x p q = D.transportId x p r :=
  ((D.transportId_parallel hx p q).trans (D.transportId_follow hx q r (hx.hasFiniteFibers p)
        (D.transportId x p q).route)).unique
    (D.transportId_parallel hx p r)

lemma transportId_pull (D : RestrictedTransport C d) (hx : FinitePlot d x) (j : Q ⟶ P) (p q : Q) :
    D.transportId (fun w => x (j w)) p q = D.transportId x (j p) (j q) :=
  (D.transportId_parallel (hx.reindex j) p q).unique ((D.transportId_parallel hx _ _).pull j)

lemma Parallel.balance {D : RestrictedTransport C d} {u v : Arrow C s} {p q}
    (h : D.Parallel x y p q u v) :
    Arrow.Square (D.transportId x p q) (D.transportId y p q) u v := by
  refine ⟨h.start, h.finish, ?_⟩
  have := h.mul (D.transportId_parallel h.src p q)
  rw [h.start.before] at this
  exact (D.transportId_follow h.tgt p q (h.src.hasFiniteFibers p) h.start).unique this

lemma Parallel.of_balance {D : RestrictedTransport C d} {u v : Arrow C s} {p q}
    (hx : FinitePlot d x) (hy : FinitePlot d y)
    (h : Arrow.Square (D.transportId x p q) (D.transportId y p q) u v) :
    D.Parallel x y p q u v := by
  obtain ⟨w, k⟩ := Parallel.exists_next D hx hy (p := p) q h.top
  exact k.balance.bot_unique h (D.transportId_iso hx p q) ▸ k

lemma transportId_roll {D : RestrictedTransport C d} {R : RestrictedHomMap C E F d}
    {V : RestrictedTransport E e}
    (ink : PreservesRestrictedTransport R D V)
    (hx : FinitePlot d x) (p q : P) :
    R.mapArrow (D.transportId x p q) = V.transportId (fun p => F.mapRegular (x p)) p q := by
  have := (D.transportId_parallel hx p q).roll ink
  rw [R.mapArrow_idArrow _ (hx.hasFiniteFibers p)] at this
  exact this.unique (V.transportId_parallel (ink.finitePlot hx) p q)

lemma parallel_transportId_square (D : RestrictedTransport C d)
    {s : P → Site M}
    {x : ∀ z : P.prod Q, ClosedTerm X True (s (Topology.Prism.left z))}
    (h : FinitePlot d x) (a b : P) (l r : Q) :
    D.Parallel (fun p => x (Topology.Prism.pair p l)) (fun p => x (Topology.Prism.pair p r)) a b
      (D.transportId (fun q => x (Topology.Prism.pair a q)) l r)
      (D.transportId (fun q => x (Topology.Prism.pair b q)) l r) := by
  let y (z : P.prod Q) := x (Topology.Prism.pair (Topology.Prism.left z) l)
  have k := h.reindex (Topology.Prism.onLeft P l)
  have hy : FinitePlot d y := k.reindex (Topology.Prism.fst P Q)
  have along (p : P) :
      D.Parallel y x (Topology.Prism.pair p l) (Topology.Prism.pair p r)
        (C.idArrow (x (Topology.Prism.pair p l)))
        (D.transportId (fun q => x (Topology.Prism.pair p q)) l r) :=
    Parallel.of_pull (Topology.Prism.onRight p Q) (l := l) (r := r) hy h
      (D.transportId_parallel (s := s p) (x := fun q => x (Topology.Prism.pair p q)) (h.reindex (Topology.Prism.onRight p Q)) l r)
  have bottom : D.Parallel y x (Topology.Prism.pair a l) (Topology.Prism.pair b l)
      (C.idArrow (x (Topology.Prism.pair a l))) (C.idArrow (x (Topology.Prism.pair b l))) :=
    Parallel.of_pull (Topology.Prism.onLeft P l) (l := a) (r := b) hy h (Parallel.idArrow D k a b)
  exact ((along a).symm.trans (bottom.trans (along b))).pull
    (Topology.Prism.onLeft P r) (l := a) (r := b)

lemma parallel_multiAction (D : RestrictedTransport C d)
    {s : P → Site M} {t : P → ∀ i, Site (L i)}
    {A : ∀ p, Term X True (t p) (s p)}
    (h : FinitePlot d A)
    (x y : ∀ p i, ClosedTerm X True (t p i))
    (p q : P)
    (u : ∀ i, Arrow C (t p i)) (v : ∀ i, Arrow C (t q i))
    (k : ∀ i, D.Parallel (fun w => x w i) (fun w => y w i) p q (u i) (v i)) :
    D.Parallel (fun w => (A w).plug (x w)) (fun w => (A w).plug (y w)) p q
      (D.multiAction (A p) u) (D.multiAction (A q) v) := by
  classical
  let c (l : List I) (w : P) (i) := if i ∈ l then y w i else x w i
  have g (l : List I) (i) : FinitePlot d (fun w => c l w i) := by
    by_cases e : i ∈ l
    · simp only [c, ite_eq_left e]
      exact (k i).tgt
    · simp only [c, ite_eq_right e]
      exact (k i).src

  have gen (l : List I) (n : l.Nodup) :
      D.Parallel (fun w => (A w).plug (x w)) (fun w => (A w).plug (c l w)) p q
        (D.partialAction (A p) u l) (D.partialAction (A q) v l) := by
    induction l with
    | nil =>
        rw [partialAction,partialAction, show c [] = x by funext w i; simp [c],
            funext fun i => (k i).start.1,
            funext fun i => (k i).finish.1]
        exact Parallel.idArrow D (h.plug fun i => (k i).src) p q
    | cons i l ih =>
        obtain ⟨out, n'⟩ := List.nodup_cons.mp n
        have ep : intermediate u l = c l p := by
          funext j
          by_cases e : j ∈ l
          · exact (intermediate_in u e).trans ((k j).start.2.trans (ite_eq_left e).symm)
          · exact (intermediate_out u e).trans ((k j).start.1.trans (ite_eq_right e).symm)
        have eq : intermediate v l = c l q := by
          funext j
          by_cases e : j ∈ l
          · exact (intermediate_in v e).trans ((k j).finish.2.trans (ite_eq_left e).symm)
          · exact (intermediate_out v e).trans ((k j).finish.1.trans (ite_eq_right e).symm)
        rw [partialAction, partialAction, ep, eq]
        have before (w) : ((A w).partialSubstitution (c l w) i).fill (x w i) =
            (A w).plug (c l w) := by
          rw [← show c l w i = x w i from ite_eq_right out, Term.fill_partialSubstitution]

        have after (w) : ((A w).partialSubstitution (c l w) i).fill (y w i) =
            (A w).plug (c (i :: l) w) := by
          rw [← show c (i :: l) w i = y w i from ite_eq_left List.mem_cons_self]
          apply (A w).fill_partialSubstitution_at _ i (c (i :: l) w)
          intro j ne
          by_cases m : j ∈ l
          · simp [c, m]
          · simp [c, ne, m]
        have play := (k i).applyContext (h.partialSubstitution (g l) i)
        rw [funext before, funext after] at play
        exact play.mul (ih n')
  have := gen (indices I (A p).finite) (indices_nodup _)
  rw [show c (indices I (A p).finite) = y by
    funext w i; exact ite_eq_left (indices_mem _ i)] at this
  exact this

end RestrictedTransport

open RestrictedTransport in
lemma PreservesRestrictedTransport.multiAction
    {R : RestrictedHomMap C E F d} {D : RestrictedTransport C d} {V : RestrictedTransport E e}
    (ink : PreservesRestrictedTransport R D V) (p : PlacementMap F)
    (A : Term X True t s) (u : ∀ i, Arrow C (t i))
    (h : A.HasFiniteFibers d) (hu : ∀ i, (u i).HasFiniteFibers d) :
    R.mapArrow (D.multiAction A u) =
      V.multiAction (p.term A) (fun i => R.mapArrow (u i)) := by
  have gen (l : List I) (n : l.Nodup) :
      R.mapArrow (D.partialAction A u l) =
        V.partialAction (p.term A) (fun i => R.mapArrow (u i)) l := by
    induction l with
    | nil =>
        rw [partialAction, partialAction, R.mapArrow_idArrow _ (h.plug fun i => (hu i).1), p.plug]
        rfl
    | cons i l ih =>
        obtain ⟨out, n'⟩ := List.nodup_cons.mp n
        have join := (D.intermediate_route A u out).join (D.partialAction_route A u n')
        have hf := h.partialSubstitution (intermediate_hasFiniteFibers u hu l) i
        have aligned :
            intermediate (fun i => R.mapArrow (u i)) l = fun i => F.mapRegular
              (intermediate u l i) := by
          funext j
          by_cases hj : j ∈ l
          · rw [intermediate_in _ hj, intermediate_in _ hj]; exact R.tgt_mapArrow _
          · rw [intermediate_out _ hj, intermediate_out _ hj]; exact R.src_mapArrow _
        rw [partialAction, partialAction, R.mapArrow_mul _ _ join
            ((hu i).applyContext hf D.toContextAction)
            (D.partialAction_hasFiniteFibers A u h hu n'),
            ih n', ink.action _ _ hf (hu i), p.partialSubstitution, aligned]
  exact gen _ (indices_nodup A.finite)

end

end OAI.Geometry.Skein.WeightedTangle
