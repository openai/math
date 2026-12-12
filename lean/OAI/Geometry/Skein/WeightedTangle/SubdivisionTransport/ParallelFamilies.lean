import OAI.Geometry.Skein.WeightedTangle.FinitePaths
import OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport.LocalSystem

/-!
Compatible local systems on pairs of resolved families assemble into parallel transport respecting
composition and the action of contexts.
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

namespace SubdivisionTransport
open _root_.CategoryTheory Filter _root_.Topology Set

variable {s : P → Site M}
  {x y : ∀ p, ClosedTerm X True (s p)}

structure ParallelTransport (C : Interpretation X) (x y : ∀ p, ClosedTerm X True (s p)) where
  Rel (p q : P) : Arrow C (s p) → Arrow C (s q) → Prop
  start {p q u v} : Rel p q u v → u.Route (x p) (y p)
  finish {p q u v} : Rel p q u v → v.Route (x q) (y q)
  span p q : Arrow.InducedByHomMap (x p) (y p) (x q) (y q) (Rel p q)
  unique {p q u v w} : Rel p q u v → Rel p q u w → v = w
  refl {p} {u : Arrow C (s p)} : u.Route (x p) (y p) → Rel p p u u
  trans {p q r u v w} : Rel p q u v → Rel q r v w → Rel p r u w

variable {p q r : P}

namespace ParallelTransport

variable (l : ParallelTransport C x y)

lemma exists_next {u : Arrow C (s p)} (q : P) (h : u.Route (x p) (y p)) :
    ∃ v, l.Rel p q u v := by
  obtain ⟨_, rfl⟩ := h.write
  exact ⟨_, (l.span p q).lift_rel _⟩

lemma id {u v} (h : l.Rel p p u v) : v = u :=
  l.unique h (l.refl (l.start h))

lemma symm {u v} (h : l.Rel p q u v) : l.Rel q p v u := by
  obtain ⟨w, k⟩ := l.exists_next p (l.finish h)
  rwa [l.id (l.trans h k)] at k

lemma split {u w} (h : l.Rel p r u w) (q : P) :
    ∃ v, l.Rel p q u v ∧ l.Rel q r v w := by
  obtain ⟨v, k⟩ := l.exists_next q (l.start h)
  exact ⟨v, k, l.trans (l.symm k) h⟩

def resolution (j : Q ⟶ P) : ParallelTransport C (fun q => x (j q)) (fun q => y (j q)) where
  Rel a b := l.Rel (j a) (j b)
  start := l.start
  finish := l.finish
  span a b := l.span (j a) (j b)
  unique := l.unique
  refl := l.refl
  trans := l.trans

lemma ext (k : ParallelTransport C x y)
    (h : ∀ a b u v, l.Rel a b u v → k.Rel a b u v) : l = k := by
  have e : l.Rel = k.Rel := by
    funext a b u v
    apply propext
    refine ⟨h a b u v, ?_⟩
    intro kv
    obtain ⟨w, hw⟩ := l.exists_next b (k.start kv)
    exact k.unique (h _ _ _ _ hw) kv ▸ hw
  cases l; cases k; cases e; rfl

lemma ext_local (k : ParallelTransport C x y)
    (h : ∀ p, ∃ U ∈ 𝓝 p, ∀ {Q : Topology.Prism} (f : Q ⟶ P), range f ⊆ U →
      l.resolution f = k.resolution f) : l = k := by
  apply l.ext k
  refine relay (fun a b => ∀ u v, l.Rel a b u v → k.Rel a b u v) ?_ ?_
  · intro a b c f g u w hw
    obtain ⟨v, i, j⟩ := l.split hw b
    exact k.trans (f _ _ i) (g _ _ j)
  intro p
  obtain ⟨U, m, e⟩ := h p
  refine ⟨U, m, ?_⟩
  intro Q f sub a b u v huv
  change (k.resolution f).Rel a b u v
  rw [← e f sub]
  exact huv

def ofParallel (D : RestrictedTransport C d) (hx : FinitePlot d x) (hy : FinitePlot d y) :
    ParallelTransport C x y where
  Rel := D.Parallel x y
  start h := h.start
  finish h := h.finish
  span := D.spans_parallel hx hy
  unique h := h.unique
  refl h := .refl D hx hy h
  trans h := h.trans

/-- Descend motion through frame changes. -/
def drop (x' y' : ∀ p, ClosedTerm X True (s p)) (a b : ∀ p, Arrow C (s p))
    (ra : ∀ p, (a p).Route (x p) (x' p))
    (rb : ∀ p, (b p).Route (y p) (y' p))
    (ia : ∀ p, (a p).IsIso) (ib : ∀ p, (b p).IsIso) :
    ParallelTransport C x' y' where
  Rel p q u v :=
    ∃ u' v', Arrow.Square (a p) (b p) u' u ∧ l.Rel p q u' v' ∧
      Arrow.Square (a q) (b q) v' v
  start := by
    rintro p _ _ _ ⟨_, _, i, -⟩
    rw [← (ra p).2, ← (rb p).2]
    exact i.bot
  finish := by
    rintro _ q _ _ ⟨_, _, _, _, k⟩
    rw [← (ra q).2, ← (rb q).2]
    exact k.bot
  span p q := by
    have left := (Arrow.InducedByHomMap.up (ia p) (ib p)).ends (ra p).2 (rb p).2 (ra p).1 (rb p).1
    have right :=
      (Arrow.InducedByHomMap.down (ia q) (ib q)).ends (ra q).1 (rb q).1 (ra q).2 (rb q).2
    refine (left.compose ((l.span p q).compose right)).imply ?_
    rintro _ _ _ _ ⟨_, i, _, j, k⟩
    exact ⟨_, _, i, j, k⟩

  unique := by
    rintro p q u v w ⟨_, _, i, j, k⟩ ⟨_, _, i', j', k'⟩
    cases i.top_unique i' (ib p)
    cases l.unique j j'
    exact k.bot_unique k' (ia q)
  refl := fun {p u} h => by
    rw [← (ra p).2, ← (rb p).2] at h
    have i := Arrow.Square.up h (ib p)
    refine ⟨_, _, i, l.refl ?_, i⟩
    rw [← (ra p).1, ← (rb p).1]
    exact i.top
  trans := by
    rintro p q r u v w ⟨_, _, i, j, k⟩ ⟨_, _, i', j', k'⟩
    cases k.top_unique i' (ib q)
    exact ⟨_, _, i, l.trans j j', k'⟩

end ParallelTransport

structure LocalTransport (C : Interpretation X) (x y : ∀ p, ClosedTerm X True (s p)) where
  fits {Q : Topology.Prism} (f : Q ⟶ P) : ParallelTransport C (fun q => x (f q)) (fun q => y (f q)) → Prop
  sep {Q : Topology.Prism} {f : Q ⟶ P} {l k} : fits f l → fits f k → l = k
  pull {Q R : Topology.Prism} {f : Q ⟶ P} {l} :
    fits f l → ∀ g : R ⟶ Q, fits (g ≫ f) (l.resolution g)
  cover : ∀ p, ∃ U ∈ 𝓝 p, ∀ {Q : Topology.Prism} (f : Q ⟶ P), Set.range f ⊆ U → ∃ l, fits f l

private abbrev Lane (C : Interpretation X) (x y : ∀ p, ClosedTerm X True (s p)) (p : P) :=
  {u : Arrow C (s p) // u.Route (x p) (y p)}

namespace ParallelTransport
variable (l : ParallelTransport C x y)

private def localTransport (p q : P) (u : Lane C x y p) : Lane C x y q :=
  ⟨_, l.finish (l.exists_next q u.property).choose_spec⟩

private lemma localTransport_rel (p q : P) (u : Lane C x y p) :
    l.Rel p q u.val (l.localTransport p q u).val :=
  (l.exists_next q u.property).choose_spec

end ParallelTransport

namespace LocalTransport
variable (K : LocalTransport C x y)

private def localSystem : LocalSystem (Lane C x y) where
  allows f := ∃ l, K.fits f l
  pull h g := ⟨_, K.pull h.choose_spec g⟩
  cover := K.cover
  step h a b v := ParallelTransport.localTransport h.choose a b v
  same h a v := Subtype.ext (h.choose.id (h.choose.localTransport_rel a a v))
  two h a b c v := Subtype.ext
    (h.choose.unique (h.choose.trans (h.choose.localTransport_rel a b v) (h.choose.localTransport_rel b c _))
      (h.choose.localTransport_rel a c v))
  resolution := by
    intro Q R f h g a b v
    have h' : ∃ l, K.fits (g ≫ f) l := ⟨_, K.pull h.choose_spec g⟩
    have e : h.choose.resolution g = h'.choose :=
      K.sep (K.pull h.choose_spec g) h'.choose_spec
    have rel := h'.choose.localTransport_rel a b v
    have rel' : (h.choose.resolution g).Rel a b v.val
        (h'.choose.localTransport a b v).val := by rw [e]; exact rel
    exact Subtype.ext (h.choose.unique rel' (h.choose.localTransport_rel (g a) (g b) v))

private def Cross (p q : P) (u : Arrow C (s p)) (v : Arrow C (s q)) :=
  ∃ h, v = (K.localSystem.carry p q ⟨u, h⟩).val

private lemma cross_trans {u v w}
    (h : K.Cross p q u v) (k : K.Cross q r v w) :
    K.Cross p r u w := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨_, rfl⟩ := k
  exact ⟨e, congrArg Subtype.val (K.localSystem.carry_trans p q r ⟨u, e⟩)⟩

private lemma of_local {f : Q ⟶ P} {l} (h : K.fits f l)
    {a b u v} (rel : l.Rel a b u v) :
    K.Cross (f a) (f b) u v := by
  have h' : ∃ l, K.fits f l := ⟨_, h⟩
  rw [K.sep h h'.choose_spec] at rel
  refine ⟨h'.choose.start rel, ?_⟩
  rw [K.localSystem.carry_local (f := f) h' a b]
  exact h'.choose.unique rel
    (h'.choose.localTransport_rel a b ⟨u, h'.choose.start rel⟩)

private lemma spans :
    ∀ p q, Arrow.InducedByHomMap (x p) (y p) (x q) (y q) (K.Cross p q) := by
  apply relay
  · intro p q r h k
    exact (h.compose k).imply fun _ _ _ _ ⟨_, a, b⟩ => K.cross_trans a b
  intro p
  obtain ⟨U, m, k⟩ := K.cover p
  refine ⟨U, m, ?_⟩
  intro Q f sub a b
  obtain ⟨l, h⟩ := k f sub
  exact (l.span a b).imply fun _ _ _ _ rel => K.of_local h rel

def parallelTransport : ParallelTransport C x y where
  Rel := K.Cross
  start := by rintro p q u v ⟨h,_⟩; exact h
  finish := by
    rintro p q u v ⟨h, rfl⟩
    exact (K.localSystem.carry p q ⟨u, h⟩).property
  span := K.spans
  unique := by rintro p q u v w ⟨_,rfl⟩ ⟨_,rfl⟩; rfl
  refl := fun {p u} h => ⟨h, congrArg Subtype.val (K.localSystem.carry_self p ⟨u, h⟩).symm⟩
  trans h := K.cross_trans h

lemma resolution_parallelTransport {f : Q ⟶ P} {l} (h : K.fits f l) :
    K.parallelTransport.resolution f = l :=
  (l.ext _ (fun _ _ _ _ rel => K.of_local h rel)).symm

end LocalTransport

structure ParallelFamilies (C : Interpretation X) where
  parallelTransport {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : P → Site M}
    {x y : ∀ p, ClosedTerm X True (s p)} :
    TermPlot x → TermPlot y → ParallelTransport C x y
  resolution {P Q : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : P → Site M}
    {x y : ∀ p, ClosedTerm X True (s p)}
    (hx : TermPlot x) (hy : TermPlot y) (f : Q ⟶ P) :
    (parallelTransport hx hy).resolution f = parallelTransport (hx.reindex f) (hy.reindex f)

/-- Compatibility with category operations and whiskering. -/
structure ParallelFamilies.Laws (J : ParallelFamilies C) (W : ContextAction C) : Prop where
  point {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : P → Site M}
    {x : ∀ p, ClosedTerm X True (s p)}
    (hx : TermPlot x) (p q : P) :
    (J.parallelTransport hx hx).Rel p q (C.idArrow (x p)) (C.idArrow (x q))
  mul {P : Topology.Prism} {M : Manifold.Collars.CollaredPiece 2} {s : P → Site M}
    {x y z : ∀ p, ClosedTerm X True (s p)}
    (hx : TermPlot x) (hy : TermPlot y) (hz : TermPlot z) (p q : P) (u v a b) :
    (J.parallelTransport hy hz).Rel p q u v →
    (J.parallelTransport hx hy).Rel p q a b →
    (J.parallelTransport hx hz).Rel p q (u * a) (v * b)

  applyContext {P : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {s : P → Site M} {a : P → Site N}
    {m : ∀ p, Context X True (a p) (s p)}
    {x y : ∀ p, ClosedTerm X True (a p)}
    (hm : TermPlot m) (hx : TermPlot x) (hy : TermPlot y) (p q : P) (u v) :
    (J.parallelTransport hx hy).Rel p q u v →
    (J.parallelTransport (hm.fill hx) (hm.fill hy)).Rel p q
      (W.applyContext (m p) u) (W.applyContext (m q) v)

namespace ParallelFamilies
variable (J : ParallelFamilies C)

lemma reindex_iff (hx : TermPlot x) (hy : TermPlot y) (f : Q ⟶ P) (a b u v) :
    (J.parallelTransport (hx.reindex f) (hy.reindex f)).Rel a b u v ↔
      (J.parallelTransport hx hy).Rel (f a) (f b) u v := by
  rw [← J.resolution]
  rfl

variable (x y z : ClosedPath X True s p q)

lemma spans :
    Arrow.InducedByHomMap x.lo y.lo x.hi y.hi ((J.parallelTransport x.plot y.plot).Rel p q) :=
  (J.parallelTransport x.plot y.plot).span p q

def move : Morita.CohomologyMap (C.complex x.lo y.lo) (C.complex x.hi y.hi) :=
  (J.spans x y).lift

lemma reach (u : C.homology x.lo y.lo) :
    (J.parallelTransport x.plot y.plot).Rel p q (C.arrow x.lo y.lo u)
      (C.arrow x.hi y.hi (J.move x y u)) :=
  (J.spans x y).lift_rel u

lemma move_eq {u : C.homology x.lo y.lo} {v : C.homology x.hi y.hi}
    (h : (J.parallelTransport x.plot y.plot).Rel p q (C.arrow x.lo y.lo u) (C.arrow x.hi y.hi v)) :
    J.move x y u = v :=
  C.arrow_injective _ _ ((J.parallelTransport x.plot y.plot).unique (J.reach x y u) h)

private lemma move_self (x y : ClosedPath X True s p p) (u : C.homology x.lo y.lo) :
    J.move x y u = u :=
  C.arrow_injective x.lo y.lo ((J.parallelTransport x.plot y.plot).id (J.reach x y u))

private lemma move_split (r : P) (a b) (u : C.homology x.lo y.lo) :
    J.move (x.back r a) (y.back r b)
      (J.move (x.front r a) (y.front r b) u) =
      J.move x y u := by
  symm
  apply J.move_eq
  exact (J.parallelTransport x.plot y.plot).trans (J.reach (x.front r a) (y.front r b) u)
    (J.reach (x.back r a) (y.back r b) _)

private lemma move_pull (f : Q ⟶ P) {a b : Q}
    (x y : ClosedPath X True s (f a) (f b)) (u : C.homology x.lo y.lo) :
    J.move (x.pull f) (y.pull f) u = J.move x y u :=
  J.move_eq (x.pull f) (y.pull f)
    ((J.reindex_iff x.plot y.plot f a b _ _).mpr (J.reach x y u))

variable {W : ContextAction C}

private lemma move_point (h : J.Laws W) :
    J.move x x (C.one x.lo) = C.one x.hi :=
  J.move_eq x x (h.point x.plot p q)

private lemma move_mul (h : J.Laws W) (u : C.homology y.lo z.lo) (v : C.homology x.lo y.lo) :
    J.move x z (u ⋄ v) = J.move y z u ⋄ J.move x y v := by
  apply J.move_eq
  rw [Interpretation.arrow_mul, Interpretation.arrow_mul]
  exact h.mul x.plot y.plot z.plot p q _ _ _ _ (J.reach y z u) (J.reach x y v)

private lemma move_act (h : J.Laws W) {a : P → Site N}
    (m : MovingContext X True s a p q) (u : C.homology x.lo y.lo) :
    J.move (m.fill x) (m.fill y) (W.act (x := x.lo) (y := y.lo) m.lo u) =
      W.act (x := x.hi) (y := y.hi) m.hi (J.move x y u) :=
  J.move_eq (m.fill x) (m.fill y)
    (h.applyContext m.plot x.plot y.plot p q _ _ (J.reach x y u))

def transport (W : FunctorialAction C) (h : J.Laws W.toContextAction) : Transport W True where
  move := J.move
  move_self := J.move_self
  move_split := J.move_split
  move_pull := J.move_pull
  move_one x := J.move_point x h
  move_mul x y z := J.move_mul x y z h
  move_act m x y := J.move_act x y h m

def restrictedTransport (W : FunctorialAction C) (h : J.Laws W.toContextAction) :
    RestrictedTransport C False :=
  (J.transport W h).restrictedTransport False

end ParallelFamilies
end SubdivisionTransport

end

end OAI.Geometry.Skein.WeightedTangle
