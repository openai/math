import OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport.ArcEquivalences
import OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport.LocalSystem

/-!
An arc resolution supplies compatible equivalences for its local subdivisions. These extend
comparison maps between interpretations.
-/

namespace OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}
variable {X Y Z : Labels} {R : Subdivision.LocalModels} {a : WeightedTangle.Site N}
  {s : WeightedTangle.Site M}
variable {C : Interpretation X} {E : Interpretation Y} {V : Interpretation Z}
variable {F : TermMap X Y True} {G : TermMap Y Z True}
variable {x y : ClosedTerm X True s}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

/-! `ArcResolution` packages sector resolutions and wire comparisons. -/

/-- A supply of resolutions and arc comparisons. -/
structure ArcResolution (R : Subdivision.LocalModels) (C : Interpretation X) where
  coherent : Coherent R X
  δ : Arcs R X
  hasFiniteFibers k : (δ k).HasFiniteFibers True
  arcIso (k) : C.iso (δ k) (wire R X k)

/-- A family of central endomorphisms. -/
structure CentralOperation (C : Interpretation X) where
  component {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : ClosedTerm X True s) : C.homology x x
  comm {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y : ClosedTerm X True s}
    (u : C.homology x y) : component y ⋄ u = u ⋄ component x

namespace CentralOperation
variable (b : CentralOperation C)

abbrev endArrow (x : ClosedTerm X True s) := C.arrow x x (b.component x)

lemma natural {p : Arrow C s} (r : p.Route x y) :
    Arrow.Square p p (b.endArrow x) (b.endArrow y) := by
  obtain ⟨u, rfl⟩ := r.write
  exact ⟨(b.endArrow x).route, (b.endArrow y).route,
    (Interpretation.arrow_mul ..).symm.trans
      ((congrArg (C.arrow x y) (b.comm u).symm).trans (Interpretation.arrow_mul ..))⟩

structure Preserved (D : RestrictedTransport C False) (d : Prop) : Prop where
  act {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {t : WeightedTangle.Site N}
      (A : Context X True t s) (x : ClosedTerm X True t) :
    A.HasFiniteFibers d → x.HasFiniteFibers d →
      D.act A (b.component x) = b.component (A.fill x)
  move {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {s : P → WeightedTangle.Site M} {p q : P}
      (x : ClosedPath X True s p q) :
    x.HasFiniteFibers d → D.move x x (b.component x.lo) = b.component x.hi

end CentralOperation

end

end OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport

namespace OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}
variable {X Y Z : Labels} {R : Subdivision.LocalModels} {a : WeightedTangle.Site N}
  {s : WeightedTangle.Site M}
variable {C : Interpretation X} {E : Interpretation Y} {V : Interpretation Z}
variable {F : TermMap X Y True} {G : TermMap Y Z True}
variable {x y : ClosedTerm X True s}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {D : RestrictedTransport C False} {S : ArcResolution R C} {J : RestrictedTransport E False}

structure ResolutionComparison (S : ArcResolution R C) (F : TermMap X Y True)
    (J : RestrictedTransport E False) where
  patch {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x : ClosedTerm X True s}
    (r : Resolution R x) : Arrow E (F.site s)
  route {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x : ClosedTerm X True s}
    (r : Resolution R x) :
    (patch r).Route (F.mapRegular (r.resolvedTerm S.δ)) (F.mapRegular x)
  iso {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x : ClosedTerm X True s}
    (r : Resolution R x) :
    (patch r).IsIso
  nil {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x : ClosedTerm X True s}
    (h : x.HasFiniteFibers True) :
    patch (.nil R h) = E.idArrow (F.mapRegular x)
  parallel {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {s : P → WeightedTangle.Site M} {x : ∀ p, ClosedTerm X True (s p)}
    (r : ResolutionFamily R x) (p q : P) :
    J.Parallel (fun i => F.mapRegular ((r.pt i).resolvedTerm S.δ)) (fun i => F.mapRegular (x i)) p q
      (patch (r.pt p)) (patch (r.pt q))
  applyContext {M N : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {a : WeightedTangle.Site N}
    {x y : ClosedTerm X True s} {r : Resolution R x} {r' : Resolution R y}
    {u v : Arrow E (F.site s)}
    {A : Context X True s a} (t : Resolution R A) :
    Arrow.Square (patch r) (patch r') u v →
      Arrow.Square (patch (t.plug (fun _ => r))) (patch (t.plug (fun _ => r')))
        (J.applyContext (F.context (t.resolvedTerm S.δ)) u) (J.applyContext (F.context A) v)

namespace ResolutionComparison

variable (m : ResolutionComparison S F J) (r : Resolution R x) (t : Resolution R y)

lemma spans_up :
    Arrow.InducedByHomMap (F.mapRegular x) (F.mapRegular y)
      (F.mapRegular (r.resolvedTerm S.δ)) (F.mapRegular (t.resolvedTerm S.δ))
      (fun v u => Arrow.Square (m.patch r) (m.patch t) u v) := by
  rw [← (m.route r).1, ← (m.route r).2, ← (m.route t).1, ← (m.route t).2]
  exact Arrow.InducedByHomMap.up (m.iso r) (m.iso t)

lemma spans_down :
    Arrow.InducedByHomMap (F.mapRegular (r.resolvedTerm S.δ)) (F.mapRegular (t.resolvedTerm S.δ))
      (F.mapRegular x) (F.mapRegular y)
      (Arrow.Square (m.patch r) (m.patch t)) := by
  rw [← (m.route r).1, ← (m.route r).2, ← (m.route t).1, ← (m.route t).2]
  exact Arrow.InducedByHomMap.down (m.iso r) (m.iso t)

end ResolutionComparison

namespace ResolutionComparison

abbrev comparison (m : ResolutionComparison S (.id X True) D) (r : Resolution R x) :
    Arrow C s := m.patch r

variable (m : ResolutionComparison S (.id X True) D)

lemma route_home (r : Resolution R x) :
    (m.comparison r).Route (r.resolvedTerm S.δ) x := m.route r

lemma iso_home (r : Resolution R x) :
    (m.comparison r).IsIso := m.iso r

lemma nil_home (h : x.HasFiniteFibers True) :
    m.comparison (.nil R h) = C.idArrow x := m.nil h

lemma parallel_home {s : P → WeightedTangle.Site M} {x : ∀ p, ClosedTerm X True (s p)}
    (r : ResolutionFamily R x) (p q : P) :
    D.Parallel (fun i => (r.pt i).resolvedTerm S.δ) x p q
      (m.comparison (r.pt p)) (m.comparison (r.pt q)) := m.parallel r p q

lemma applyContext_home {A : Context X True s a} (t : Resolution R A)
    {r : Resolution R x} {r' : Resolution R y} {u v : Arrow C s}
    (h : Arrow.Square (m.comparison r) (m.comparison r') u v) :
    Arrow.Square (m.comparison (t.plug (fun _ => r))) (m.comparison (t.plug (fun _ => r')))
      (D.applyContext (t.resolvedTerm S.δ) u) (D.applyContext A v) := m.applyContext t h

lemma spans_home (r : Resolution R x) (t : Resolution R y) :
    Arrow.InducedByHomMap x y (r.resolvedTerm S.δ) (t.resolvedTerm S.δ)
      (fun v u => Arrow.Square (m.comparison r) (m.comparison t) u v) :=
  m.spans_up r t

end ResolutionComparison

namespace ArcResolution

variable (S : ArcResolution R C)

lemma guides {s : P → WeightedTangle.Site M} {x : ∀ p, ClosedTerm X True (s p)}
    (r : ResolutionFamily R x) : FinitePlot True (fun i => (r.pt i).resolvedTerm S.δ) :=
  ⟨r.plot_resolvedTerm _, fun i => (r.pt i).hasFiniteFibers_resolvedTerm _ S.hasFiniteFibers⟩

end ArcResolution

namespace CentralOperation.Preserved

variable {b : CentralOperation C} (k : b.Preserved D True)
  (m : ResolutionComparison S (.id X True) D)

include k in
lemma applyContext {A : Context X True s a} (h : A.HasFiniteFibers True)
    (hx : x.HasFiniteFibers True) :
    D.applyContext A (b.endArrow x) = b.endArrow (A.fill x) :=
  congrArg (C.arrow _ _) (k.act A x h hx)

include k m in
lemma applyContext_any (A : Context X True s a) (x : ClosedTerm X True s) :
    D.applyContext A (b.endArrow x) = b.endArrow (A.fill x) := by
  obtain ⟨t⟩ := S.coherent.exists_resolution A
  obtain ⟨r⟩ := S.coherent.exists_resolution x
  have h := m.applyContext_home t (b.natural (m.route_home r))
  rw [k.applyContext (t.hasFiniteFibers_resolvedTerm _ S.hasFiniteFibers)
      (r.hasFiniteFibers_resolvedTerm _ S.hasFiniteFibers)] at h
  have esh : Context.fill (t.resolvedTerm S.δ) (r.resolvedTerm S.δ) =
      (t.plug (fun _ => r)).resolvedTerm S.δ :=
    (t.plug_resolvedTerm_eq (fun _ => r) S.δ).symm
  rw [esh] at h
  exact h.bot_unique (b.natural (m.route_home _)) (m.iso_home _)

variable {s : P → WeightedTangle.Site M} {x : ∀ p, ClosedTerm X True (s p)}

include k in
lemma parallel (h : FinitePlot True x) (p q : P) :
    D.Parallel x x p q (b.endArrow (x p)) (b.endArrow (x q)) := by
  let t := h.termPath p q
  have g := D.parallel_move t t (b.component t.lo) t.hasFiniteFibers_false t.hasFiniteFibers_false
  rw [k.move t (h.hasFiniteFibers_termPath p q)] at g
  exact g

include k m in
lemma parallel_resolutionFamily (r : ResolutionFamily R x) (p q : P) :
    D.Parallel x x p q (b.endArrow (x p)) (b.endArrow (x q)) := by
  have hx := r.plot_term.finitePlot
  obtain ⟨w, h⟩ :=
    RestrictedTransport.Parallel.exists_next D hx hx (p := p) q (b.endArrow (x p)).route
  have hs := m.parallel_home r p q
  have sq := (k.parallel (S.guides r) p q).square hs hs h (b.natural (m.route_home _))
  exact sq.bot_unique (b.natural (m.route_home _)) (m.iso_home _) ▸ h

include k m in
lemma parallel_any (h : TermPlot x) :
    ∀ p q, D.Parallel x x p q (b.endArrow (x p)) (b.endArrow (x q)) := by
  apply relay
  · exact fun _ _ _ e f => e.trans f
  intro p
  obtain ⟨U, u, exists_roll⟩ := (S.coherent.locallyResolvable h).exists_resolutionFamily p
  refine ⟨U, u, fun j sub q r => ?_⟩
  obtain ⟨t⟩ := exists_roll j sub
  exact RestrictedTransport.Parallel.of_pull j h.finitePlot h.finitePlot
    (k.parallel_resolutionFamily m t q r)

include k m in
lemma extend : b.Preserved D False where
  act A x _ _ := C.arrow_injective _ _ (k.applyContext_any m A x)
  move x h := C.arrow_injective _ _
    ((D.parallel_move x x _ h h).unique (k.parallel_any m x.plot _ _))

end CentralOperation.Preserved

end

end OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport

namespace OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism}
variable {X Y Z : Labels} {R : Subdivision.LocalModels} {a : WeightedTangle.Site N}
  {s : WeightedTangle.Site M}
variable {C : Interpretation X} {E : Interpretation Y} {V : Interpretation Z}
variable {F : TermMap X Y True} {G : TermMap Y Z True}
variable {x y : ClosedTerm X True s}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {S : ArcResolution R C} {D : RestrictedTransport C False} {J : RestrictedTransport E False}

abbrev limited (D : RestrictedTransport C False) : RestrictedTransport C True :=
  D.transport.restrictedTransport True

private lemma parallel_limit {s : P → WeightedTangle.Site M}
    {x y : ∀ p, ClosedTerm X True (s p)} {p q : P}
    {u : Arrow C (s p)} {v : Arrow C (s q)}
    (h : (limited D).Parallel x y p q u v) :
    D.Parallel x y p q u v := by
  refine ⟨h.src.plot.finitePlot, h.tgt.plot.finitePlot, ?_⟩
  exact h.rel

private lemma action_limit (L : RestrictedMap (limited D) J F)
    (A : Context X True s a) (u : Arrow C s)
    (h : A.HasFiniteFibers True) (k : u.HasFiniteFibers True) :
    L.mapArrow (D.applyContext A u) = J.applyContext (F.context A) (L.mapArrow u) :=
  L.sets.action A u h k

variable (m : ResolutionComparison S (.id X True) D) (n : ResolutionComparison S F J)
variable (L : RestrictedMap (limited D) J F)

lemma ResolutionComparison.src_square {r : Resolution R x} {t : Resolution R y} {a u : Arrow C s}
    (h : Arrow.Square (m.comparison r) (m.comparison t) a u) :
    a.Route (r.resolvedTerm S.δ) (t.resolvedTerm S.δ) :=
  ⟨h.top.1.trans (m.route_home r).1, h.top.2.trans (m.route_home t).1⟩

lemma ResolutionComparison.hasFiniteFibers_square {r : Resolution R x} {t : Resolution R y}
    {a u : Arrow C s}
    (h : Arrow.Square (m.comparison r) (m.comparison t) a u) :
    a.HasFiniteFibers True :=
  (m.src_square h).hasFiniteFibers (r.hasFiniteFibers_resolvedTerm _ S.hasFiniteFibers)
    (t.hasFiniteFibers_resolvedTerm _ S.hasFiniteFibers)

def Matches (r : Resolution R x) (t : Resolution R y)
    (u : Arrow C s) (v : Arrow E (F.site s)) : Prop :=
  ∃ a, Arrow.Square (m.comparison r) (m.comparison t) a u ∧
    Arrow.Square (n.patch r) (n.patch t) (L.mapArrow a) v

namespace Matches

lemma spans (r : Resolution R x) (t : Resolution R y) :
    Arrow.InducedByHomMap x y (F.mapRegular x) (F.mapRegular y) (Matches m n L r t) := by
  apply ((m.spans_home r t).compose
    ((Arrow.InducedByHomMap.mapRestricted L.toRestrictedHomMap _ _).compose (n.spans_down r t))).imply
  rintro u v _ _ ⟨a, h, _, rfl, k⟩
  exact ⟨a, h, k⟩

lemma nil {u : Arrow C s} (hu : u.HasFiniteFibers True) :
    Matches m n L (.nil R hu.1) (.nil R hu.2) u (L.mapArrow u) := by
  use u
  rw [m.nil_home, m.nil_home, n.nil, n.nil]
  exact ⟨Arrow.Square.refl _, Arrow.Square.refl (L.mapArrow u)⟩

variable {m n L} {r : Resolution R x} {t : Resolution R y}
variable {u : Arrow C s} {v : Arrow E (F.site s)}

lemma unique {w} (h : Matches m n L r t u v) (k : Matches m n L r t u w) : v = w := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, k⟩ := k
  cases ha.top_unique hb (m.iso_home t)
  exact h.bot_unique k (n.iso r)

lemma from_route (h : Matches m n L r t u v) : u.Route x y := by
  obtain ⟨_, sq, _⟩ := h
  exact ⟨sq.bot.1.trans (m.route_home r).2, sq.bot.2.trans (m.route_home t).2⟩

lemma to_route (h : Matches m n L r t u v) : v.Route (F.mapRegular x) (F.mapRegular y) := by
  obtain ⟨_, _, sq⟩ := h
  exact ⟨sq.bot.1.trans (n.route r).2, sq.bot.2.trans (n.route t).2⟩

lemma mul {z : ClosedTerm X True s} {j : Resolution R z} {u' v'}
    (h : Matches m n L r t u v)
    (k : Matches m n L j r u' v') :
    Matches m n L j t (u * u') (v * v') := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, k⟩ := k
  refine ⟨_, ha.mul hb, ?_⟩
  rw [L.mapArrow_mul a b (ha.top.join hb.top) (m.hasFiniteFibers_square ha)
      (m.hasFiniteFibers_square hb)]
  exact h.mul k

lemma applyContext (h : Matches m n L r t u v)
    {A : Context X True s a} (w : Resolution R A) :
    Matches m n L (w.plug (fun _ => r)) (w.plug (fun _ => t))
      (D.applyContext A u) (J.applyContext (F.context A) v) := by
  obtain ⟨b, hb, h⟩ := h
  refine ⟨_, m.applyContext_home w hb, ?_⟩
  rw [action_limit L _ b (w.hasFiniteFibers_resolvedTerm _ S.hasFiniteFibers)
      (m.hasFiniteFibers_square hb)]
  exact n.applyContext w h

lemma move {s : P → WeightedTangle.Site M} {x y : ∀ p, ClosedTerm X True (s p)} {p q : P}
    {u : Arrow C (s p)} {v : Arrow E (F.site (s p))} {u' v'}
    (r : ResolutionFamily R x) (t : ResolutionFamily R y)
    (hu : D.Parallel x y p q u u')
    (hv : J.Parallel (fun i => F.mapRegular (x i)) (fun i => F.mapRegular (y i)) p q v v')
    (h : Matches m n L (r.pt p) (t.pt p) u v) :
    Matches m n L (r.pt q) (t.pt q) u' v' := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, g⟩ := RestrictedTransport.Parallel.exists_next (limited D) (S.guides r) (S.guides t)
    (p := p) q (m.src_square ha)
  exact ⟨b,
    (parallel_limit g).square (m.parallel_home r p q) (m.parallel_home t p q) hu ha,
    (g.roll L.sets).square (n.parallel r p q) (n.parallel t p q) hv h⟩

end Matches

def Along (r t : Resolution R x) : Prop :=
  Matches m n L r t (C.idArrow x) (E.idArrow (F.mapRegular x))

/-- Alignment condition for descending the morphism. -/
def Aligned : Prop :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x : ClosedTerm X True s}
    {r t : Resolution R x},
    Refine r t → Along m n L r t

namespace Along

lemma of_transition (r t : Resolution R x)
    (a : Arrow C s) (route : a.Route (r.resolvedTerm S.δ) (t.resolvedTerm S.δ))
    (h : m.comparison t * a = m.comparison r)
    (k : n.patch t * L.mapArrow a = n.patch r) :
    Along m n L r t := by
  refine ⟨a, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [(m.route_home r).1, (m.route_home t).1]; exact route
  · rw [(m.route_home r).2, (m.route_home t).2]; exact Arrow.route _
  · exact h.trans (m.route_home r).after.symm
  · rw [(n.route r).1, (n.route t).1]; exact route.mapRestricted L.toRestrictedHomMap
  · rw [(n.route r).2, (n.route t).2]; exact Arrow.route _
  · exact k.trans (n.route r).after.symm

lemma refl (r : Resolution R x) : Along m n L r r := by
  apply of_transition m n L r r (C.idArrow (r.resolvedTerm S.δ)) (Arrow.route _)
  · exact (m.route_home r).before
  · rw [L.mapArrow_idArrow _ (r.hasFiniteFibers_resolvedTerm _ S.hasFiniteFibers)]
    exact (n.route r).before

lemma movingResolution (t : MovingResolution P R x) (p q : P) : Along m n L (t.pt p) (t.pt q) := by
  exact Matches.move ((t.pt p).const P) t
    (RestrictedTransport.Parallel.idArrow D (.const x.hasFiniteFibers_false) p q)
    (RestrictedTransport.Parallel.idArrow J (.const (F.mapRegular x).hasFiniteFibers_false) p q)
    (refl m n L (t.pt p))

variable {m n L}

lemma pre {r r' : Resolution R x} {t : Resolution R y} {u v}
    (h : Along m n L r' r)
    (k : Matches m n L r t u v) :
    Matches m n L r' t u v := by
  have := k.mul h
  rwa [k.from_route.before, k.to_route.before] at this

lemma post {r : Resolution R x} {t t' : Resolution R y} {u v}
    (h : Along m n L t t')
    (k : Matches m n L r t u v) :
    Matches m n L r t' u v := by
  have := Matches.mul h k
  rwa [k.from_route.after, k.to_route.after] at this

lemma trans {r t j : Resolution R x} (h : Along m n L r t) (k : Along m n L t j) :
    Along m n L r j :=
  h.pre k

lemma symm {r t : Resolution R x} (h : Along m n L r t) : Along m n L t r := by
  have k := (Matches.spans m n L t r).lift_rel (C.one x)
  have e := (h.pre k).unique (refl m n L r)
  exact (e ▸ k : Matches m n L t r (C.idArrow x) (E.idArrow (F.mapRegular x)))

end Along

lemma Aligned.all {m n L} (h : Aligned (S := S) (D := D) (J := J) (F := F) m n L)
    (r t : Resolution R x) : Along m n L r t := by
  induction S.coherent.connected r t with
  | rel _ _ e =>
    cases e with
    | finer k => exact h k
    | move j p q => exact Along.movingResolution m n L j p q
  | refl => exact Along.refl ..
  | symm _ _ _ k => exact k.symm
  | trans _ _ _ _ _ k l => exact k.trans l

namespace ExtendComparison

private def base (S : ArcResolution R C) (x : ClosedTerm X True s) : Resolution R x :=
  (S.coherent.exists_resolution x).some

def interpretationMap : InterpretationMap C E F where
  map {_ _ x y} := (Matches.spans m n L (base S x) (base S y)).lift
  map_one x := E.arrow_injective _ _
    (((Matches.spans m n L (base S x) (base S x)).lift_rel (C.one x)).unique
      (Along.refl m n L (base S x)))
  map_mul {_ _ x y z} u v := by
    have prod := ((Matches.spans m n L (base S y) (base S z)).lift_rel u).mul
      ((Matches.spans m n L (base S x) (base S y)).lift_rel v)
    rw [← Interpretation.arrow_mul, ← Interpretation.arrow_mul] at prod
    exact E.arrow_injective _ _
      (((Matches.spans m n L (base S x) (base S z)).lift_rel _).unique prod)

variable {m n L}

lemma compatible (h : Aligned m n L) (r : Resolution R x) (t : Resolution R y)
    {u : Arrow C s} (hu : u.Route x y) :
    Matches m n L r t u ((interpretationMap m n L).mapArrow u) := by
  obtain ⟨a, rfl⟩ := hu.write
  exact (h.all (base S y) t).post ((h.all r (base S x)).pre
    ((Matches.spans m n L (base S x) (base S y)).lift_rel a))

lemma eq (h : Aligned m n L) {r : Resolution R x} {t : Resolution R y}
    {u v} (k : Matches m n L r t u v) :
    (interpretationMap m n L).mapArrow u = v :=
  (compatible h r t k.from_route).unique k

lemma restricts (h : Aligned m n L) (u : Arrow C s) (hu : u.HasFiniteFibers True) :
    (interpretationMap m n L).mapArrow u = L.mapArrow u :=
  eq h (Matches.nil m n L hu)

lemma action (h : Aligned m n L) (A : Context X True s a) (u : Arrow C s) :
    (interpretationMap m n L).mapArrow (D.applyContext A u) =
      J.applyContext (F.context A) ((interpretationMap m n L).mapArrow u) := by
  obtain ⟨t⟩ := S.coherent.exists_resolution A
  exact eq h ((compatible h (base S _) (base S _) u.route).applyContext t)

section Motion
variable {s : P → WeightedTangle.Site M} {x y : ∀ p, ClosedTerm X True (s p)}

lemma parallel_resolutionFamily (h : Aligned m n L) (r : ResolutionFamily R x)
    (t : ResolutionFamily R y)
    {p q : P} {u v} (hu : D.Parallel x y p q u v) :
    J.Parallel (fun i => F.mapRegular (x i)) (fun i => F.mapRegular (y i)) p q
      ((interpretationMap m n L).mapArrow u) ((interpretationMap m n L).mapArrow v) := by
  have hp := compatible h (r.pt p) (t.pt p) hu.start
  have hx : FinitePlot False (fun i => F.mapRegular (x i)) := (F.plot hu.src.plot).finitePlot
  have hy : FinitePlot False (fun i => F.mapRegular (y i)) := (F.plot hu.tgt.plot).finitePlot
  obtain ⟨w, k⟩ := RestrictedTransport.Parallel.exists_next J hx hy (p := p) q hp.to_route
  exact (eq h (Matches.move r t hu k hp)).symm ▸ k

lemma parallel (h : Aligned m n L) (hx : TermPlot x) (hy : TermPlot y) :
    ∀ (p q : P) {u v}, D.Parallel x y p q u v →
      J.Parallel (fun i => F.mapRegular (x i)) (fun i => F.mapRegular (y i)) p q
        ((interpretationMap m n L).mapArrow u) ((interpretationMap m n L).mapArrow v) := by
  apply relay
  · intro p q r k l u v hu
    obtain ⟨w, g⟩ := RestrictedTransport.Parallel.exists_next D hu.src hu.tgt (p := p) q hu.start
    exact (k g).trans (l (g.symm.trans hu))
  intro p
  obtain ⟨U, hu, k⟩ := (S.coherent.locallyResolvable hx).exists_resolutionFamily p
  obtain ⟨V, hv, l⟩ := (S.coherent.locallyResolvable hy).exists_resolutionFamily p
  refine ⟨_, inter_mem hu hv, ?_⟩
  intro Q f sub q z u v g
  obtain ⟨r⟩ := k f (fun _ e => (sub e).1)
  obtain ⟨t⟩ := l f (fun _ e => (sub e).2)
  have fx : FinitePlot False (fun i => F.mapRegular (x i)) := (F.plot hx).finitePlot
  have fy : FinitePlot False (fun i => F.mapRegular (y i)) := (F.plot hy).finitePlot
  exact RestrictedTransport.Parallel.of_pull f fx fy (parallel_resolutionFamily h r t (g.pull f))

end Motion

def extend (h : Aligned m n L) : RestrictedMap D J F where
  toRestrictedHomMap := (interpretationMap m n L).restrictedHomMap False
  sets := {
    preservesFiniteness _ := False.elim
    context _ := False.elim
    action A u _ _ := action h A u
    closedPath x y u hx hy := by
      have fwd := parallel h x.plot y.plot _ _ (D.parallel_move x y u hx hy)
      have motion := J.parallel_move (F.closedPath x) (F.closedPath y)
        ((interpretationMap m n L).map (x := x.lo) (y := y.lo) u)
        (F.closedPath x).hasFiniteFibers_false (F.closedPath y).hasFiniteFibers_false
      exact E.arrow_injective _ _ (fwd.unique motion)
  }

end ExtendComparison

variable {m n L}

/-- Extension compatible with given reductions, assuming alignment and compatibility of patches. -/
lemma Aligned.extend (h : Aligned m n L)
    (U : InterpretationMap C V (F.compose G)) (W : InterpretationMap E V G)
    (dry : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (u : Arrow C s),
        u.HasFiniteFibers True →
      W.mapArrow (L.mapArrow u) = U.mapArrow u)
    (patches : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
        {x : ClosedTerm X True s} (r : Resolution R x),
      W.mapArrow (n.patch r) = U.mapArrow (m.comparison r)) :
    ∃ T : RestrictedMap D J F,
      (∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (u : Arrow C s),
          u.HasFiniteFibers True → T.mapArrow u = L.mapArrow u) ∧
      (∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (u : Arrow C s),
          W.mapArrow (T.mapArrow u) = U.mapArrow u) := by
  refine ⟨ExtendComparison.extend h, fun u => ExtendComparison.restricts h u, ?_⟩
  intro M s u
  obtain ⟨r⟩ := S.coherent.exists_resolution u.src
  obtain ⟨t⟩ := S.coherent.exists_resolution u.tgt
  obtain ⟨a, hm, hn⟩ := ExtendComparison.compatible h r t u.route
  have k := hn.mapArrow W
  rw [dry a (m.hasFiniteFibers_square hm), patches r, patches t] at k
  exact k.bot_unique (hm.mapArrow U) ((m.iso_home r).mapArrow U)

end

end OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport

namespace OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
variable {X Y Z : Labels} {R : Subdivision.LocalModels} {a : WeightedTangle.Site N}
  {s : WeightedTangle.Site M}
variable {C : Interpretation X} {E : Interpretation Y} {V : Interpretation Z}
variable {F : TermMap X Y True} {G : TermMap Y Z True}
variable {x y : ClosedTerm X True s}

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {D : RestrictedTransport C False} {J : RestrictedTransport E False}
  {B : RestrictedTransport V False}

def give {d : Prop} {A : RestrictedTransport C d}
    (J : RestrictedTransport E False) (L : RestrictedMap A (limited J) F) :
    RestrictedMap A J F where
  toRestrictedHomMap := L.toRestrictedHomMap
  sets := {
    preservesFiniteness _ := False.elim
    context _ := False.elim
    action := L.sets.action
    closedPath := L.sets.closedPath
  }

variable {S : ArcResolution R C}

def ArcEquivalences.resolutionComparison (n : ArcEquivalences R S.δ F J) :
    ResolutionComparison S F J where
  patch := n.patch
  route := n.route_patch
  iso := n.iso_patch
  nil := n.patch_nil
  parallel := n.parallel_patch
  applyContext t := n.patch_applyContext t _ _

lemma ResolutionComparison.detect (m : ResolutionComparison S (.id X True) D)
    (T T' : InterpretationMap C E F)
    (dry : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (u : Arrow C s),
        u.HasFiniteFibers True →
      T.mapArrow u = T'.mapArrow u)
    (patches : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
        {x : ClosedTerm X True s} (r : Resolution R x),
      T.mapArrow (m.comparison r) = T'.mapArrow (m.comparison r))
    (u : Arrow C s) :
    T.mapArrow u = T'.mapArrow u := by
  obtain ⟨r⟩ := S.coherent.exists_resolution u.src
  obtain ⟨t⟩ := S.coherent.exists_resolution u.tgt
  have sq := (m.spans_home r t).lift_rel u.val
  have h := sq.mapArrow T
  rw [dry _ (m.hasFiniteFibers_square sq), patches, patches] at h
  exact h.bot_unique (sq.mapArrow T') ((m.iso_home r).mapArrow T')

namespace ArcResolution

variable (S)

def arcEquivalences (D : RestrictedTransport C False) : ArcEquivalences R S.δ (.id X True) D :=
  ArcEquivalences.ofIso (PlacementMap.id X) S.arcIso

abbrev arrow (k : R.Key) : Arrow C (R.site k) :=
  C.isoArrow (S.δ k) (wire R X k) (S.arcIso k)

lemma route_arrow (k : R.Key) :
    (S.arrow k).Route (S.δ k) (wire R X k) := C.route_isoArrow ..

lemma iso_arrow (k : R.Key) : (S.arrow k).IsIso := C.iso_isoArrow ..

include S in
lemma kept {b : CentralOperation C} (h : b.Preserved D True) : b.Preserved D False :=
  h.extend (S.arcEquivalences D).resolutionComparison

lemma detect {F' : TermMap X Y True} (p : PlacementMap F)
    (T : RestrictedMap D J F) (T' : RestrictedMap D J F')
    (eq : F = F')
    (dry : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (u : Arrow C s),
        u.HasFiniteFibers True →
      HEq (T.mapArrow u) (T'.mapArrow u))
    (arc : ∀ k, HEq (T.mapArrow (S.arrow k)) (T'.mapArrow (S.arrow k)))
    (u : Arrow C s) :
    HEq (T.mapArrow u) (T'.mapArrow u) := by
  cases eq
  let m := S.arcEquivalences D
  refine heq_of_eq (m.resolutionComparison.detect T.interpretationMap T'.interpretationMap
    (fun a ha => eq_of_heq (dry a ha)) ?_ u)
  intro M s x r
  exact (m.over_patch T p r).trans
    (((m.compose T p).patch_eq (m.compose T' p)
      (fun k => eq_of_heq (arc k)) r).trans (m.over_patch T' p r).symm)

private lemma multiAction_limit {L : I → Manifold.Collars.CollaredPiece 2}
    {t : ∀ i, WeightedTangle.Site (L i)}
    (D : RestrictedTransport C False) (A : Term X True t s) (u : ∀ i, Arrow C (t i))
    (h : A.HasFiniteFibers True) (hu : ∀ i, (u i).HasFiniteFibers True) :
    (limited D).multiAction A u = D.multiAction A u := by
  have k : RestrictedTransport.Extends (limited D) D := {
    preservesFiniteness _ := False.elim
    context _ := False.elim
    action _ _ _ _ := rfl
    closedPath _ _ _ _ _ := rfl
  }
  exact k.multiAction (PlacementMap.id X) A u h hu

private lemma transition_finite (D : RestrictedTransport C False)
    {k : R.Key} (l : Resolution R (wire R X k)) :
    ((S.arcEquivalences D).transition l).HasFiniteFibers True :=
  ((S.arcEquivalences D).route_transition l).hasFiniteFibers (S.hasFiniteFibers k)
    (l.hasFiniteFibers_resolvedTerm _ S.hasFiniteFibers)

/-- Alignment follows if the bends map correctly. -/
lemma aligned (n : ArcEquivalences R S.δ F J) (L : RestrictedMap (limited D) J F)
    (bends : ∀ k (l : Resolution R (wire R X k)),
      L.mapArrow ((S.arcEquivalences D).transition l) = n.transition l) :
    Aligned (S.arcEquivalences D).resolutionComparison n.resolutionComparison L := by
  rintro M s x r t ⟨l, h⟩
  let v : ∀ j, Arrow C (R.site (r.idx.key j)) :=
    fun j => (S.arcEquivalences D).transition (l j)
  refine Along.of_transition _ _ _ _ _ (D.multiAction r.arcContext v)
    ((S.arcEquivalences D).route_finer h) ((S.arcEquivalences D).patch_finer h) ?_
  have dry j : (v j).HasFiniteFibers True := S.transition_finite D (l j)
  rw [← multiAction_limit D _ _ r.hasFiniteFibers_arcContext dry,
    L.sets.multiAction n.placementMap _ _ r.hasFiniteFibers_arcContext dry]
  have eq : (fun j => L.mapArrow (v j)) = (fun j => n.transition (l j)) :=
    funext (fun j => bends _ (l j))
  rw [eq]
  exact n.patch_finer h

private lemma lift_arcEquivalences (p : PlacementMap F)
    (U : RestrictedMap D B (F.compose G)) (W : RestrictedMap J B G)
    (clear : ∀ k, LiftsIsomorphisms W.interpretationMap (F.mapRegular (S.δ k))
        (F.mapRegular (wire R X k))) :
    ∃ n : ArcEquivalences R S.δ F J,
      ∀ k, W.mapArrow (n.arc k) = U.mapArrow (S.arrow k) := by
  choose b hb ib eq using fun k =>
    (clear k).arrow ((S.route_arrow k).mapRestricted U.toRestrictedHomMap) ((S.iso_arrow k).mapArrow U.interpretationMap)
  exact ⟨⟨p, b, hb, ib⟩, eq⟩

lemma extend {H : TermMap X Z True} (p : PlacementMap F) (g : PlacementMap G)
    (eq : F.compose G = H)
    (U : RestrictedMap D B H) (W : RestrictedMap J B G)
    (clear : ∀ k, LiftsIsomorphisms W.interpretationMap (F.mapRegular (S.δ k))
        (F.mapRegular (wire R X k)))
    (L : RestrictedMap (limited D) J F)
    (dry : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (u : Arrow C s),
        u.HasFiniteFibers True →
      HEq (W.mapArrow (L.mapArrow u)) (U.mapArrow u)) :
    ∃ T : RestrictedMap D J F,
      (∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (u : Arrow C s),
          u.HasFiniteFibers True →
        T.mapArrow u = L.mapArrow u) ∧
      (∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (u : Arrow C s),
        HEq (W.mapArrow (T.mapArrow u)) (U.mapArrow u)) := by
  cases eq
  obtain ⟨n, arc⟩ := S.lift_arcEquivalences p U W clear
  let m := S.arcEquivalences D
  let m' : ArcEquivalences R S.δ (F.compose G) B := m.compose U (p.compose g)
  let n' : ArcEquivalences R S.δ (F.compose G) B := n.compose W g
  have align : Aligned m.resolutionComparison n.resolutionComparison L := by
    apply S.aligned
    intro k l
    have e : W.mapArrow (n.transition l) = U.mapArrow (m.transition l) :=
      (n.over_transition W g l).trans
        ((n'.transition_eq m' arc l).trans (m.over_transition U (p.compose g) l).symm)
    exact (clear k).detect_post (n.route_patch l) (n.iso_patch l)
      ((m.route_transition l).mapRestricted L.toRestrictedHomMap) (n.route_transition l)
      ((m.iso_transition l).mapRestricted L.toRestrictedHomMap (S.transition_finite D l)) (n.iso_transition l)
      ((eq_of_heq (dry (m.transition l) (S.transition_finite D l))).trans e.symm)
  obtain ⟨T, h, k⟩ := align.extend U.interpretationMap W.interpretationMap
    (fun u hu => eq_of_heq (dry u hu))
    (fun r => (n.over_patch W g r).trans
      ((n'.patch_eq m' arc r).trans (m.over_patch U (p.compose g) r).symm))
  exact ⟨T, h, fun u => heq_of_eq (k u)⟩

end ArcResolution

end

end OAI.Geometry.Skein.WeightedTangle.SubdivisionTransport
