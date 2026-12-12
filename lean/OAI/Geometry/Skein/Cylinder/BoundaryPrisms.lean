import OAI.Geometry.Skein.Cylinder.DisjointPlacements

/-!
Boundary labels and phases are transported along parametrized placements. Endpoint restriction is
compatible with identity and composition.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

structure Boundary (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2) where
  src : PhasedTangle.Boundary h Y.toOpenManifold
  tgt : PhasedTangle.Boundary h Y.toOpenManifold
  same : tgt.phases = src.phases

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

namespace Boundary

abbrev s (e : Cylinder.Boundary h Y) : Configuration Y := e.src.points

abbrev t (e : Cylinder.Boundary h Y) : Configuration Y := e.tgt.points

def phase (e : Cylinder.Boundary h Y) : Y.X → Circle := e.tgt.phase / e.src.phase

def rev (e : Cylinder.Boundary h Y) : Cylinder.Boundary h Y := ⟨e.tgt, e.src, e.same.symm⟩

def unit (p : PhasedTangle.Boundary h Y.toOpenManifold) : Cylinder.Boundary h Y := ⟨p, p, rfl⟩

def forget (e : Cylinder.Boundary h Y) : Cylinder.Boundary .bare Y :=
  ⟨e.src.forget, e.tgt.forget, rfl⟩

def bare (p q : Configuration Y) : Cylinder.Boundary .bare Y :=
  ⟨unphasedBoundary p, unphasedBoundary q, rfl⟩

theorem phase_rev (e : Cylinder.Boundary h Y) : e.rev.phase = e.phase⁻¹ := (inv_div ..).symm

theorem phase_unit (p : PhasedTangle.Boundary h Y.toOpenManifold) :
    (unit p).phase = 1 := div_self' _

theorem bare_phase (e : Cylinder.Boundary .bare Y) : e.phase = 1 := by
  rw [phase, e.src.u_one, e.tgt.u_one, div_self']

theorem ext {e e' : Cylinder.Boundary h Y} (hs : e.src = e'.src) (ht : e.tgt = e'.tgt) :
    e = e' := by
  cases e; cases e'; congr

theorem bare_ext {e e' : Cylinder.Boundary .bare Y} (hs : e.s = e'.s) (ht : e.t = e'.t) : e = e' :=
  ext (Boundary.unphased_ext hs) (Boundary.unphased_ext ht)

end Boundary

section
variable {k : ℕ}

structure BoundaryFamily (P : OpenManifold k) (s : Set P.X) (e : P.X → Cylinder.Boundary h Y) :
    Prop where
  src : BoundaryFamilyOn P s (fun p => (e p).src)
  tgt : BoundaryFamilyOn P s (fun p => (e p).tgt)

variable {P : OpenManifold k} {s : Set P.X}

theorem BoundaryFamily.rev {e : P.X → Cylinder.Boundary h Y} (he : Cylinder.BoundaryFamily P s e) :
    Cylinder.BoundaryFamily P s (fun p => (e p).rev) :=
  ⟨he.tgt, he.src⟩

theorem BoundaryFamily.forget {e : P.X → Cylinder.Boundary h Y}
    (he : Cylinder.BoundaryFamily P s e) :
    Cylinder.BoundaryFamily P s (fun p => (e p).forget) :=
  ⟨he.src.forget, he.tgt.forget⟩

end

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {s : Set E} {t : Set F}

structure BoundaryPiecewiseSmooth (e : s → Cylinder.Boundary h Y) : Prop where
  src : BoundaryPlot (fun p => (e p).src)
  tgt : BoundaryPlot (fun p => (e p).tgt)

theorem BoundaryPiecewiseSmooth.rev {e : s → Cylinder.Boundary h Y}
    (he : BoundaryPiecewiseSmooth e) :
    BoundaryPiecewiseSmooth (fun p => (e p).rev) :=
  ⟨he.tgt, he.src⟩

theorem BoundaryPiecewiseSmooth.forget {e : s → Cylinder.Boundary h Y}
    (he : BoundaryPiecewiseSmooth e) :
    BoundaryPiecewiseSmooth (fun p => (e p).forget) :=
  ⟨he.src.forget, he.tgt.forget⟩

theorem BoundaryPiecewiseSmooth.const (x : Cylinder.Boundary h Y) :
    BoundaryPiecewiseSmooth (fun _ : s => x) :=
  ⟨.const _, .const _⟩

theorem BoundaryPiecewiseSmooth.reindex {e : s → Cylinder.Boundary h Y}
    (he : BoundaryPiecewiseSmooth e) {r : t → s}
    (l : Topology.AffinePlot.IsPLMap r) :
    BoundaryPiecewiseSmooth (fun p => e (r p)) :=
  ⟨he.src.reindex l, he.tgt.reindex l⟩

end

structure EndpointFamily (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2)
    (P : Topology.Prism) where
  get : P → PhasedTangle.Boundary h Y.toOpenManifold
  piecewiseSmooth : BoundaryPlot get

structure BoundaryPrism (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2)
    (P : Topology.Prism) where
  get : P → Cylinder.Boundary h Y
  piecewiseSmooth : BoundaryPiecewiseSmooth get

open _root_.CategoryTheory
variable {P Q : Topology.Prism}

namespace EndpointFamily

def p (a : EndpointFamily h Y P) (z : P) : Configuration Y := (a.get z).points

def L (a : EndpointFamily h Y P) (z : P) := (a.get z).phases

def forget (a : EndpointFamily h Y P) : EndpointFamily .bare Y P := ⟨_, a.piecewiseSmooth.forget⟩

def pull (a : EndpointFamily h Y P) (r : Q ⟶ P) : EndpointFamily h Y Q :=
  ⟨_, a.piecewiseSmooth.reindex (Topology.Prism.piecewiseLinear r)⟩

def stationary (P : Topology.Prism) (x : PhasedTangle.Boundary h Y.toOpenManifold) :
    EndpointFamily h Y P :=
  ⟨_, .const x⟩

theorem ext {a b : EndpointFamily h Y P} (e : ∀ z, a.get z = b.get z) : a = b := by
  cases a; cases b; cases funext e; rfl

theorem bare_ext {a b : EndpointFamily .bare Y P} (e : a.p = b.p) : a = b :=
  ext fun z => Boundary.unphased_ext (congrFun e z)

end EndpointFamily

namespace BoundaryPrism

def src (x : BoundaryPrism h Y P) : EndpointFamily h Y P := ⟨_, x.piecewiseSmooth.src⟩

def tgt (x : BoundaryPrism h Y P) : EndpointFamily h Y P := ⟨_, x.piecewiseSmooth.tgt⟩

theorem same (x : BoundaryPrism h Y P) : x.tgt.L = x.src.L :=
  funext fun p => (x.get p).same

def band (a b : EndpointFamily h Y P) (e : b.L = a.L) : BoundaryPrism h Y P :=
  ⟨fun p => ⟨_, _, congrFun e p⟩, ⟨a.piecewiseSmooth, b.piecewiseSmooth⟩⟩

def unit (a : EndpointFamily h Y P) : BoundaryPrism h Y P := band a a rfl

def bare (a b : EndpointFamily .bare Y P) : BoundaryPrism .bare Y P :=
  band a b (funext fun p => (b.get p).phases_one.trans (a.get p).phases_one.symm)

def s (x : BoundaryPrism h Y P) : EndpointFamily .bare Y P := x.src.forget

def t (x : BoundaryPrism h Y P) : EndpointFamily .bare Y P := x.tgt.forget

def phase (x : BoundaryPrism h Y P) (p : P) := (x.get p).phase

def rev (x : BoundaryPrism h Y P) : BoundaryPrism h Y P := ⟨_, x.piecewiseSmooth.rev⟩

def forget (x : BoundaryPrism h Y P) : BoundaryPrism .bare Y P := ⟨_, x.piecewiseSmooth.forget⟩

def pull (x : BoundaryPrism h Y P) (r : Q ⟶ P) : BoundaryPrism h Y Q :=
  ⟨_, x.piecewiseSmooth.reindex (Topology.Prism.piecewiseLinear r)⟩

def stationary (P : Topology.Prism) (e : Cylinder.Boundary h Y) : BoundaryPrism h Y P :=
  ⟨_, .const e⟩

theorem ext {x y : BoundaryPrism h Y P} (e : ∀ p, x.get p = y.get p) : x = y := by
  cases x; cases y; cases funext e; rfl

theorem bare_ext {x y : BoundaryPrism .bare Y P} (es : x.s = y.s) (et : x.t = y.t) : x = y :=
  ext fun p => Boundary.bare_ext (congrArg (fun a => EndpointFamily.p a p) es)
    (congrArg (fun a => EndpointFamily.p a p) et)

end BoundaryPrism

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

variable {E V E' V' : Type*}

def ComposableAlong (s t : E → V) (a : V) : List E → V → Prop
  | [], b => a = b
  | x::l, b => a = s x ∧ ComposableAlong s t (t x) l b

namespace ComposableAlong
variable {s t : E → V} {s' t' : E' → V'} {a b c : V} {x : E} {l l' : List E}

theorem nil (a : V) : ComposableAlong s t a [] a := rfl

theorem singleton (x : E) : ComposableAlong s t (s x) [x] (t x) := ⟨rfl, rfl⟩

theorem append_iff :
    ComposableAlong s t a (l ++ l') b ↔ ∃ c, ComposableAlong s t a l c ∧
      ComposableAlong s t c l' b := by
  induction l generalizing a with
  | nil => simp [ComposableAlong]
  | cons x l ih => simp only [List.cons_append, ComposableAlong, ih, and_assoc, exists_and_left]

theorem append (h : ComposableAlong s t a l b) (h' : ComposableAlong s t b l' c) :
    ComposableAlong s t a (l ++ l') c :=
  append_iff.mpr ⟨_, h, h'⟩

theorem left_unique (h : ComposableAlong s t a l b) (h' : ComposableAlong s t c l b) : a = c := by
  cases l
  · exact Eq.trans h (Eq.symm h')
  · exact h.1.trans h'.1.symm

theorem reverse (h : ComposableAlong s t a l b) : ComposableAlong t s b l.reverse a := by
  induction l generalizing a with
  | nil => exact Eq.symm h
  | cons x l ih =>
    rcases h with ⟨rfl, hl⟩
    rw [List.reverse_cons]
    exact (ih hl).append (singleton _)

theorem right_unique (h : ComposableAlong s t a l b) (h' : ComposableAlong s t a l c) : b = c :=
  h.reverse.left_unique h'.reverse

theorem extendedDecorationMap (h : ComposableAlong s t a l b) (v : V → V') (e : E → List E')
    (he : ∀ x ∈ l, ComposableAlong s' t' (v (s x)) (e x) (v (t x))) :
    ComposableAlong s' t' (v a) (l.flatMap e) (v b) := by
  induction l generalizing a with
  | nil => exact congrArg v h
  | cons x l ih =>
    rcases h with ⟨rfl, hl⟩
    simp only [List.mem_cons, forall_eq_or_imp] at he
    exact he.1.append (ih hl he.2)

theorem extendedDecoration_singleton (l : List E) (e : E → E') :
    l.flatMap (fun x => [e x]) = l.map e := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem map (h : ComposableAlong s t a l b) (v : V → V') (e : E → E')
    (hs : ∀ x ∈ l, s' (e x) = v (s x)) (ht : ∀ x ∈ l, t' (e x) = v (t x)) :
    ComposableAlong s' t' (v a) (l.map e) (v b) := by
  simpa only [extendedDecoration_singleton] using h.extendedDecorationMap (s' := s') (t' := t') v
    (fun x => [e x])
    (fun x hx => ⟨(hs x hx).symm, ht x hx⟩)

theorem map_iff (s t : E → V) (e : E' → E) (m : List E') :
    ComposableAlong s t a (m.map e) b ↔ ComposableAlong (s ∘ e) (t ∘ e) a m b := by
  induction m generalizing a with
  | nil => rfl
  | cons x m ih => simp only [List.map_cons, ComposableAlong, ih, Function.comp_apply]

end ComposableAlong

end

end OAI.Geometry.Skein.Cylinder

/-! Horizontal place action. -/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open _root_.CategoryTheory
variable {h : PhaseMode} {X Y Z : Manifold.Collars.OrientedManifold 2}

/-- Horizontal transport of arbitrary fields, with off-image default z. -/
def extendAlong {n : ℕ} {A B : Manifold.Collars.OrientedManifold n} {α : Type}
    (f : Manifold.Collars.OrientedEmbedding A B) (z : α)
    (a : A.X → α) : B.X → α := (DisjointPlacements.single f).spread z (fun _ => a)

section
variable {α β γ : Type} {n : ℕ} {A B C : Manifold.Collars.OrientedManifold n}
  {f : Manifold.Collars.OrientedEmbedding A B} {y : B.X}

theorem extendAlong_on (f : Manifold.Collars.OrientedEmbedding A B) (z : α) (a : A.X → α)
    (x : A.X) :
    extendAlong f z a (f.f x) = a x :=
  (DisjointPlacements.single f).spread_read z (fun _ => a) () x

theorem extendAlong_off (hy : y ∉ range f.f) (z : α) (a : A.X → α) :
    extendAlong f z a y = z :=
  DisjointPlacements.spread_off (m := DisjointPlacements.single f)
    (by rintro H; obtain ⟨_, h⟩ := mem_iUnion.mp H; exact hy h) z _

theorem extendAlong_refl (z : α) (a : A.X → α) : extendAlong (.refl A) z a = a :=
  funext fun _ => extendAlong_on ..

theorem extendAlong_seq (f : Manifold.Collars.OrientedEmbedding A B)
    (g : Manifold.Collars.OrientedEmbedding B C) (z : α) (a : A.X → α) :
    extendAlong (f.comp g) z a = extendAlong g z (extendAlong f z a) := by
  funext y
  by_cases hy : y ∈ range (f.comp g).f
  · rcases hy with ⟨x, rfl⟩
    rw [extendAlong_on, show (f.comp g).f x = g.f (f.f x) from rfl, extendAlong_on, extendAlong_on]
  rw [extendAlong_off hy]
  by_cases hg : y ∈ range g.f
  · rcases hg with ⟨b, rfl⟩
    have hb : b ∉ range f.f := by rintro ⟨x, rfl⟩; exact hy ⟨x, rfl⟩
    rw [extendAlong_on, extendAlong_off hb]
  rw [extendAlong_off hg]

theorem extendAlong_map₂ (f : Manifold.Collars.OrientedEmbedding A B) (z : α) (w : β)
    (m : α → β → γ) (a : A.X → α) (b : A.X → β) :
    extendAlong f (m z w) (fun x => m (a x) (b x)) =
      fun y => m (extendAlong f z a y) (extendAlong f w b y) := by
  funext y
  by_cases h : y ∈ range f.f
  · rcases h with ⟨x, rfl⟩; rw [extendAlong_on, extendAlong_on, extendAlong_on]
  · rw [extendAlong_off h, extendAlong_off h, extendAlong_off h]

theorem extendAlong_const (f : Manifold.Collars.OrientedEmbedding A B) (z : α) :
    extendAlong f z (fun _ => z) = (fun _ => z) := by
  funext y
  by_cases h : y ∈ range f.f
  · rcases h with ⟨x, rfl⟩; rw [extendAlong_on]
  · rw [extendAlong_off h]

end

def pushConfig (f : Manifold.Collars.OrientedEmbedding X Y) (p : Configuration X) :
    Configuration Y :=
  (DisjointPlacements.single f).conf fun _ => p

theorem pushConfig_read (f : Manifold.Collars.OrientedEmbedding X Y) (p : Configuration X) :
    pullFrame X.toOpenManifold f.f (pushConfig f p).w = p.w :=
  ((DisjointPlacements.single f).sets (fun _ => p)).read ()

theorem pushConfig_off {f : Manifold.Collars.OrientedEmbedding X Y} {y : Y.X} (hy : y ∉ range f.f)
    (p : Configuration X) :
    (pushConfig f p).w y = 0 :=
  ((DisjointPlacements.single f).sets (fun _ => p)).off
    (by rintro H; obtain ⟨_, h⟩ := mem_iUnion.mp H; exact hy h)

theorem pushConfig_refl (p : Configuration X) : pushConfig (.refl X) p = p :=
  spot_ext ((pullFrame_id _).symm.trans (pushConfig_read (.refl X) p))

theorem pushConfig_seq (f : Manifold.Collars.OrientedEmbedding X Y)
    (g : Manifold.Collars.OrientedEmbedding Y Z) (p : Configuration X) :
    pushConfig (f.comp g) p = pushConfig g (pushConfig f p) := by
  refine spot_ext (funext fun z => ?_)
  by_cases h : z ∈ range g.f
  · rcases h with ⟨y, rfl⟩
    rw [← (place_here g y).cancel, pushConfig_read]
    by_cases h : y ∈ range f.f
    · rcases h with ⟨x, rfl⟩
      rw [← (place_here f x).cancel, pushConfig_read,
        (place_here f x).smoothAt.pullFrame_comp (place_here g _).smoothAt]
      exact congrFun (pushConfig_read (f.comp g) p) x
    · rw [pushConfig_off h]
      suffices _ = pullFrame Y.toOpenManifold g.f (B := Z.toOpenManifold) 0 y from this
      exact pullFrame_mono (pushConfig_off (by rintro ⟨x, hx⟩; exact h ⟨x, g.inj hx⟩) _)
  · rw [pushConfig_off h, pushConfig_off]
    rintro ⟨x, rfl⟩; exact h ⟨_, rfl⟩

def pushEndpoint (f : Manifold.Collars.OrientedEmbedding X Y) (d : Endpoint h X) : Endpoint h Y :=
  (DisjointPlacements.single f).markedPoint fun _ => d

theorem pushEndpoint_u (f : Manifold.Collars.OrientedEmbedding X Y) (d : Endpoint h X) :
    (pushEndpoint f d).phase = extendAlong f 1 d.phase := by
  cases h
  · rw [d.u_one, (pushEndpoint f d).u_one]
    exact (extendAlong_const ..).symm
  · rfl

theorem pushEndpoint_L (f : Manifold.Collars.OrientedEmbedding X Y) (d : Endpoint h X) :
    (pushEndpoint f d).phases = extendAlong f 1 d.phases :=
  ((DisjointPlacements.single f).markedPoint_eqs (fun _ => d)).2

theorem pushEndpoint_refl (d : Endpoint h X) : pushEndpoint (.refl X) d = d :=
  PhasedTangle.Boundary.ext (Field.ext (congrArg FramedPoints.w (pushConfig_refl _))
      ((pushEndpoint_u _ _).trans (extendAlong_refl ..)))
    ((pushEndpoint_L _ _).trans (extendAlong_refl ..))

theorem pushEndpoint_seq (f : Manifold.Collars.OrientedEmbedding X Y)
    (g : Manifold.Collars.OrientedEmbedding Y Z) (d : Endpoint h X) :
    pushEndpoint (f.comp g) d = pushEndpoint g (pushEndpoint f d) := by
  apply PhasedTangle.Boundary.ext
  · refine Field.ext (congrArg FramedPoints.w (pushConfig_seq ..)) ?_
    change (pushEndpoint _ _).phase = (pushEndpoint _ _).phase
    rw [pushEndpoint_u, pushEndpoint_u, pushEndpoint_u, extendAlong_seq]
  rw [pushEndpoint_L, pushEndpoint_L, pushEndpoint_L, extendAlong_seq]

def Boundary.push (e : Cylinder.Boundary h X) (f : Manifold.Collars.OrientedEmbedding X Y) :
    Cylinder.Boundary h Y :=
  ⟨pushEndpoint f e.src, pushEndpoint f e.tgt, by rw [pushEndpoint_L, pushEndpoint_L, e.same]⟩

theorem Boundary.phase_push (e : Cylinder.Boundary h X)
    (f : Manifold.Collars.OrientedEmbedding X Y) :
    (e.push f).phase = extendAlong f 1 e.phase := by
  change (pushEndpoint _ _).phase / (pushEndpoint _ _).phase = _
  rw [pushEndpoint_u, pushEndpoint_u]
  have h := (extendAlong_map₂ f 1 1 (· / ·) e.tgt.phase e.src.phase).symm
  rw [div_one] at h
  exact h

structure PlacementPrism (P : Topology.Prism) (X Y : Manifold.Collars.OrientedManifold 2) where
  atPt : P → Manifold.Collars.OrientedEmbedding X Y
  piecewiseSmooth : PlacementPiecewiseSmooth atPt

namespace PlacementPrism
variable {P Q : Topology.Prism}

def stationary (P : Topology.Prism) (f : Manifold.Collars.OrientedEmbedding X Y) :
    PlacementPrism P X Y :=
  ⟨_, .const f⟩

def pull (f : PlacementPrism P X Y) (r : Q ⟶ P) : PlacementPrism Q X Y :=
  ⟨_, f.piecewiseSmooth.reindex (Topology.Prism.piecewiseLinear r)⟩

def refl (P : Topology.Prism) (X : Manifold.Collars.OrientedManifold 2) := stationary P (.refl X)

def seq (f : PlacementPrism P X Y) (g : PlacementPrism P Y Z) : PlacementPrism P X Z :=
  ⟨_, f.piecewiseSmooth.thenP g.piecewiseSmooth⟩

theorem ext {f g : PlacementPrism P X Y} (e : ∀ p, (f.atPt p).f = (g.atPt p).f) : f = g := by
  cases f; cases g; congr
  exact funext fun p => Manifold.Collars.OrientedEmbedding.ext_fun (e p)

def endpointFamily (f : PlacementPrism P X Y) (a : EndpointFamily h X P) : EndpointFamily h Y P :=
  ⟨fun p => pushEndpoint (f.atPt p) (a.get p),
    DisjointPlacementsPiecewiseSmooth.markedPoint (f := fun p => DisjointPlacements.single
        (f.atPt p)) (fun _ => f.piecewiseSmooth)
      (d := fun p _ => a.get p) (fun _ => a.piecewiseSmooth)⟩

theorem endpointFamily_refl (a : EndpointFamily h X P) : (refl P X).endpointFamily a = a :=
  EndpointFamily.ext fun _ => pushEndpoint_refl _

theorem endpointFamily_seq (f : PlacementPrism P X Y) (g : PlacementPrism P Y Z)
    (a : EndpointFamily h X P) :
    (f.seq g).endpointFamily a = g.endpointFamily (f.endpointFamily a) :=
  EndpointFamily.ext fun _ => pushEndpoint_seq ..

def boundaryPrism (f : PlacementPrism P X Y) (a : BoundaryPrism h X P) : BoundaryPrism h Y P :=
  ⟨fun p => (a.get p).push (f.atPt p),
    ⟨(f.endpointFamily a.src).piecewiseSmooth, (f.endpointFamily a.tgt).piecewiseSmooth⟩⟩

theorem s_boundaryPrism (f : PlacementPrism P X Y) (a : BoundaryPrism h X P) :
    (f.boundaryPrism a).s = f.endpointFamily a.s := rfl

theorem t_boundaryPrism (f : PlacementPrism P X Y) (a : BoundaryPrism h X P) :
    (f.boundaryPrism a).t = f.endpointFamily a.t := rfl

theorem boundaryPrism_refl (a : BoundaryPrism h X P) : (refl P X).boundaryPrism a = a :=
  BoundaryPrism.ext fun _ => Cylinder.Boundary.ext (pushEndpoint_refl _) (pushEndpoint_refl _)

theorem boundaryPrism_seq (f : PlacementPrism P X Y) (g : PlacementPrism P Y Z)
    (a : BoundaryPrism h X P) :
    (f.seq g).boundaryPrism a = g.boundaryPrism (f.boundaryPrism a) :=
  BoundaryPrism.ext fun _ => Cylinder.Boundary.ext (pushEndpoint_seq ..) (pushEndpoint_seq ..)

end PlacementPrism

end

end OAI.Geometry.Skein.Cylinder
