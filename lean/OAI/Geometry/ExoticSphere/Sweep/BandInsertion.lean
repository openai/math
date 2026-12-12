import OAI.Geometry.ExoticSphere.TorusCollar.Compression
import OAI.Geometry.Skein.Cylinder.BasicOperations

/-!
Insertion of a natural family of even operators is independent of collar rescaling and commutes with
insertion in a disjoint band.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep.Sliding
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.CylinderMovie
  Skein.EnhancedSewing AnnularWords Sweep OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {s u : PhasedSite h}
  {R : PhasedCategories} {A : CylinderAlgebra h} {i : ℤ}

abbrev Band (Y : Manifold.Collars.OrientedManifold 2) := Y.cylinder.inside

abbrev BandSite {h} {Y : Manifold.Collars.OrientedManifold 2} (b : PhasedPoints h Y.cylinder.bd) :
    PhasedSite h := ⟨_, b⟩

abbrev BandWire (b : PhasedPoints h Y.cylinder.bd) := EnhancedSewing.PhasedTangle (BandSite b)

structure BandOperator (Y : Manifold.Collars.OrientedManifold 2) (h : PhaseMode)
    (R : PhasedCategories) (i : ℤ) where
  coefficient {b : PhasedPoints h Y.cylinder.bd} (z : BandWire b) : (R.C (BandSite b)).cohomHom z z
  graded {b : PhasedPoints h Y.cylinder.bd} (z : BandWire b) : Morita.Homogeneous (Morita.denominatorDegree i) (coefficient z)
  natural {b b' : PhasedPoints h Y.cylinder.bd} (z : BandWire b)
    (e : UnaryOp (BandSite b) (BandSite b')) (g : Manifold.Gluing.Band → Manifold.Gluing.Band)
    (f : e.embedding.f = Prod.map id g) :
    (R.one e).mapCohomology (coefficient z) = coefficient (e.obj z)

abbrev BandManifold (Y : Manifold.Collars.OrientedManifold 2) := (Sliding.Band Y).toOpenManifold

lemma unary_exists (e : Manifold.Collars.OrientedEmbedding s.piece.inside u.piece.inside)
    (z : EnhancedSewing.PhasedTangle s) (x : EnhancedSewing.PhasedTangle u)
    (r : gaugePull (Inner s.piece) e.f 1 (decoratedTangle x).field = (decoratedTangle z).field) :
    ∃ k : UnaryOp s u, k.embedding.f = e.f ∧ k.obj z = x :=
  let k := fromOne e z x (congrArg Field.frame r)
    ((div_one _).symm.trans (congrArg Field.phase r))
  ⟨k.val, rfl, k.property⟩

structure BandFactorization (Y : Manifold.Collars.OrientedManifold 2)
    (x : EnhancedSewing.PhasedTangle s) where
  boundaryLabels : PhasedPoints h Y.cylinder.bd
  bandWire : BandWire boundaryLabels
  insertion : UnaryOp (BandSite boundaryLabels) s
  insertion_eq : insertion.obj bandWire = x

variable {x y : EnhancedSewing.PhasedTangle s}

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

namespace BandFactorization

abbrev f (j : BandFactorization Y x) := j.insertion.embedding.f

lemma read (j : BandFactorization Y x) :
    gaugePull (BandManifold Y) j.f 1 (decoratedTangle x).field =
      (decoratedTangle j.bandWire).field := by
  rcases j with ⟨_, z, k, rfl⟩
  exact (phasedUnary k).pull_insert (fun _ => decoratedTangle z) ()

def inducedOperator (j : BandFactorization Y x) (r : BandOperator Y h R i) : (R.C s).cohomHom x x :=
  Morita.castEnd j.insertion_eq ((R.one j.insertion).mapCohomology (r.coefficient j.bandWire))

lemma graded (j : BandFactorization Y x) (r : BandOperator Y h R i) :
    Morita.Homogeneous (Morita.denominatorDegree i) (j.inducedOperator r) :=
  (Morita.castEnd j.insertion_eq).map_degree ((R.one j.insertion).mapCohomology.map_degree
      (r.graded _))

def push (j : BandFactorization Y x) (k : UnaryOp s u) : BandFactorization Y (k.obj x) :=
  ⟨j.boundaryLabels, j.bandWire, j.insertion.comp k, congrArg k.obj j.insertion_eq⟩

lemma inducedOperator_push (H : PhasedComparison R A) (r : BandOperator Y h R i)
    (j : BandFactorization Y x) (k : UnaryOp s u) :
    (j.push k).inducedOperator r = (R.one k).mapCohomology (j.inducedOperator r) := by
  rcases j with ⟨_, z, n, rfl⟩
  exact H.followed n k (r.coefficient z)

lemma nested (H : PhasedComparison R A) (r : BandOperator Y h R i) (j k : BandFactorization Y x)
    (g : Manifold.Gluing.Band → Manifold.Gluing.Band) (e : j.f = k.f ∘ Prod.map id g) :
    j.inducedOperator r = k.inducedOperator r := by
  let p : Manifold.Collars.OrientedEmbedding (Sliding.Band Y) (Sliding.Band Y) :=
    ⟨_, k.insertion.embedding.preservesOrientation.of_comp_left k.insertion.embedding.inj (e ▸ j.insertion.embedding.preservesOrientation),
        .of_comp (show Injective (k.f ∘ Prod.map id g) from e ▸ j.insertion.embedding.inj)⟩
  obtain ⟨w, hw, ow⟩ := unary_exists p j.bandWire k.bandWire (by
    rw [← k.read, ← j.read, e]
    exact funext fun z =>
      CollaredCut.CutCollar.pullField_comp (place_here p z).smoothAt (place_here k.insertion.embedding _).smoothAt _)
  change w.embedding.f = Prod.map id g at hw
  clear p
  rcases j with ⟨b, z, u, rfl⟩
  rcases k with ⟨b', z', u', key⟩
  change UnaryOp (BandSite b) (BandSite b') at w
  change w.obj z = z' at ow
  change w.embedding.f = Prod.map id g at hw
  change u.embedding.f = u'.embedding.f ∘ Prod.map id g at e
  subst z'
  have eq : u = w.comp u' :=
    phasedUnary_span (by rw [e, ← hw];rfl) z key.symm
  subst u
  change (R.one (w.comp u')).mapCohomology (r.coefficient z) = (R.one u').mapCohomology
    (r.coefficient (w.obj z))
  rw [H.followed, r.natural z w g hw]

end BandFactorization

lemma bounce_neg (Y : Manifold.Collars.OrientedManifold 2) :
    Manifold.Orientation.PreservesOrientation (Sliding.Band Y).orientation
      (Sliding.Band Y).orientation.neg (Prod.map id reverseBand) := by
  let p : SurfacePoints .lifted Y := 0
  rw [← Cylinder.labelOperations.bounce_map p p]
  exact (Cylinder.labelOperations.backtrack p p).embedding.preservesOrientation

lemma align [PreconnectedSpace Y.X] {N : Manifold.Collars.OrientedManifold 3}
    {f : (Sliding.Band Y).X → N.X}
    (r : (Sliding.Band Y).atlas.LocalDiffeo N.atlas f) (i : Injective f) :
    ∃ (e : Manifold.Collars.OrientedEmbedding (Sliding.Band Y) N) (g : Manifold.Gluing.Band →
        Manifold.Gluing.Band),
      Surjective g ∧ e.f = f ∘ Prod.map id g := by
  have : PreconnectedSpace Manifold.Gluing.Band := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have : PreconnectedSpace (Sliding.Band Y).X :=
    inferInstanceAs (PreconnectedSpace (Y.X × Manifold.Gluing.Band))
  rcases Manifold.Orientation.positive_either (Sliding.Band Y).orientation N.orientation r inferInstance with h|h
  · exact ⟨⟨_, h, i⟩, id, surjective_id, rfl⟩
  · have b : Involutive reverseBand := TorusCollar.reflectBand_reflectBand
    exact ⟨⟨_, (bounce_neg Y).comp h.negL,
      i.comp (injective_id.prodMap b.injective)⟩, reverseBand, b.surjective, rfl⟩

abbrev productFrame (p : SurfacePoints h Y) : Field (BandManifold Y) :=
  gaugePull _ Prod.fst 1 (boundaryOfBeads p).field

lemma straight_pen (p : SurfacePoints h Y) :
    (decoratedTangle (Cylinder.labelOperations.straight p)).field = productFrame p := by
  exact Field.ext (Cylinder.labelOperations.through p).1
    ((Cylinder.labelOperations.through p).2.trans (div_one _).symm)

def HasProductFrame (f : (Sliding.Band Y).X → s.piece.inside.X) (x : EnhancedSewing.PhasedTangle s)
    (p : SurfacePoints h Y) (t : Manifold.Gluing.Band) :
    Prop :=
  ∀ z, gaugePull (BandManifold Y) f 1 (decoratedTangle x).field (z, t) = productFrame p (z, t)

lemma HasProductFrame.foot {f : (Sliding.Band Y).X → s.piece.inside.X}
    (reg : (Sliding.Band Y).atlas.LocalDiffeo s.piece.inside.atlas f)
    (inj : Injective f)
    (e : Manifold.Collars.OrientedEmbedding (Sliding.Band Y) s.piece.inside)
    (g : Manifold.Gluing.Band → Manifold.Gluing.Band)
    (eq : e.f = f ∘ Prod.map id g)
    {p : SurfacePoints h Y} (read : ∀ t, HasProductFrame f x p (g t)) :
    gaugePull (BandManifold Y) e.f 1 (decoratedTangle x).field =
      (decoratedTangle (Cylinder.labelOperations.straight p)).field := by
  rw [straight_pen, eq]
  funext ⟨z, t⟩
  have d : LocalDiffeoAt (BandManifold Y) (BandManifold Y) (Prod.map id g) (z, t) :=
    SmoothStructure.cancel_left (reg _) inj (eq ▸ e.preservesOrientation.regular _)
  have k : LocalDiffeoAt (BandManifold Y) (Inner s.piece) f (z, g t) := reg _
  refine (CollaredCut.CutCollar.pullField_comp d.smoothAt k.smoothAt
      (decoratedTangle x).field).symm.trans ?_
  refine Eq.trans ?_ (CollaredCut.CutCollar.pullField_comp d.smoothAt smoothAt_fst
      (boundaryOfBeads p).field)
  exact gaugePull_mono (read _ z)

structure BoundaryCollar (Y : Manifold.Collars.OrientedManifold 2) (s : PhasedSite h) where
  f : (Sliding.Band Y).X → s.piece.inside.X
  reg : (Sliding.Band Y).atlas.LocalDiffeo s.piece.inside.atlas f
  inj : Injective f
  closed : IsClosed (f '' {a | a.2 ≤ 0})
  p : SurfacePoints h Y
  low (x : EnhancedSewing.PhasedTangle s) : ∃ d, ∀ t, t < d → HasProductFrame f x p t

namespace BoundaryCollar
variable [PreconnectedSpace Y.X] (c : BoundaryCollar Y s)

lemma bottom (a : Manifold.Gluing.Band) :
    ∃ (e : Manifold.Collars.OrientedEmbedding (Sliding.Band Y) s.piece.inside)
      (g : Manifold.Gluing.Band → Manifold.Gluing.Band),
      e.f = c.f ∘ Prod.map id g ∧ range g = Iio a := by
  obtain ⟨p, h1, h2⟩ :=
    Manifold.Collars.IncreasingDiffeo.through (by norm_num : (-1 : ℝ) < 1) a.prop.1
  have bd (x : Manifold.Gluing.Band) : p x.val ∈ Ioo (-1) a.val := (p.maps_Ioo h1 h2 _).mpr x.prop
  let f (x : Manifold.Gluing.Band) : Manifold.Gluing.Band := ⟨p x.val, (bd x).1, (bd x).2.trans a.prop.2⟩
  have r : openBand.atlas.LocalDiffeo openBand.atlas f :=
    (Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective (Manifold.Orientation.positive_band_val.comp p.positive)).regular
  have i : Injective f := fun _ _ e => Subtype.ext (p.inj (congrArg Subtype.val e))
  obtain ⟨e, g, j, m⟩ := align
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod Y.atlas.id_local r) c.reg)
    (c.inj.comp (injective_id.prodMap i))
  refine ⟨e, f ∘ g, m, ?_⟩
  rw [range_comp, j.range_eq, image_univ]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩; exact (bd x).2
  · intro y hy
    have k := p.right y.val
    exact ⟨⟨p.symm y.val, (p.maps_Ioo h1 h2 _).mp (by rw [k];exact ⟨y.prop.1, hy⟩)⟩, Subtype.ext k⟩

def NearBoundary (j : BandFactorization Y x) : Prop :=
  ∃ (g : Manifold.Gluing.Band → Manifold.Gluing.Band), j.f = c.f ∘ Prod.map id g ∧ ∃ a,
    Iio a ⊆ range g

lemma nearBoundary_bounded (x : EnhancedSewing.PhasedTangle s) (d : Manifold.Gluing.Band) :
    ∃ (j : BandFactorization Y x), c.NearBoundary j ∧
    ∃ (g : Manifold.Gluing.Band → Manifold.Gluing.Band), j.f = c.f ∘ Prod.map id g ∧ ∀ t,
      g t < d := by
  obtain ⟨a, r⟩ := c.low x
  obtain ⟨e, g, m, v⟩ := c.bottom (min a d)
  have l (t) : g t < min a d := v.subset (mem_range_self t)
  obtain ⟨k, mk, ok⟩ := unary_exists e (Cylinder.labelOperations.straight c.p) x
    (HasProductFrame.foot c.reg c.inj e g m (fun t => r _ (lt_min_iff.mp (l t)).1))
  exact ⟨⟨_, _, k, ok⟩, ⟨g, mk.trans m, _, v.symm.subset⟩,
    g, mk.trans m, fun t => (lt_min_iff.mp (l t)).2⟩

omit [PreconnectedSpace Y.X] in
private lemma inducedOperator_independent (H : PhasedComparison R A) (r : BandOperator Y h R i)
    (j k : BandFactorization Y x)
    (g g' : Manifold.Gluing.Band → Manifold.Gluing.Band)
    (m : j.f = c.f ∘ Prod.map id g)
    (m' : k.f = c.f ∘ Prod.map id g')
    (lt : ∀ t, g t ∈ range g') :
    j.inducedOperator r = k.inducedOperator r := by
  choose p hp using lt
  apply BandFactorization.nested H r j k p
  rw [m, m', ← show g' ∘ p = g from funext hp]
  rfl

def boundaryOperator (r : BandOperator Y h R i) (x : EnhancedSewing.PhasedTangle s) :
    (R.C s).cohomHom x x :=
  (c.nearBoundary_bounded x 0).choose.inducedOperator r

lemma graded (r : BandOperator Y h R i) (x : EnhancedSewing.PhasedTangle s) :
    Morita.Homogeneous (Morita.denominatorDegree i) (c.boundaryOperator r x) :=
      BandFactorization.graded _ _

lemma boundaryOperator_eq (H : PhasedComparison R A) (r : BandOperator Y h R i)
    (j : BandFactorization Y x) (b : c.NearBoundary j) :
    c.boundaryOperator r x = j.inducedOperator r := by
  obtain ⟨g, m, d, v⟩ := b
  obtain ⟨g', m', d', v'⟩ := (c.nearBoundary_bounded x 0).choose_spec.1
  obtain ⟨k, -, f, hf, l⟩ := c.nearBoundary_bounded x (min d d')
  exact (c.inducedOperator_independent H r k _ f g' hf m'
    (fun t => v' (lt_min_iff.mp (l t)).2)).symm.trans
      (c.inducedOperator_independent H r k _ f g hf m (fun t => v (lt_min_iff.mp (l t)).1))

end BoundaryCollar

open scoped _root_.Manifold ContDiff

abbrev SelfEmbedding (s : PhasedSite h) :=
  Manifold.Collars.OrientedEmbedding s.piece.inside s.piece.inside

structure CollarRescaling (c : BoundaryCollar Y s) (d : Manifold.Gluing.Band)
    (e : SelfEmbedding s) where
  g : Manifold.Gluing.Band → Manifold.Gluing.Band
  reg : openBand.atlas.LocalDiffeo openBand.atlas g
  mono : StrictMono g
  fixed (x : Manifold.Gluing.Band) : d ≤ x → g x = x
  inside : e.f ∘ c.f = c.f ∘ Prod.map id g
  outside : EqOn e.f id (range c.f)ᶜ

lemma collarRescaling (c : BoundaryCollar Y s) {a d : Manifold.Gluing.Band} (cl : d ≤ 0)
    (lt : a < d) :
    ∃ (e : ℝ → SelfEmbedding s) (h : ∀ t, CollarRescaling c d (e t)),
      PlacesFamilyOn Skein.FramedFamily.R unitIntervalSet e ∧
      (e 0).f = id ∧ (∀ z, a < (h 1).g z) := by
  obtain ⟨g, r, m, smooth, start, gap, fix⟩ := TorusCollar.collarRange lt
  let v (t) : (BandManifold Y).X → (BandManifold Y).X := Prod.map id (g t)
  let f t := Manifold.Collars.ExtendByIdentity.extend c.f (v t)
  have ini : f 0 = id := by
    funext y
    by_cases h : y ∈ range c.f
    · obtain ⟨z, rfl⟩ := h
      unfold f v; rw [start, Manifold.Collars.ExtendByIdentity.inside c.inj]; rfl
    exact Manifold.Collars.ExtendByIdentity.outside y h
  have fixed t : EqOn (v t) id {z | z.2 ≤ 0}ᶜ :=
    fun z (h : ¬ z.2 ≤ 0) => Prod.ext rfl (fix _ _ (cl.trans (not_le.mp h).le))
  have reg t : s.piece.inside.atlas.LocalDiffeo s.piece.inside.atlas (f t) :=
    Manifold.Collars.ExtendByIdentity.regular c.reg c.inj c.closed
      (SmoothStructure.LocalDiffeo.prod Y.atlas.id_local (r t)) (fixed t)
  have sm : (R.prod (Inner s.piece)).atlas.SmoothMap (Inner s.piece).atlas (uncurry f) :=
    Manifold.Collars.ExtendByIdentity.family c.reg c.inj _ c.closed
      (contMDiff_snd.fst.prodMk (smooth.comp (contMDiff_fst.prodMk contMDiff_snd.snd)))
      fixed
  have : PreconnectedSpace R.X := inferInstanceAs (PreconnectedSpace ℝ)
  have pos t :
      Manifold.Orientation.PreservesOrientation s.piece.inside.orientation
        s.piece.inside.orientation (f t) :=
    Manifold.Orientation.PreservesOrientation.along (P := R) f isPreconnected_univ (fun _ _ _ => sm _)
      (fun p _ => reg p) (mem_univ (0 : ℝ)) (mem_univ t)
      (by rw [ini]; exact .identity _)
  exact ⟨fun t => ⟨_, pos t, Manifold.Collars.ExtendByIdentity.inj c.inj
        (injective_id.prodMap (m t).injective)⟩,
    fun t => ⟨_, r t, m t, fix t, funext (Manifold.Collars.ExtendByIdentity.inside c.inj _), fun _ => Manifold.Collars.ExtendByIdentity.outside _⟩,
    fun _ _ => (smoothAt_of_global sm _).smoothGermWithin,
    ini, gap⟩

namespace CollarRescaling
variable {c : BoundaryCollar Y s} {d : Manifold.Gluing.Band} {e : SelfEmbedding s}
  {p : SurfacePoints h Y}

/-- Self-read for any through wire on a big enough interval. -/
lemma self (w : CollarRescaling c d e) (cl : d ≤ 0) {d' : Manifold.Gluing.Band} (lt : d < d')
    (r : ∀ t, t < d' → HasProductFrame c.f x p t) :
    gaugePull (Inner s.piece) e.f 1 (decoratedTangle x).field = (decoratedTangle x).field := by
  funext y
  by_cases h : y ∈ range c.f
  · obtain ⟨⟨z, t⟩, rfl⟩ := h
    have k : LocalDiffeoAt (BandManifold Y) (Inner s.piece) c.f (z, t) := c.reg _
    by_cases l : t < d'
    · have l' : w.g t < d' := (w.mono l).trans_le (w.fixed _ lt.le).le
      apply (gaugePull_cancel (g := 1) k.bij.2).mp
      rw [CollaredCut.CutCollar.pullField_comp k.smoothAt (place_here e _).smoothAt, w.inside,
          r t l]
      have g : LocalDiffeoAt (BandManifold Y) (BandManifold Y) (Prod.map id w.g) (z, t) :=
        localDiffeoAt_id.prod (w.reg t)
      have k' : LocalDiffeoAt (BandManifold Y) (Inner s.piece) c.f (z, w.g t) := c.reg _
      refine (CollaredCut.CutCollar.pullField_comp g.smoothAt k'.smoothAt _).symm.trans ?_
      refine Eq.trans ?_ (CollaredCut.CutCollar.pullField_comp g.smoothAt smoothAt_fst
          (boundaryOfBeads p).field)
      exact gaugePull_mono (r _ l' z)
    have g : e.f =ᶠ[𝓝 (c.f (z, t))] id := by
      apply k.lift
      have td : d < t := lt.trans_le (not_lt.mp l)
      filter_upwards [continuous_snd.continuousAt (lt_mem_nhds td)] with y hy
      exact (congrFun w.inside y).trans (congrArg c.f
        (Prod.ext rfl (w.fixed _ (le_of_lt hy))))
    rw [gaugePull_germ _ g (g' := 1) rfl, gaugePull_id]
  · have g : e.f =ᶠ[𝓝 y] id := by
      filter_upwards [c.closed.isOpen_compl.mem_nhds
        (fun k => h (image_subset_range _ _ k))] with z hz
      by_cases i : z ∈ range c.f
      · obtain ⟨z, rfl⟩ := i
        have nd : ¬ z.2 ≤ 0 := fun l => hz ⟨_, l, rfl⟩
        exact (congrFun w.inside z).trans (congrArg c.f
          (Prod.ext rfl (w.fixed _ (cl.trans (not_le.mp nd).le))))
      exact w.outside i
    rw [gaugePull_germ _ g (g' := 1) rfl, gaugePull_id]

lemma gap (w : CollarRescaling c d e) {a : Manifold.Gluing.Band} (h : ∀ t, a < w.g t)
    (y : (BandManifold Y).X) (l : y.2 ≤ a) :
    c.f y ∉ range e.f := by
  rintro ⟨z, hz⟩
  by_cases b : z ∈ range c.f
  · obtain ⟨z, rfl⟩ := b
    have eq := c.inj (hz.symm.trans (congrFun w.inside z))
    subst y
    exact (h z.2).not_ge l
  exact b ⟨y, hz.symm.trans (w.outside b)⟩

variable {d' : Manifold.Gluing.Band}

lemma stays {u : UnaryOp s s} (w : CollarRescaling c d u.embedding)
    (cl : d ≤ 0) (lt : d < d')
    (r : ∀ t, t < d' → HasProductFrame c.f x p t)
    (s' : ∀ t, t < d' → HasProductFrame c.f y p t)
    (hx : u.obj x = x) : u.obj y = y := by
  apply (basedTangleEquiv _).injective
  apply DecoratedTangle.ext
  change (decoratedTangle (u.obj y)).field = (decoratedTangle y).field
  funext z
  by_cases h : z ∈ range u.embedding.f
  · obtain ⟨z, rfl⟩ := h
    apply (gaugePull_cancel (g := 1) (place_here u.embedding z).bij.2).mp
    exact congrFun (((phasedUnary u).pull_insert (fun _ => decoratedTangle y) ()).trans
        (w.self cl lt s').symm) z
  have k : (decoratedTangle (u.obj y)).field z = (decoratedTangle (u.obj x)).field z :=
    Fiber.ext (u.underlying.outside _ _ h) (u.out _ _ h)
  rw [k, hx]
  by_cases v : z ∈ range c.f
  · obtain ⟨⟨z, t⟩, rfl⟩ := v
    by_cases l : t < d'
    · have reg : LocalDiffeoAt (BandManifold Y) (Inner s.piece) c.f (z, t) := c.reg _
      exact (gaugePull_cancel (g := 1) reg.bij.2).mp ((r _ l z).trans (s' _ l z).symm)
    exact (h ⟨_, (congrFun w.inside (z, t)).trans
      (congrArg c.f (Prod.ext rfl (w.fixed _ (lt.le.trans (not_lt.mp l)))) )⟩).elim
  exact (h ⟨z, w.outside v⟩).elim

lemma selfEmbedding (w : CollarRescaling c d e) (cl : d ≤ 0) (lt : d < d')
    (r : ∀ t, t < d' → HasProductFrame c.f x p t) :
    ∃ u : UnaryOp s s, u.embedding = e ∧ u.obj x = x :=
  let eq := w.self cl lt r
  let u :=
    fromOne e x x (congrArg Field.frame eq) ((div_one _).symm.trans (congrArg Field.phase eq))
  ⟨u.val, rfl, u.property⟩

end CollarRescaling

private lemma fixed (H : PhasedComparison R A) (u : ℝ → UnaryOp s s)
    (start : u 0 = .self _)
    (sm : PlacesFamilyOn Skein.FramedFamily.R unitIntervalSet (fun t => (u t).embedding))
    (ox : ∀ t, (u t).obj x = x)
    (oy : ∀ t, (u t).obj y = y)
    (f : (R.C s).cohomHom x y) :
    castHom (ox 1) (oy 1) ((R.one (u 1)).mapCohomology f) = f := by
  let q : OperationPath (phasedUnary (.self s)) (phasedUnary (u 1)) :=
    ⟨fun t => phasedUnary (u t), congrArg phasedUnary start, rfl, by
      refine InsertionSmooth.familyOn (fun _ => sm) (fun _ _ => decoratedTangle x)
        (fun _ => .const _) ?_
      change DecoratedTangleFamilyOn Skein.FramedFamily.R _ (fun t => decoratedTangle ((u t).obj x))
      simp_rw [ox]
      exact .const _⟩
  exact (H.stationary q (ox 1) (oy 1)
    (fun t _ => congrArg decoratedTangle (ox t)) (fun t _ => congrArg decoratedTangle (oy t)) f).trans (H.self f)

variable {t : PhasedSite h}

private lemma commute_insertions (H : PhasedComparison R A) (f : UnaryOp s u) (g : UnaryOp t u)
    {x x' : EnhancedSewing.PhasedTangle s} {y y' : EnhancedSewing.PhasedTangle t}
    (e : f.obj x = g.obj y')
    (a : (R.C s).cohomHom x x') (b : (R.C t).cohomHom y y') :
    H.toLocal (castHom e rfl ((R.one f).mapCohomology (i := x) a) ⋄ (R.one g).mapCohomology b) =
      castHom (congrArg decoratedTangle e) rfl (A.send (phasedUnary f) (x := decoratedTangle x)
          (H.toLocal a)) ⋄ A.send (phasedUnary g) (x := decoratedTangle y) (y := decoratedTangle y')
        (H.toLocal b) := by
  have k {x y z : EnhancedSewing.PhasedTangle u} (e : x = y) (r : (R.C u).cohomHom x z) :
      H.toLocal (castHom e rfl r) = castHom (congrArg decoratedTangle e) rfl (H.toLocal r) := by cases e; rfl
  rw [H.mul, k, H.send, H.send]
  rfl

lemma exchange (H : PhasedComparison R A) (d : BinaryOp s t u)
    {x x' : EnhancedSewing.PhasedTangle s} {y y' : EnhancedSewing.PhasedTangle t}
    {a : (R.C s).cohomHom x x'} {e} (ha : Morita.Homogeneous e a) (ev : Even e.1)
    (f : (R.C t).cohomHom y y') :
    (R.one (d.slotL y')).mapCohomology a ⋄ (R.one (d.slotR x)).mapCohomology f =
      (R.one (d.slotR x')).mapCohomology f ⋄ (R.one (d.slotL y)).mapCohomology a := by
  induction f using ((R.C t).homComplex y y').coh.cx.toGrading.induction with
  | A _ _ g k =>
    rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, g, k]
  | H l f k =>
    have p : Morita.Homogeneous l (H.toLocal f) := H.toLocal.map_degree k
    have z := A.exchange (phasedBinary d)
      (p := decoratedTangle x) (q := decoratedTangle x') (u := decoratedTangle y) (v := decoratedTangle y') (H.toLocal.map_degree ha) p
    rw [TorusCollar.cross_eq ev, one_smul] at z
    apply (H.bij (d.obj x y) (d.obj x' y')).injective
    exact (commute_insertions H (d.slotL y') (d.slotR x) (x := x) (y' := y') rfl a f).trans
      (z.trans (commute_insertions H (d.slotR x') (d.slotL y) (x := y) (y' := x') rfl f a).symm)

private lemma shift {I : Type} {C : Morita.IndexedCategory I} {x y u v : I} (e : u = x) (g : v = y)
    {f : C.cohomHom x y} {w : C.cohomHom u v}
    (m : castHom e g w = f)
    {a : C.cohomHom u u} {b : C.cohomHom v v}
    (k : b ⋄ w = w ⋄ a) :
    Morita.castEnd g b ⋄ f = f ⋄ Morita.castEnd e a := by
  cases e; cases g; cases m; exact k

lemma BoundaryCollar.comm [PreconnectedSpace Y.X] (c : BoundaryCollar Y s)
    (H : PhasedComparison R A) (r : BandOperator Y h R i) (f : (R.C s).cohomHom x y) :
    c.boundaryOperator r y ⋄ f = f ⋄ c.boundaryOperator r x := by
  obtain ⟨l, rx'⟩ := c.low x
  obtain ⟨l', ry'⟩ := c.low y
  have rx := fun t (h : t < min l l') => rx' t (lt_min_iff.mp h).1
  have ry := fun t (h : t < min l l') => ry' t (lt_min_iff.mp h).2
  obtain ⟨d, hd⟩ := exists_lt (min 0 (min l l'))
  have lt := (lt_min_iff.mp hd).2
  have cl := (lt_min_iff.mp hd).1.le
  obtain ⟨a, ha⟩ := exists_lt d
  obtain ⟨e, w, sm, start, gap⟩ := collarRescaling c cl ha
  obtain ⟨k, g, kg, hg⟩ := c.bottom a
  have low (t) : g t < a := hg.subset (mem_range_self t)
  have dis : Disjoint (range k.f) (range (e 1).f) := by
    rw [kg]
    exact Set.disjoint_left.mpr (by
      rintro _ ⟨z, rfl⟩
      exact (w 1).gap gap _ (low z.2).le)

  let z := Cylinder.labelOperations.straight c.p
  have read := HasProductFrame.foot c.reg c.inj k g kg
    (fun t => rx _ ((low t).trans (ha.trans lt)))
  have self := (w 1).self cl lt rx
  let D := fromTwo (s := Cylinder.labelOperations.atQ c.p c.p) (t := s) (u := s) ⟨k, e 1, dis⟩ z x x
    (congrArg Field.frame read) (congrArg Field.frame self)
    ((div_one _).symm.trans (congrArg Field.phase read)) ((div_one _).symm.trans (congrArg Field.phase self))
  choose u hu ox using fun t => (w t).selfEmbedding cl lt rx
  have oy t : (u t).obj y = y :=
    CollarRescaling.stays (show CollarRescaling c d (u t).embedding from (hu t).symm ▸ w t) cl lt rx ry (ox t)
  have E0 : u 0 = .self _ :=
    phasedUnary_span ((congrArg Manifold.Collars.OrientedEmbedding.f (hu 0)).trans start) x (ox 0)
  have E1 : u 1 = D.val.slotR z :=
    phasedUnary_span (congrArg Manifold.Collars.OrientedEmbedding.f (hu 1)) x ((ox 1).trans D.property.symm)
  have m :
      ∃ (vx : (u 1).obj x = x) (vy : (u 1).obj y = y),
        ∀ f : (R.C s).cohomHom x y, castHom vx vy ((R.one (u 1)).mapCohomology f) = f :=
    ⟨ox 1, oy 1, fixed H u E0 (by simpa only [hu] using sm) ox oy⟩
  rw [E1] at m
  obtain ⟨vx, vy, zz⟩ := m
  rw [c.boundaryOperator_eq H r ⟨_, z, D.val.slotL y, vy⟩ ⟨g, kg, _, hg.symm.subset⟩,
    c.boundaryOperator_eq H r ⟨_, z, D.val.slotL x, vx⟩ ⟨g, kg, _, hg.symm.subset⟩]
  exact shift vx vy (zz f) (exchange H D.val (r.graded z) (TorusCollar.even i) f)

end Sweep.Sliding

end

end OAI.Geometry.ExoticSphere
