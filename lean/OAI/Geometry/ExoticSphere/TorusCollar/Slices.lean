import OAI.Geometry.ExoticSphere.Sweep.ProductSlices
import OAI.Geometry.Skein.CollaredCut.Restriction
import OAI.Geometry.Skein.EnhancedSewing.Comparison
import OAI.Geometry.Skein.EnhancedSewing.PhaseErasure
import OAI.Geometry.Skein.SweepTrace

/-!
A product slice of a marked tangle defines sweep modes independent of reparametrization within the
collar.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace TorusCollar
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.CylinderMovie
  Skein.EnhancedSewing AnnularWords Sweep OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {s t : PhasedSite .lifted} {x : EnhancedSewing.PhasedTangle s}
variable {R : PhasedCategories} {A : CylinderAlgebra .lifted}
variable {M : Models} {b : CylinderOps} {T : SweepSystem R b M}

local instance sep (M : Models) : T2Space M.torus.X :=
  inferInstanceAs (T2Space (Circle × Circle))

abbrev torusBand (M : Models) := Inner M.torus.cylinder

abbrev productMarking (p : MarkedTorus M) : Field (torusBand M) :=
  gaugePull _ Prod.fst 1 (boundaryOfBeads p).field

structure UnitSlice (M : Models) (b : CylinderOps) (x : EnhancedSewing.PhasedTangle s) where
  p : MarkedTorus M
  placement : UnaryOp (b.atQ p p) s
  image_eq : placement.obj (b.unit p) = x

lemma productMarking_unit (b : CylinderOps) (p : MarkedTorus M) :
    (decoratedTangle (b.unit p)).field = productMarking p := by
  rw [Slice.unit_straight]
  exact Field.ext (b.through p).1 ((b.through p).2.trans (div_one _).symm)

namespace UnitSlice

abbrev f (h : UnitSlice M b x) := h.placement.embedding.f

def mode (h : UnitSlice M b x) (T : SweepSystem R b M) (i : ℤ) : (R.C s).cohomHom x x :=
  Morita.castEnd h.image_eq ((R.one h.placement).mapCohomology (T.mode h.p i))

lemma gr (h : UnitSlice M b x) (T : SweepSystem R b M) (i : ℤ) :
    Morita.Homogeneous (Morita.denominatorDegree i) (h.mode T i) :=
  (Morita.castEnd h.image_eq).map_degree ((R.one h.placement).mapCohomology.map_degree (T.gr _ i))

lemma read (h : UnitSlice M b x) :
    gaugePull (torusBand M) h.f 1 (decoratedTangle x).field = productMarking h.p := by
  rcases h with ⟨p, k, rfl⟩
  exact ((phasedUnary k).pull_insert (fun _ => decoratedTangle (b.unit p)) ()).trans
    (productMarking_unit b p)

def ofSlice {e : Sweep.TorusCollar M s} (a : Slice b e x) : UnitSlice M b x :=
  ⟨a.p, a.placement, a.image_unit⟩

lemma ofSlice_f {e : Sweep.TorusCollar M s} (a : Slice b e x) :
    (ofSlice a).f = e.f :=
  congrArg Manifold.Collars.OrientedEmbedding.f a.site

lemma ofSlice_operator {e : Sweep.TorusCollar M s} (a : Slice b e x) (T : SweepSystem R b M)
    (i : ℤ) :
    (ofSlice a).mode T i = a.operator T i := by
  rcases a with ⟨p, k, _, rfl⟩
  rfl

lemma unique (a h : UnitSlice M b x) (e : a.f = h.f) : a = h :=
  congrArg ofSlice (Slice.unique
    ⟨a.p, a.placement, Manifold.Collars.OrientedEmbedding.ext_fun e, a.image_eq⟩
    ⟨h.p, h.placement, rfl, h.image_eq⟩)

def ofProductFrame (b : CylinderOps) {e : Sweep.TorusCollar M s} {p : MarkedTorus M}
    (read : gaugePull (torusBand M) e.f 1 (decoratedTangle x).field = productMarking p) :
      UnitSlice M b x :=
  ofSlice ((show Slice.ProductSlice e x p from
    ⟨congrArg Field.frame read, div_left_inj.mp (congrArg Field.phase read)⟩).slice b)

def cast (h : UnitSlice M b x) {y : EnhancedSewing.PhasedTangle s} (e : x = y) : UnitSlice M b y :=
  ⟨h.p, h.placement, h.image_eq.trans e⟩

lemma cast_operator (h : UnitSlice M b x) {y : EnhancedSewing.PhasedTangle s} (e : x = y)
    (T : SweepSystem R b M) (i : ℤ) :
    (h.cast e).mode T i = Morita.castEnd e (h.mode T i) := by cases e; rfl

def push (h : UnitSlice M b x) (a : UnaryOp s t) : UnitSlice M b (a.obj x) :=
  ⟨h.p, h.placement.comp a, congrArg a.obj h.image_eq⟩

lemma push_operator (L : PhasedComparison R A) (h : UnitSlice M b x) (a : UnaryOp s t)
    (T : SweepSystem R b M) (i : ℤ) :
    (h.push a).mode T i = (R.one a).mapCohomology (h.mode T i) := by
  rcases h with ⟨p, k, rfl⟩
  exact L.followed k a (T.mode p i)

lemma push_f (h : UnitSlice M b x) (a : UnaryOp s t) :
    (h.push a).f = a.embedding.f ∘ h.f := rfl

lemma pull (a : UnaryOp s t) (h : UnitSlice M b (a.obj x)) (e : Sweep.TorusCollar M s)
    (k : h.f = a.embedding.f ∘ e.f) :
    ∃ y : UnitSlice M b x, y.f = e.f ∧ y.push a = h := by
  have v :
      gaugePull (Inner s.piece) a.embedding.f 1 (decoratedTangle (a.obj x)).field =
        (decoratedTangle x).field :=
    (phasedUnary a).pull_insert (fun _ => decoratedTangle x) ()
  have r : gaugePull (torusBand M) e.f 1 (decoratedTangle x).field = productMarking h.p := by
    rw [← v, ← h.read, k]
    exact funext fun z => CollaredCut.CutCollar.pullField_comp (place_here e z).smoothAt
      (place_here a.embedding _).smoothAt _
  exact ⟨ofProductFrame b r, rfl, unique _ _ k.symm⟩

end UnitSlice

lemma reflectBand_reflectBand (t : Band) : reverseBand (reverseBand t) = t :=
  Subtype.ext (neg_neg _)

abbrev reflectCollar (M : Models) : (torusBand M).X → (torusBand M).X :=
  Prod.map id reverseBand

lemma into_into (M : Models) : Involutive (reflectCollar M) :=
  fun z => Prod.ext rfl (reflectBand_reflectBand z.2)

lemma reflectBand_unit (b : CylinderOps) (p : MarkedTorus M) :
    (b.backtrack p p).obj (b.unit p) = (b.unit p).minus := by
  let a := b.backtrack p p
  have e : a.embedding.f = reflectCollar M := b.bounce_map p p
  apply (basedTangleEquiv _).injective
  apply DecoratedTangle.ext
  change (decoratedTangle (a.obj (b.unit p))).field = (decoratedTangle (b.unit p)).field
  rw [productMarking_unit]
  ext1 z
  obtain ⟨z, rfl⟩ := (show Surjective a.embedding.f by rw [e]; exact (into_into M).surjective) z
  rw [← gaugePull_cancel (place_here a.embedding z).bij.2 (g := 1)]
  have v :
      gaugePull _ a.embedding.f 1 (decoratedTangle (a.obj (b.unit p))).field = productMarking p :=
    ((phasedUnary a).pull_insert (fun _ => decoratedTangle (b.unit p)) ()).trans (productMarking_unit b p)
  rw [v]
  have k :=
    CollaredCut.CutCollar.pullField_comp (place_here a.embedding z).smoothAt smoothAt_fst
      (boundaryOfBeads p).field
  rw [e] at *
  exact k.symm

def ReflectionInvariant (T : SweepSystem R b M) : Prop :=
  ∀ p (e : b.bar (b.unit p) = b.unit p) (i : ℤ),
    Morita.castEnd (A := (b.cylinderCategory R p p).op) e
      ((b.mirror R p p).mapCohomology (T.mode p i)) = T.mode p i

def reflectBandUnitSlice (b : CylinderOps) (p : MarkedTorus M) : UnitSlice M b (b.unit p).minus :=
  ⟨p, b.backtrack p p, reflectBand_unit b p⟩

lemma arrow_carry {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
    {f : I → J} (F : Morita.QuasiFunctor A B f)
    {x y : I} (e : x = y) (z : A.cohomHom x x) :
    F.mapCohomology (Morita.castEnd e z) = Morita.castEnd (congrArg f e) (F.mapCohomology z) := by
  cases e; rfl

lemma ReflectionInvariant.reflect_back (sy : ReflectionInvariant T) (p : MarkedTorus M) (i : ℤ) :
    (R.unrev _).mapCohomology ((reflectBandUnitSlice b p).mode T i) = T.mode p i := by
  change (R.unrev (b.atQ p p)).mapCohomology
    (Morita.castEnd (reflectBand_unit b p) ((R.one (b.backtrack p p)).mapCohomology (T.mode p i))) = _
  rw [arrow_carry, ← Morita.QuasiFunctor.compose_h]
  exact sy ..

namespace UnitSlice
variable {d : s.orientation}
variable {L : PhasedComparison R A} {G : Reflection A}

def reflect (h : UnitSlice M b x) (e : OppositeOrientation s d) : UnitSlice M b (x.orient d) :=
  ((reflectBandUnitSlice b h.p).push (h.placement.reorient rfl e)).cast
    (congrArg (PhasedTangle.orient d) h.image_eq)

lemma reflect_f (h : UnitSlice M b x) (e : OppositeOrientation s d) :
    (h.reflect e).f = h.f ∘ reflectCollar M :=
  congrArg (h.f ∘ ·) (b.bounce_map h.p h.p)

lemma reflect_reflect (h : UnitSlice M b x) (e : OppositeOrientation s d) :
    (h.reflect e).reflect e.back = h := by
  apply unique; rw [reflect_f, reflect_f]
  exact funext fun z => congrArg h.f (into_into M z)

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

private lemma reflect_placed (r : L.Reflects G) (k : UnaryOp t s) (e : OppositeOrientation s d)
    {y : EnhancedSewing.PhasedTangle t}
    (h : UnitSlice M b y.minus) (i : ℤ) :
    (R.reorientToOpposite e.back).mapCohomology ((h.push (k.reorient rfl e)).mode T i) =
      (R.one k).mapCohomology (i := y) (i' := y) ((R.unrev t).mapCohomology (i := y.minus)
          (i' := y.minus) (h.mode T i)) := by
  have n : OppositeOrientation t _ := rfl
  rw [push_operator L]
  exact r.reorientToOpposite (k.reorient n e) n.back e.back (h.mode T i)

lemma reflect_in (r : L.Reflects G) (sy : ReflectionInvariant T) (h : UnitSlice M b x)
    (e : OppositeOrientation s d) (i : ℤ) :
    (R.reorientToOpposite e.back).mapCohomology ((h.reflect e).mode T i) = h.mode T i := by
  rcases h with ⟨p, k, rfl⟩
  exact (reflect_placed (T := T) r k e (reflectBandUnitSlice b p) i).trans
    (congrArg ((R.one k).mapCohomology (i := b.unit p) (i' := b.unit p)) (sy.reflect_back p i))

lemma reflect_operator (r : L.Reflects G) (sy : ReflectionInvariant T) (h : UnitSlice M b x)
    (e : OppositeOrientation s d) (i : ℤ) :
    (h.reflect e).mode T i = (R.reorientToOpposite e).mapCohomology (h.mode T i) := by
  have k := reflect_in r sy (h.reflect e) e.back i
  rw [reflect_reflect] at k
  exact k.symm

end UnitSlice
end TorusCollar

end

end OAI.Geometry.ExoticSphere

/-! ## Geometry of product windows -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace TorusCollar
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.CylinderMovie
  Skein.EnhancedSewing AnnularWords Sweep OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {s t : PhasedSite .lifted} {x : EnhancedSewing.PhasedTangle s}
variable {R : PhasedCategories} {A : CylinderAlgebra .lifted}
variable {M : Models} {b : CylinderOps} {T : SweepSystem R b M}

attribute [local instance] sep
local instance compact (M : Models) : CompactSpace M.torus.X :=
  inferInstanceAs (CompactSpace (Circle × Circle))

lemma marking {Y : OpenManifold 2} [T2Space Y.X] {p : PhasedPoints .lifted Y}
    {f : M.torus.X → Y.X} (hf : M.torus.atlas.LocalDiffeo Y.atlas f) :
    ∃ q : MarkedTorus M, gaugePull M.torus.toOpenManifold f 1 (boundaryOfBeads p).field =
      (boundaryOfBeads q).field := by
  let a := gaugePull M.torus.toOpenManifold f 1 (boundaryOfBeads p).field
  have glow : CompatibleField .lifted M.torus.toOpenManifold 1 a := by
    intro z
    have h : LocalDiffeoAt M.torus.toOpenManifold Y f z := hf z
    have g := (boundaryOfBeads p).compatible (f z)
    exact g.pull h.smoothAt (.of_forall fun _ => trivial) GaugeAt.refl
      (fun e => (g.regularFrame.surjective e).comp h.bij.2)
  have n := fun z => (glow z).regularFrame
  obtain ⟨spots, eq⟩ := mk_spot n (closed_of_regularFrameAt n).isCompact
  refine ⟨⟨spots, a.phase, ?_, isClosed_closure.isCompact, Classical.propDecidable _⟩,
    Field.ext eq.symm rfl⟩
  rw [eq]
  exact (compatibleField_one_iff n).mp glow

private lemma cancel {Y : OpenManifold 2} {z : Y.X} {f g : Y.X → Y.X}
    (a : SmoothAt Y Y f z) (b : SmoothAt Y Y g (f z)) (e : g ∘ f =ᶠ[𝓝 z] id) :
    LocalDiffeoAt Y Y f z := by
  refine a.localDiffeoAt_inj ?_ rfl
  refine LeftInverse.injective (g := derivAt Y Y g (f z)) fun v => ?_
  exact DFunLike.congr_fun
    ((b.d_comp a).symm.trans ((d_congr e).trans d_id)) v

private lemma factor {Y : OpenManifold 2} {f : Y.X → Y.X} {g : Band → Band}
    {x y} (a : LocalDiffeoAt (Y.prod openBand) (Y.prod openBand) (Prod.map f g) (x, y)) :
    LocalDiffeoAt Y Y f x := by
  have s : SmoothAt Y (Y.prod openBand) (fun z => (z, y)) x :=
    smoothAt_id.pair (smoothAt_const _)
  have u : SmoothAt Y (Y.prod openBand) (fun z => (z, g y)) (f x) :=
    smoothAt_id.pair (smoothAt_const _)
  exact cancel (f := f) (a.smoothAt.comp (A := Y) (B := Y.prod openBand)
      (f := fun z => (z, y)) s).fst (
      a.localDiffeoAt_inv.smoothAt.comp (A := Y) (B := Y.prod openBand) (f := fun z => (z, g y)) u).fst
    (s.continuous.eventually a.left |>.mono (fun _ h => congrArg Prod.fst h))

local instance torus_connected (M : Models) : ConnectedSpace M.torus.X :=
  inferInstanceAs (ConnectedSpace (Circle × Circle))

lemma tor_connected (M : Models) : ConnectedSpace (torusBand M).X := by
  have : ConnectedSpace Band := by
    exact isConnected_iff_connectedSpace.mp (isConnected_Ioo (by norm_num : (-1 : ℝ) < 1))
  exact inferInstanceAs (ConnectedSpace (M.torus.X × Band))

lemma angle_home {f : M.torus.X → M.torus.X} {g : Band → Band}
    (r : (torusBand M).atlas.LocalDiffeo (torusBand M).atlas (Prod.map f g))
    (i : Injective (Prod.map f g)) :
    ∃ e : Diffeo M.torus.toOpenManifold M.torus.toOpenManifold, ⇑e = f := by
  have hf : M.torus.atlas.LocalDiffeo M.torus.atlas f :=
    fun z => factor (r (z, 0))
  have fi : Injective f := fun x y e =>
    congrArg Prod.fst (i (a₁ := (x, 0)) (a₂ := (y, 0)) (Prod.ext e rfl))
  have c : IsClopen (range f) :=
    ⟨(isCompact_range hf.contMDiff.continuous).isClosed, hf.isOpenMap.isOpen_range⟩
  have fs := range_eq_univ.mp (c.eq_univ (range_nonempty _))
  exact ⟨hf.diffeomorphOfBijective ⟨fi, fs⟩, rfl⟩

abbrev torusCylinderInterior (M : Models) := M.torus.cylinder.inside

lemma reflectBand_neg (b : CylinderOps) (M : Models) :
    Manifold.Orientation.PreservesOrientation (torusCylinderInterior M).orientation (torusCylinderInterior M).orientation.neg
      (reflectCollar M) := by
  let p : MarkedTorus M := 0
  unfold reflectCollar
  rw [← b.bounce_map p p]
  exact (b.backtrack p p).embedding.preservesOrientation

/-- Make a torus-band chart positive by choosing one direction. -/
lemma align (b : CylinderOps) {N : Manifold.Collars.OrientedManifold 3} {f : (torusBand M).X → N.X}
    (r : (torusBand M).atlas.LocalDiffeo N.atlas f) (i : Injective f) :
    ∃ (e : Manifold.Collars.OrientedEmbedding (torusCylinderInterior M) N) (g : Band → Band),
      Involutive g ∧ e.f = f ∘ Prod.map id g := by
  have := tor_connected M
  rcases Manifold.Orientation.positive_either (torusCylinderInterior M).orientation N.orientation r inferInstance with h|h
  · exact ⟨⟨_, h, i⟩, id, fun _ => rfl, rfl⟩
  · exact ⟨⟨_, (reflectBand_neg b M).comp h.negL,
      i.comp (into_into M).injective⟩, reverseBand, reflectBand_reflectBand, rfl⟩

lemma sub_unitSlice (p : MarkedTorus M) (e : Manifold.Collars.OrientedEmbedding (torusCylinderInterior M)
      (torusCylinderInterior M)) {f g}
    (eq : e.f = Prod.map f g) (b : CylinderOps) :
    ∃ h : UnitSlice M b (b.unit p), h.f = e.f := by
  obtain ⟨k, rfl⟩ := angle_home (g := g)
    (eq ▸ e.preservesOrientation.regular) (eq ▸ e.inj)
  obtain ⟨q, hq⟩ := marking (p := p) k.isLocalDiffeomorph
  have v : gaugePull (torusBand M) e.f 1 (decoratedTangle (b.unit p)).field = productMarking q := by
    rw [productMarking_unit]
    unfold productMarking
    rw [← hq]
    funext z
    rw [CollaredCut.CutCollar.pullField_comp (place_here e z).smoothAt smoothAt_fst, eq]
    exact (CollaredCut.CutCollar.pullField_comp (A := torusBand M)
      (x := z) smoothAt_fst (localDiffeoAt_diffeo k _).smoothAt (boundaryOfBeads p).field).symm
  exact ⟨UnitSlice.ofProductFrame b (e := e) v, rfl⟩

def ReparamInvariant (T : SweepSystem R b M) : Prop :=
  ∀ p (h : UnitSlice M b (b.unit p)) (f : M.torus.X → M.torus.X) (g : Band → Band),
    h.f = Prod.map f g → Bijective h.f → ∀ i, h.mode T i = T.mode p i

lemma sweepLaws_reparamInvariant {D : AnnularModel R b} {K : BallOperations}
    {Q : FilmEvaluation K R}
    {H : TorusModel Q D} {T : SweepSystem R b D.models} (s : SweepLaws H T) : ReparamInvariant T :=
  fun p h f g e bij => s.chart h.p p h.placement h.image_eq f g ⟨e, bij⟩

def UnitSlice.slice (h : UnitSlice M b x) (u : UnitSlice M b (b.unit h.p)) : UnitSlice M b x :=
  (u.push h.placement).cast h.image_eq

lemma UnitSlice.slice_operator (L : PhasedComparison R A)
    (h : UnitSlice M b x) (u : UnitSlice M b (b.unit h.p)) (i : ℤ)
    (e : u.mode T i = T.mode h.p i) :
    (h.slice u).mode T i = h.mode T i := by
  rw [UnitSlice.slice, UnitSlice.cast_operator, UnitSlice.push_operator L, e]
  rfl

lemma exists_reparam (L : PhasedComparison R A) (re : ReparamInvariant T) (h : UnitSlice M b x)
    (k : Diffeo M.torus.toOpenManifold M.torus.toOpenManifold) :
    ∃ (h' : UnitSlice M b x) (g : Band → Band), h'.f = h.f ∘ Prod.map k g ∧
      h'.mode T = h.mode T := by
  obtain ⟨e, g, hg, he⟩ := align (M := M) b (N := torusCylinderInterior M)
    (SmoothStructure.LocalDiffeo.prod k.isLocalDiffeomorph openBand.atlas.id_local)
    (k.injective.prodMap injective_id)
  have eq : e.f = Prod.map k g := he
  obtain ⟨u, hu⟩ := sub_unitSlice h.p e eq b
  refine ⟨h.slice u, g, congrArg (h.f ∘ ·) (hu.trans eq), funext fun i => ?_⟩
  exact h.slice_operator L u i (re _ u k g (hu.trans eq)
    (by rw [hu,eq]; exact k.bijective.prodMap hg.bijective) _)

def FactorsThroughProduct {X : Type} (a f : (torusBand M).X → X) : Prop :=
  ∃ k g, a = f ∘ Prod.map k g

namespace FactorsThroughProduct
variable {X Y : Type} {a f c : (torusBand M).X → X}

lemma refl (a : (torusBand M).X → X) : FactorsThroughProduct a a :=
  ⟨id, id, rfl⟩

lemma trans (e : FactorsThroughProduct a f) (h : FactorsThroughProduct f c) :
    FactorsThroughProduct a c := by
  rcases e with ⟨k, g, rfl⟩
  rcases h with ⟨k', g', rfl⟩
  exact ⟨k' ∘ k, g' ∘ g, rfl⟩

lemma post (e : FactorsThroughProduct a f) (j : X → Y) : FactorsThroughProduct (j ∘ a) (j ∘ f) := by
  rcases e with ⟨k, g, rfl⟩
  exact ⟨_, _, rfl⟩

end FactorsThroughProduct

lemma aligned_unitSlice (L : PhasedComparison R A) (re : ReparamInvariant T)
    {c : (torusBand M).X → s.piece.inside.X}
    (r : (torusBand M).atlas.LocalDiffeo s.piece.inside.atlas c)
    (i : Injective c)
    (h : UnitSlice M b x) (w : FactorsThroughProduct h.f c) :
    ∃ (v : UnitSlice M b x) (g : Band → Band), v.f = c ∘ Prod.map id g ∧
      v.mode T = h.mode T := by
  obtain ⟨f, g, hf⟩ := w
  have reg : (torusBand M).atlas.LocalDiffeo (torusBand M).atlas (Prod.map f g) :=
    fun z => SmoothStructure.cancel_left (r _) i (hf ▸ h.placement.embedding.preservesOrientation.regular z)
  have inj : Injective (Prod.map f g) :=
    Injective.of_comp (f := c) (hf ▸ h.placement.embedding.inj)
  obtain ⟨k, rfl⟩ := angle_home reg inj
  obtain ⟨v, d, e, hv⟩ := exists_reparam L re h k.symm
  refine ⟨v, g ∘ d, ?_, hv⟩
  rw [e, hf]
  exact funext fun z => congrArg c (Prod.ext (k.apply_symm_apply z.1) rfl)

end TorusCollar

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace TorusCollar
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.CylinderMovie
  Skein.EnhancedSewing AnnularWords Sweep OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {s t : PhasedSite .lifted} {x : EnhancedSewing.PhasedTangle s}
variable {R : PhasedCategories} {A : CylinderAlgebra .lifted}
variable {M : Models} {b : CylinderOps} {T : SweepSystem R b M}

open Skein.SweepTrace
variable {P : TangleCategories} {L : PhaseLift P} {F : SweepTrace.Sweep P}

lemma transport_homotopic (F : SweepTrace.Sweep P) {s : Site} {V : OpenManifold 2}
    (c : CircleFamily s V)
    {f g : C(V.X, V.X)} (e : f.Homotopic g)
    (a : s.obj) {x} (p : PathClass x x) :
    F.trace c a (p.map f) = F.trace c a (p.map g) := by
  obtain ⟨h⟩ := e
  let u : PathClass (f x) (g x) := .mk (h.evalAt x)
  have eq : (p.map f).trans u = u.trans (p.map g) := by
    induction p using Path.Homotopic.Quotient.ind
    exact Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt h _)
  rw [← F.based c a (p.map g) u, ← eq, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

lemma post (L : PhaseLift P) (F : SweepTrace.Sweep P)
    {T : SweepSystem L.phased b M} (ro : LiftsTorusTrace L F T)
    (h : UnitSlice M b x)
    {V : OpenManifold 2} (c : CircleFamily s.site V)
    (j : C(annulusModel.X, V.X))
    (eq : ∀ z y r, h.f ((y, z), r) = c.f (z, j (y, r)))
    (i : ℤ) :
    (L.drop s).mapCohomology (h.mode T i) =
      ((F.trace c x.tangle (generator.map j) * F.trace c x.tangle (generator.symm.map j))
          i).val := by
  rcases h with ⟨p, k, rfl⟩
  have hp := F.push k.underlying
    (torusEmbedding M _) c j (fun z u => eq z u.1 u.2) (b.unit p).tangle (x := (1, 0))
  change (L.drop s).mapCohomology ((L.phased.one k).mapCohomology (T.mode p i)) = _
  rw [L.push_one, ro]
  change _ = ((F.trace c (k.underlying.obj (b.unit p).tangle) (generator.map j) *
    F.trace c (k.underlying.obj (b.unit p).tangle) (generator.symm.map j)) i).val
  rw [← hp generator, ← hp generator.symm, ← map_mul]
  rfl

structure CollarEmbedding (M : Models) (s : PhasedSite .lifted) where
  f : (torusBand M).X → s.piece.inside.X
  reg : (torusBand M).atlas.LocalDiffeo s.piece.inside.atlas f
  inj : Injective f

def CollarEmbedding.strip (c : CollarEmbedding M s) : CircleFamily s.site annulusModel where
  f := c.f ∘ (torusEmbedding M (FramedPoints.empty _)).f
  localDiffeo := SmoothStructure.LocalDiffeo.comp (torusEmbedding M (FramedPoints.empty _)).localDiffeo c.reg
  inj := c.inj.comp (torusEmbedding M (FramedPoints.empty _)).inj

private lemma via_height (g : C(Band, Band)) :
    let r : C(annulusModel.X, annulusModel.X) := ⟨Prod.map id g, continuous_fst.prodMk
      (g.continuous.comp continuous_snd)⟩
    r.Homotopic (.id _) := by
  intro r
  let f (z : unitInterval × (Circle × Band)) :=
    (1-(z.1 : ℝ)) * (g z.2.2).val + (z.1 : ℝ) * z.2.2.val
  have c : Continuous f :=
    ((continuous_const.sub continuous_fst.subtype_val).mul
      (g.continuous.comp (continuous_snd.comp continuous_snd)).subtype_val).add
      (continuous_fst.subtype_val.mul
        (continuous_snd.comp continuous_snd).subtype_val)
  have m (z : unitInterval × (Circle × Band)) : f z ∈ Band :=
    (convex_Ioo (-1 : ℝ) 1) (g z.2.2).prop z.2.2.prop (sub_nonneg.mpr z.1.prop.2)
      z.1.prop.1 (sub_add_cancel _ _)
  exact ⟨⟨⟨fun z => (z.2.1, ⟨_, m z⟩), continuous_snd.fst.prodMk
    (c.subtype_mk _)⟩,
    fun x => Prod.ext rfl (Subtype.ext (show f (0, x) = (g x.2).val from by simp [f])),
    fun x => Prod.ext rfl (Subtype.ext (show f (1,x) = x.2.val from by simp [f]))⟩⟩

lemma forget_mode (L : PhaseLift P) (F : SweepTrace.Sweep P) {T : SweepSystem L.phased b M}
    (H : PhasedComparison L.phased A) (ro : LiftsTorusTrace L F T) (re : ReparamInvariant T)
    (c : CollarEmbedding M s) (h : UnitSlice M b x)
    (w : FactorsThroughProduct h.f c.f) (i : ℤ) :
    (L.drop s).mapCohomology (h.mode T i) =
      ((F.trace c.strip x.tangle generator * F.trace c.strip x.tangle generator.symm) i).val := by
  obtain ⟨v, g, hg, eq⟩ := aligned_unitSlice H re c.reg c.inj h w
  have r : (torusBand M).atlas.LocalDiffeo (torusBand M).atlas (Prod.map id g) :=
    fun z => SmoothStructure.cancel_left (c.reg _) c.inj (hg ▸ v.placement.embedding.preservesOrientation.regular z)
  let d : C(Band, Band) :=
    ⟨g, (r.contMDiff.continuous.comp
      ((continuous_const (y := ((1, 1) : M.torus.X))).prodMk continuous_id)).snd⟩
  let j : C(annulusModel.X, annulusModel.X) := ⟨Prod.map id d, continuous_fst.prodMk
    (d.continuous.comp continuous_snd)⟩
  rw [← eq, post L F ro v c.strip j (fun z y r => congrFun hg ((y, z), r))]
  have eq' : j.Homotopic (.id _) := via_height d
  rw [transport_homotopic _ _ eq', transport_homotopic _ _ eq']
  rfl

def IndependentOfSlice (T : SweepSystem R b M) : Prop :=
  ∀ {s : PhasedSite .lifted} {x : EnhancedSewing.PhasedTangle s},
    NoCompactInteriorComponent s.piece → ∀ (c : CollarEmbedding M s) (h k : UnitSlice M b x),
    FactorsThroughProduct h.f c.f → FactorsThroughProduct k.f c.f → h.mode T = k.mode T

lemma independentOfSlice (L : PhaseLift P) (F : SweepTrace.Sweep P) {T : SweepSystem L.phased b M}
    (H : PhasedComparison L.phased A) (ro : LiftsTorusTrace L F T) (re : ReparamInvariant T) :
      IndependentOfSlice T := by
  intro s x vent c h k w v
  funext i
  exact L.inj vent x x ((forget_mode L F H ro re c h w i).trans
      (forget_mode L F H ro re c k v i).symm)

lemma hasInterior (M : Models) : NoCompactInteriorComponent M.torus.cylinder := by
  have := tor_connected M
  have inst : ConnectedSpace M.torus.cylinder.inside.X := this
  intro x hx
  rw [eq_univ_of_univ_subset
    (isPreconnected_univ.subset_connectedComponent (mem_univ x))] at hx
  let proj : (torusBand M).X → ℝ := fun z => z.2.val
  have eq : proj '' univ = Band := by
    ext t
    exact ⟨by rintro ⟨z,-,rfl⟩; exact z.2.prop,
      fun h => ⟨((1, 1), ⟨t, h⟩), trivial, rfl⟩⟩
  have c : Continuous proj := continuous_snd.subtype_val
  have cl : IsClopen (Band : Set ℝ) :=
    ⟨by rw [← eq]; exact (hx.image c).isClosed, isOpen_Ioo⟩
  have mem := (cl.eq_univ ⟨0, (0 : Band).prop⟩).symm ▸ (mem_univ (1 : ℝ))
  exact lt_irrefl _ mem.2

lemma IndependentOfSlice.inside (sound : IndependentOfSlice T) (H : PhasedComparison R A)
    (h k : UnitSlice M b x) (w : FactorsThroughProduct k.f h.f) :
    k.mode T = h.mode T := by
  obtain ⟨f, g, eq⟩ := w
  let e : Manifold.Collars.OrientedEmbedding (torusCylinderInterior M) (torusCylinderInterior M) :=
    ⟨Prod.map f g,
      h.placement.embedding.preservesOrientation.of_comp_left h.placement.embedding.inj (eq ▸ k.placement.embedding.preservesOrientation),
      Injective.of_comp (f := h.f) (eq ▸ k.placement.embedding.inj)⟩
  obtain ⟨u, hu⟩ := sub_unitSlice h.p e rfl b
  have eqk : k = h.slice u :=
    UnitSlice.unique _ _ (eq.trans (congrArg (h.f ∘ ·) hu.symm))
  let v : UnitSlice M b (b.unit h.p) := ⟨h.p, .self _, rfl⟩
  let c : CollarEmbedding M (b.atQ h.p h.p) := ⟨id, (torusBand M).atlas.id_local, injective_id⟩
  have eqw := sound (hasInterior M) c u v ⟨f, g, hu⟩ (.refl id)
  rw [eqk]
  exact funext fun i => h.slice_operator H u i ((congrFun eqw i).trans (H.self (T.mode h.p i)))

end TorusCollar

end

end OAI.Geometry.ExoticSphere
