import OAI.Geometry.ExoticSphere.Annulus.DisjointGenerators
import OAI.Geometry.ExoticSphere.GeneratorComparison
import OAI.Geometry.ExoticSphere.PageCuts.Alternation
import OAI.Geometry.ExoticSphere.PageCuts.TransportOfBounds
import OAI.Geometry.Skein.FramedCurve.Pushforward

/-!
Ribbons in a system of belts admit simultaneous placements in separate layers away from the axis.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Decomposition Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

open PageResolution Annulus.BandDuality Skein.EnhancedSewing Manifold.TangentOrientation
  Skein.Cylinder
open scoped Real ContDiff

variable {n : ℕ} {ι : Type} {C : BeltSystem n ι}

lemma smooth_band {m : ℕ} {A : OpenManifold m} {x : A.X} {f : A.X → Band} :
    SmoothAt A openBand f x ↔ SmoothAt A R (fun y => (f y).val) x :=
  have h : Skein.FramedFamily.LocalDiffeoAt openBand R Subtype.val (f x) :=
    Manifold.Orientation.positive_band_val.regular _
  ⟨fun u => h.smoothAt.comp u, fun u => (h.localDiffeoAt_inv.smoothAt.comp u).congr
    ((u.continuous.eventually h.right).mono fun _ e => Subtype.ext e)⟩

def embedBelt (b : AnnularChart n) :
    Manifold.Collars.OrientedEmbedding annulusInterior (slab n).inside where
  f p := (liftBelt b (p.1.1⁻¹, p.2.val), p.1.2)
  inj _ _ e := (ribbon b).inj (congrArg (Prod.map id thin) e)
  preservesOrientation :=
    have pos :
        Manifold.Orientation.PreservesOrientation (slab n).inside.orientation
          (slab n).inside.orientation (Prod.map id thin) := by
      rw [Manifold.Collars.cylinder_orientation]
      exact (Manifold.Orientation.PreservesOrientation.identity _).prod thin_pos
    pos.of_comp_left (fun _ _ e => have v := congrArg Prod.fst e; Prod.ext v (thin_inj (congrArg Prod.snd e)))
      (ribbon b).preservesOrientation

namespace BeltSystem.SeamWidth
variable (T : C.SeamWidth)

/-- Vertical scale. -/
def scale (z : ℝ) :=
  1 - 3/4 * Real.smoothTransition ((z/T.width)^2 - 1)

lemma scale_range (z) : T.scale z ∈ Ioc 0 1 := by
  have := Real.smoothTransition.nonneg ((z/T.width)^2 - 1)
  have := Real.smoothTransition.le_one ((z/T.width)^2 - 1)
  constructor <;> unfold scale <;> linarith

lemma scale_near {z} (u : |z| ≤ T.width) : T.scale z = 1 := by
  have h := abs_le.mp (show |z/T.width| ≤ 1 by
    rw [abs_div, abs_of_pos T.pos]; exact (div_le_one T.pos).mpr u)
  unfold scale
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), mul_zero, sub_zero]

lemma scale_far {z} (u : 2*T.width < |z|) : T.scale z = 1/4 := by
  have h : 2 < |z/T.width| := by
    rw [abs_div, abs_of_pos T.pos]; exact (lt_div_iff₀ T.pos).mpr u
  have w : 1 ≤ (z/T.width)^2 - 1 := by rw [← sq_abs]; nlinarith
  unfold scale
  rw [Real.smoothTransition.one_of_one_le w]; norm_num

lemma scale_smooth : ContDiff ℝ ∞ T.scale := by
  unfold scale
  refine contDiff_const.sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ?_))
  fun_prop

variable (l : C.HeightChoice) (i : ι)
open Real (smoothTransition)

def speed (z t : ℝ) :=
  (1 - smoothTransition t) * (2/π) + smoothTransition t * T.scale z

def shift (z t : ℝ) : ℝ :=
  if l.high i then smoothTransition t * (1 - T.scale z) else 0

lemma speed_pos (z t) : 0 < T.speed z t := by
  unfold SeamWidth.speed
  have a : 0 < (2:ℝ)/π := by positivity
  have b := (T.scale_range z).1
  rcases (Real.smoothTransition.le_one t).eq_or_lt with e|e
  · simpa [e]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr e) a)
      (mul_nonneg (Real.smoothTransition.nonneg _) b.le)

def rescaleBand (z t : ℝ) (y : Band) : Band :=
  ⟨T.speed z t * y.val + T.shift l i z t, by
    have a := Real.smoothTransition.nonneg t
    have b := Real.smoothTransition.le_one t
    have c := (T.scale_range z).2
    have r : (2 : ℝ)/π ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
    have lo : 0 ≤ T.shift l i z t := by
      unfold SeamWidth.shift; split; exact mul_nonneg a (by linarith); exact le_rfl
    have hi : T.speed z t + T.shift l i z t ≤ 1 := by
      have := mul_le_of_le_one_right (sub_nonneg.mpr b) r
      have := mul_le_of_le_one_right a c
      unfold SeamWidth.shift SeamWidth.speed; split <;> linarith
    constructor
    · linarith [mul_lt_mul_of_pos_left y.property.1 (T.speed_pos z t)]
    · linarith [mul_lt_mul_of_pos_left y.property.2 (T.speed_pos z t)]⟩

lemma rescaleBand_inj (z t) : Injective (T.rescaleBand l i z t) :=
  fun _ _ h => Subtype.ext (mul_left_cancel₀ (T.speed_pos z t).ne'
    (add_right_cancel (congrArg Subtype.val h)))

lemma rescaleBand_pos (z t) :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
      Manifold.Orientation.bandOrientation (T.rescaleBand l i z t) :=
  Manifold.Orientation.positive_band_val.of_comp_left Subtype.val_injective
    (Manifold.Orientation.positive_band_val.comp (Manifold.Orientation.positive_real
          (f := fun y => T.speed z t * y + T.shift l i z t)
      (by fun_prop) (fun _ => by
        rw [deriv_add_const, deriv_const_mul_field, deriv_id'', mul_one]
        exact T.speed_pos z t)))

lemma rescaleBand_smooth {m : ℕ} {A : OpenManifold m} {x : A.X} {f : A.X → (page n).X}
    {t : A.X → ℝ} {y : A.X → Band}
    (hf : SmoothAt A (smoothPage n) f x) (ht : SmoothAt A R t x) (hy : SmoothAt A openBand y x) :
    SmoothAt A openBand (fun p => T.rescaleBand l i (f p).val.im (t p) (y p)) x := by
  have s : SmoothAt A R (fun p => T.scale (f p).val.im) x :=
    ((LocalDiffeoAt.smoothAt ((positive_val n).regular _)).comp hf).post
      _ (T.scale_smooth.comp Complex.imCLM.contDiff) _
  have v : SmoothAt A R (fun p => smoothTransition (t p)) x :=
    ht.post _ Real.smoothTransition.contDiff _
  have hi : SmoothAt A R (fun p => T.shift l i (f p).val.im (t p)) x := by
    unfold SeamWidth.shift; split
    · exact v.mul ((smoothAt_const (B := R) (1 : ℝ)).sub s)
    · exact smoothAt_const (B := R) (0 : ℝ)
  exact smooth_band.mpr (((((smoothAt_const (B := R) (1 : ℝ)).sub v).mul
          (smoothAt_const (B := R) (2/π : ℝ))).add
    (v.mul s)).mul (smooth_band.mp hy) |>.add hi)

def verticalDisplacement (t : ℝ) :
    Manifold.Collars.OrientedEmbedding (slab n).inside (slab n).inside where
  f p := (p.1, T.rescaleBand l i p.1.val.im t p.2)
  inj := by
    rintro ⟨x, y⟩ ⟨u, v⟩ e
    have h := congrArg Prod.fst e
    change x = u at h
    subst u
    exact Prod.ext rfl (T.rescaleBand_inj l i _ t (congrArg Prod.snd e))
  preservesOrientation := by
    rw [Manifold.Collars.cylinder_orientation]
    apply Manifold.Orientation.positive_of
    rintro ⟨x, y⟩
    exact Manifold.Orientation.positiveAt_skew_right
      (T.rescaleBand_smooth l i smoothAt_fst (smoothAt_const (B := R) t) smoothAt_snd)
      ((Manifold.Orientation.PreservesOrientation.identity (page n).orientation).pointwise x)
      ((T.rescaleBand_pos l i x.val.im t).pointwise y)

lemma verticalDisplacement_wide :
    PlacementFamily R unitInterval (T.verticalDisplacement l i) := fun _ _ =>
  (smoothAt_snd.fst.pair (T.rescaleBand_smooth l i smoothAt_snd.fst smoothAt_fst
        smoothAt_snd.snd)).smoothGermWithin

def displacedBelt (t : ℝ) : Manifold.Collars.OrientedEmbedding annulusInterior (slab n).inside :=
  (embedBelt (C i).belt).comp (T.verticalDisplacement l i t)

lemma displacedBelt_wide : PlacementFamily R unitInterval (T.displacedBelt l i) :=
  (PlacementFamily.const _).thenP (T.verticalDisplacement_wide l i)

lemma rescaleBand_zero (z y) : T.rescaleBand l i z 0 y = thin y :=
  Subtype.ext (by simp [rescaleBand, thin, SeamWidth.shift, SeamWidth.speed])

lemma displacedBelt_start : T.displacedBelt l i 0 = ribbon (C i).belt :=
  Manifold.Collars.OrientedEmbedding.ext_fun (funext fun _ => Prod.ext rfl (T.rescaleBand_zero ..))

lemma rescaleBand_full (z y) :
    (T.rescaleBand l i z 1 y).val = T.scale z * y.val +
      (if l.high i then 1 - T.scale z else 0) := by
  simp [rescaleBand, SeamWidth.shift, SeamWidth.speed]

lemma displacedBelt_far {j z y w} (hg : T.rescaleBand l i z 1 y = T.rescaleBand l j z 1 w)
    (u : 2*T.width < |z|) : l.high i = l.high j := by
  have e := congrArg Subtype.val hg
  rw [rescaleBand_full, rescaleBand_full, T.scale_far u] at e
  split_ifs at e
  · simp [*]
  · linarith [y.property.1, w.property.2]
  · linarith [w.property.1, y.property.2]
  · simp_all

lemma rescaleBand_near {z} (u : |z| ≤ T.width) (y) : T.rescaleBand l i z 1 y = y :=
  Subtype.ext (by simp [rescaleBand_full, T.scale_near u])

def beltMotion : Annulus.BandDuality.DisjointPlacements (fun _ : ι => annulusSlab) (slab n) where
  e i := T.displacedBelt l i 1
  disjointImages := by
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    let z := (C i).belt (x.1.1⁻¹, x.2.val)
    let v := (C j).belt (y.1.1⁻¹, y.2.val)
    have eq : z = v := congrArg Subtype.val (congrArg Prod.fst h.symm)
    have b : T.rescaleBand l i z.im 1 x.1.2 = T.rescaleBand l j v.im 1 y.1.2 :=
      congrArg Prod.snd h.symm
    rw [← eq] at b
    have far := T.away ne
      (abs_lt.mpr x.2.property).le (abs_lt.mpr y.2.property).le eq
    exact disjoint_left.mp (l.clear ne (T.displacedBelt_far l i b far)) (mem_range_self _)
      ⟨_, eq.symm⟩

lemma beltMotion_proj (p) :
    (((T.beltMotion l).e i).f p).1.val = (C i).belt (p.1.1⁻¹, p.2.val) := rfl

lemma harness_parts {δ : Type} (f : δ → ι) (hf : Injective f)
    (g : C.Separate (range f)) :
    ∃ p, DisjointPlacements.Through p ∧ p 0 = harness (C.parts f hf g) ∧
      p 1 = (T.beltMotion l).reindex f hf := by
  let p (t : unitInterval) :
      Annulus.BandDuality.DisjointPlacements (fun _ : δ => annulusSlab) (slab n) :=
    ⟨fun i => T.displacedBelt l (f i) t, by
      intro i j ne
      apply disjoint_left.mpr
      rintro _ ⟨x, rfl⟩ ⟨y, h⟩
      have b := congrArg Subtype.val (congrArg Prod.fst h)
      exact disjoint_left.mp (g (mem_range_self _) (mem_range_self _) (hf.ne ne))
        (mem_range_self _) ⟨(y.1.1⁻¹, y.2.val), b⟩⟩
  exact ⟨p, fun ρ h i => (T.displacedBelt_wide l (f i)).follows ρ h,
    DisjointPlacements.ext (fun i => congrArg Manifold.Collars.OrientedEmbedding.f (T.displacedBelt_start l (f i))), rfl⟩

lemma harness_slice {b} (g : CompatibleClasses n b) :
    ∃ p, DisjointPlacements.Through p ∧ p 0 = harness (C.slice g) ∧
      p 1 = (T.beltMotion l).reindex Subtype.val Subtype.val_injective :=
  T.harness_parts ..

lemma harness_whole (s : C.Separate univ) :
    ∃ p, DisjointPlacements.Through p ∧ p 0 = harness (C.whole s) ∧
      p 1 = T.beltMotion l :=
  T.harness_parts ..

end BeltSystem.SeamWidth

end PageCuts

end

end OAI.Geometry.ExoticSphere

/-! ## The pair of global links -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Manifold.Gluing Set Function Filter
open Skein.FramedFamily Decomposition Manifold.PlanarIsotopy Pages.PlanarCurves Skein.FramedCurve
  Manifold.PlanarMulticurve
open scoped _root_.Topology

open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Skein.Cylinder
  OAI.CategoryTheory.BigradedDG.Morita.SequentialFiltration Annulus.BandDuality

variable {n : ℕ} {ι : Type} {C : BeltSystem n ι}

abbrev pageAmbient (n : ℕ) := (slab n).inside

structure BeltArrangement (C : BeltSystem n ι) where
  source : Manifold.Collars.OrientedManifold 3
  time : C.SeamWidth
  layer : C.HeightChoice
  slots : Skein.Cylinder.DisjointPlacements (fun _ : ι => annulusInterior) source
  cover : Skein.DiskDensity.Total slots
  embed : Manifold.Collars.OrientedEmbedding source (pageAmbient n)
  along (i : ι) :
    (slots.e i).comp embed = (time.beltMotion layer).e i

structure LinkPlacement (b : BeltArrangement C) extends PageDiagram C where
  src : Link b.source
  tgt : Link (pageAmbient n)
  push : PushesFrame b.embed src.w tgt.w
  rotated_word (i : ι) :
    RotatedCircles (toPageDiagram.word i).toSigns (level i) (pullFrame smoothAnnulus (b.slots.e i).f src.w)

inductive AdmitsComparison :
    {M N : Manifold.Collars.OrientedManifold 3} → Manifold.Collars.OrientedEmbedding M N →
      (Bool → Link M) → Prop where
  | twoSidedComparison (D : TwoSidedComparison) : AdmitsComparison D.embed.embed D.source.links

def BeltComparison : Prop :=
  ∀ {n : ℕ} (_ : ParityLaw n) {ι : Type} [Finite ι]
    (C : BeltSystem n ι) (b : BeltArrangement C) (v : Bool → LinkPlacement b),
    AdmitsComparison b.embed (fun ν => (v ν).src)

def linkOfWire {M : Manifold.Collars.OrientedManifold 3} {h : PhaseMode}
    (w : PhasedTangle (closedSite h M)) :
    Link M where
  w := w.tangle.w
  neat := w.tangle.neat
  cp := by
    let s := Skein.TangleCategory.support w.tangle.w
    have g : IsCompact (closure (id '' s)) := w.tangle.relCompact.2
    rw [image_id, w.tangle.relCompact.1.closure_eq] at g
    exact g

lemma flurry_back [Finite ι] {h : PhaseMode} {M : ι → Manifold.Collars.CollaredPiece 2}
    {N : Manifold.Collars.CollaredPiece 2}
    (v : Annulus.BandDuality.DisjointPlacements M N) (w : ∀ i, PhasedTangle (nil h (M i))) (i) :
    pullFrame _ (v.e i).f (v.wire w).tangle.w = (w i).tangle.w :=
  congrArg Field.frame ((v.op h).pull_insert (fun i => decoratedTangle (w i)) i)

def pushWireLink {M N : Manifold.Collars.OrientedManifold 3} {h : PhaseMode}
    (j : Manifold.Collars.OrientedEmbedding M N) (w : PhasedTangle (closedSite h M)) :
    Link N :=
  linkOfWire ((Annulus.BandDuality.DisjointPlacements.single j).wire (fun _ => w))

lemma tone_carries {M N : Manifold.Collars.OrientedManifold 3} {h : PhaseMode}
    (j : Manifold.Collars.OrientedEmbedding M N) (w : PhasedTangle (closedSite h M)) :
    PushesFrame j w.tangle.w (pushWireLink j w).w where
  back' := flurry_back (Annulus.BandDuality.DisjointPlacements.single (A := M.withoutBoundary) (N := N.withoutBoundary) j) (fun _ => w) ()
  off y hy := by
    let v :=
      Annulus.BandDuality.DisjointPlacements.single (A := M.withoutBoundary)
        (N := N.withoutBoundary) j
    have g :=
      (v.op h).insert_eq_off (fun _ => decoratedTangle w)
        (fun _ => decoratedTangle Skein.EnhancedSewing.emptyTangle) (x := y)
      (fun m => hy ((mem_iUnion.mp m).choose_spec))
    rw [DisjointPlacements.action_vacuum] at g
    exact congrArg Fiber.frame g

end PageCuts

end

end OAI.Geometry.ExoticSphere

/-!
## Applying the page geometry test

Assume `BeltComparison` (pure spine geometry) and `PlateComparisonCriterion` for the
placed-cut comparison.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageCuts
open Function Set
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open Decomposition Skein.EnhancedSewing Pages.PlanarCurves Manifold.PlanarMulticurve
  OAI.CategoryTheory.BigradedDG.Morita.SequentialFiltration Skein.Cylinder
open AnnularWords PageResolution Annulus.BandDuality Annulus.ParallelCores.PlanarLines

variable {n : ℕ} {ι : Type}

namespace BeltSystem

variable (C : BeltSystem n ι)

abbrev Label := {a : MulticurveLabel n // C.covers a.multiplicities}

abbrev swipe (a : C.Label) (i : ι) :=
  alternatingWord n a.val.multiplicities (C.ribbonLabel i)

def multiplicities (a : C.Label) (i) :=
  (C.swipe a i).weightLabel

lemma multiplicities_injective : Injective C.multiplicities := by
  intro a z e
  apply Subtype.ext
  apply MulticurveLabel.ext
  apply Finsupp.ext
  intro s
  by_cases m : s ∈ range C.ribbonLabel
  · obtain ⟨i, rfl⟩ := m
    have h := congrArg Annulus.SimpleObjects.HighestWeight.symmetricDegree (congrFun e i)
    rw [multiplicities, multiplicities, Word.weightLabel_n, Word.weightLabel_n] at h
    exact h
  · have eq (q : C.Label) : q.val.multiplicities s = 0 :=
      by_contradiction fun ne => m (q.property s (Finsupp.mem_support_iff.mpr ne))
    rw [eq, eq]

lemma spans (a : C.Label) : Spans (C.slice a.val.genuine) a.val.multiplicities := by
  intro s m
  obtain ⟨i, rfl⟩ := a.property s m
  exact ⟨⟨i, m⟩, rfl⟩

variable {C} [Finite ι] {M : Manifold.Collars.CollaredPiece 2}
  (T : C.SeamWidth) (l : C.HeightChoice)
  {v : Annulus.BandDuality.DisjointPlacements (fun _ : ι => annulusSlab) M} (hv : v.Full)

def stand : BeltArrangement C where
  source := M.inside
  slots := v.embeddings
  cover := hv
  time := T
  layer := l
  embed := hv.desc (T.beltMotion l).embeddings
  along _ := Manifold.Collars.OrientedEmbedding.ext_fun (funext (hv.desc_on (T.beltMotion l).embeddings _))

omit [Finite ι] in
lemma stand_placed : v.post (slab n) (stand T l hv).embed = T.beltMotion l :=
  DisjointPlacements.ext (fun _ => funext (hv.desc_on (T.beltMotion l).embeddings _))

lemma place_like {F : Skein.TangleOperad} (P : F.OperadLaws)
    (x : Word .bare → F.nil .bare annulusSlab)
    (blank : (F.nil .bare annulusSlab).Isomorphic (x .nil) (F.objectOfBasedTangle emptyTangle))
    (a : C.Label) :
    (F.nil .bare (slab n)).Isomorphic
      ((harness (C.slice a.val.genuine)).on F .bare fun i =>
        x (C.swipe a i.val))
      (F.into .bare M (slab n) (stand T l hv).embed
        (v.on F .bare fun i => x (C.swipe a i))) := by
  refine Morita.BundledCategory.Isomorphic.trans ?_ ((v.then_into P .bare (slab n) _).isomorphic _)
  rw [stand_placed]
  refine Morita.BundledCategory.Isomorphic.trans ?_
    ((T.beltMotion l).on_reindex
      (@Subtype.val _ (· ∈ C.used a.val.multiplicities)) P Subtype.val_injective _ ?_).symm
  · obtain ⟨p, k, h, g⟩ := T.harness_slice l a.val.genuine
    rw [← h, ← g]
    exact DisjointPlacements.invariant_of_isotopy P p k _
  · intro i hi
    have z : a.val.multiplicities (C.ribbonLabel i) = 0 := by_contradiction fun e =>
      hi ⟨⟨i, (C.used_iff _ _).mpr e⟩, rfl⟩
    rwa [swipe, alternatingWord_eq_blank z]

end BeltSystem

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps}
  {F : Skein.TangleOperad.PerfectAction H R} {P : F.action.OperadLaws} {k : Core R b}

lemma AdmitsComparison.detectsClasses {M N : Manifold.Collars.OrientedManifold 3}
    {j : Manifold.Collars.OrientedEmbedding M N} {w : Bool → Skein.TangleCategory.Link M}
    (e : AdmitsComparison j w) (c : F.Comparison P) (iso : PlateComparisonCriterion R)
    (u : Bool → PhasedTangle (closedSite .bare M))
    (h : ∀ ν, (u ν).tangle.w = (w ν).w) :
    DetectsClasses (P.into .bare M.withoutBoundary N.withoutBoundary j)
      (F.action.objectOfBasedTangle (u false)) (F.action.objectOfBasedTangle (u true)) := by
  cases e with
  | twoSidedComparison D => exact DetectsClasses.twoSidedComparison c iso D u h

namespace BeltSystem

variable {C : BeltSystem n ι} [Finite ι] {M : Manifold.Collars.CollaredPiece 2}
  (T : C.SeamWidth) (l : C.HeightChoice)
  {v : Annulus.BandDuality.DisjointPlacements (fun _ : ι => annulusSlab) M} (hv : v.Full)

private lemma exists_annular_representatives (circ : AnnularWordRealization H k) (a : C.Label) :
    ∃ w : ι → PhasedTangle (annulusBoundary .bare),
    (∀ i, (annulusCategory H R .bare).Isomorphic
      ((annulusHull H R .bare).includeObj (w i)) (k.wordInHull H (C.swipe a i))) ∧
    ∃ d : LinkPlacement (stand T l hv),
      ((DetectsClasses.extendFamily v).wire w).tangle.w = d.src.w := by

  choose w s turn like using fun i => circ (C.swipe a i)
  let song : PageDiagram C := ⟨_, a.val.genuine, a.val.vanishes_at_punctures, a.property, s,
    fun i => (turn i).mono⟩
  let wire := (DetectsClasses.extendFamily v).wire w
  refine ⟨w, like, ⟨song, linkOfWire wire, _, tone_carries _ wire, ?_⟩, rfl⟩
  intro i
  erw [flurry_back (DetectsClasses.extendFamily v) w i]
  exact turn i

variable (concert : BeltComparison) (circ : AnnularWordRealization H k)
  (c : F.Comparison P) (iso : PlateComparisonCriterion R) (law : ParityLaw n)
include concert circ c iso law

lemma test_pie (a z : C.Label) :
    DetectsClasses (P.into .bare M (slab n) (stand T l hv).embed)
      (v.on F.action .bare fun i => k.wordInHull H (C.swipe a i))
      (v.on F.action .bare fun i => k.wordInHull H (C.swipe z i)) := by
  let p : Bool → C.Label := fun ν => if ν then z else a
  choose w like voice match_src using fun ν => exists_annular_representatives T l hv circ (p ν)
  exact DetectsClasses.dry P v _ w (fun ν i => k.wordInHull H (C.swipe (p ν) i)) like
    ((concert law C (stand T l hv) voice).detectsClasses c iso _ match_src)

lemma test_top (a z : C.Label) :
    DetectsClasses (P.into .bare M (slab n) (stand T l hv).embed)
      (v.on F.action .bare fun i => (k.simpleSystem H).simple (C.multiplicities a i))
      (v.on F.action .bare fun i => (k.simpleSystem H).simple (C.multiplicities z i)) :=
  (test_pie T l hv concert circ c iso law a z).retract
    ((v.perfectMap P .bare).ret (fun _ => ((k.simpleSystem H).retract_word _).some))
    ((v.perfectMap P .bare).ret (fun _ => ((k.simpleSystem H).retract_word _).some))

end BeltSystem

variable (concert : BeltComparison) (circ : AnnularWordRealization H k)
  (c : F.Comparison P) (iso : PlateComparisonCriterion R)

private lemma vacuum_iso (F : Skein.TangleOperad.PerfectAction H R) (k : Core R b) :
    (annulusCategory H R .bare).Isomorphic (k.wordInHull H .nil) (F.action.objectOfBasedTangle
        (emptyTangle (h := .bare) (M := annulusSlab))) := by
  rw [AnnularModelAt.wordInHull, WordRealization.obj, ite_eq_left (show (Word.nil (h := .bare)).n =
        0 from rfl)]
  exact Morita.BundledCategory.Isomorphic.refl _ _

private abbrev slotFamily (ι : Type) [Finite ι] :=
  DisjointPlacements.disjointUnionSlots (fun _ : ι => annulusSlab)

private lemma port_family_full (ι : Type) [Finite ι] : (slotFamily ι).Full :=
  DisjointPlacements.disjointUnion_slots _

include concert circ c iso in
theorem BeltComparison.nonpositiveFirstDegree [BoundaryClassification] :
    NonpositiveFirstDegree F k := by
  intro n sh aligned a z d u g ne
  obtain ⟨ι, fin, C, ha, hz, ⟨l⟩⟩ := common_beltSystem sh.oneToThree a.genuine z.genuine
  obtain ⟨T⟩ := C.seamWidth
  let y (x : C.Label) :=
    F.action.into .bare _ (slab n) (BeltSystem.stand T l (port_family_full ι)).embed
    ((slotFamily ι).on F.action .bare (fun i => k.wordInHull H (C.swipe x i)))
  have like (x : C.Label) : (unphasedPageCategory H R n).Isomorphic
      ((forgetPhase F n).obj (generator H R x.val)) (y x) :=
    (aligned _ _ (C.spans x)).trans
      (BeltSystem.place_like T l (port_family_full ι) P _ (vacuum_iso F k) x)
  let p := (like ⟨a, ha⟩).some
  let q := (like ⟨z, hz⟩).some
  have t := BeltSystem.test_pie T l (port_family_full ι) concert circ c iso
    (BoundaryClassification.parityFormula sh.oneToThree) ⟨a, ha⟩ ⟨z, hz⟩
  exact (t.bounded ((p.transportHom q).map_degree g)
    (fun e => ne ((p.transportHom_bijective q).injective (by rw [map_zero]; exact e)))).1

section Rays

variable {S T : Morita.BundledCategory} {I : Type} {x : I → S}

lemma DetectsClasses.rays (r : S.PositiveFamily x) (f : S ⥤ₕ T)
    (t : ∀ i j, DetectsClasses f (x i) (x j)) :
    T.PositiveFamily (f.obj ∘ x) where
  diagonal i j d a g nz := by
    by_cases h : 0 < totalDegree d
    · exact ⟨((t i j).bounded g nz).1, .inl h⟩
    obtain ⟨b, g', rfl⟩ := (t i j).gap.surj (show totalDegree d < 1 by omega) g
    exact r.diagonal _ _ _ b g' (fun e => nz (by rw [e, map_zero]))
  nonzero i e := r.nonzero i <|
    (t i i).gap.inj (show totalDegree 0 ≤ 1 by simp [totalDegree]) (S.underlying.one_degree _)
      ((f.h_one _).trans e)
  scalar i a g := by
    obtain ⟨b, g', rfl⟩ := (t i i).gap.surj (show totalDegree 0 < 1 by simp [totalDegree]) g
    obtain ⟨z, rfl⟩ := r.scalar i b g'
    exact ⟨z, by rw [map_smul, f.h_one]; rfl⟩

private lemma rays_pull (f : S ⥤ₕ T) (ff : f.underlying.FullyFaithful)
    (r : T.PositiveFamily (f.obj ∘ x)) : S.PositiveFamily x := by
  refine r.of_image (fun _ _ => f.mapCohomology.inv (ff ..))
    (fun _ _ => f.mapCohomology.inv_bijective (ff ..)) ?_
  intro i
  exact (ff ..).injective ((f.mapCohomology.apply_inv ..).trans (f.h_one _).symm)

private lemma rays_pairedColorings
    (pair : ∀ i j : I, ∃ p : I → Prop, p i ∧ p j ∧
      S.PositiveFamily (fun k : Subtype p => x k.val)) : S.PositiveFamily x where
  diagonal i j d a g nz := by
    obtain ⟨p, h, h', r⟩ := pair i j
    obtain ⟨u, v⟩ := r.diagonal ⟨i, h⟩ ⟨j, h'⟩ d a g nz
    exact ⟨u, v.imp_right (fun e => ⟨e.1, congrArg Subtype.val e.2⟩)⟩
  nonzero i :=
    let ⟨_, h, _, r⟩ := pair i i
    r.nonzero ⟨i, h⟩
  scalar i :=
    let ⟨_, h, _, r⟩ := pair i i
    r.scalar ⟨i, h⟩

end Rays

include concert circ c iso in
theorem BeltComparison.generatesLines [BoundaryClassification] (full : P.Full) :
    GeneratesLines F k := by
  intro safe n sh L g
  refine Morita.BundledCategory.PositiveFamily.positiveGenerators
    (F.action.closedUnderConesAndRetracts (.empty .lifted (slab n))) L.base.generates ?_
  apply rays_pull (forgetPhase F n) g.ff
  apply rays_pairedColorings

  intro a z
  obtain ⟨ι, fin, C, ha, hz, ⟨l⟩⟩ := common_beltSystem sh.oneToThree a.genuine z.genuine
  obtain ⟨T⟩ := C.seamWidth
  refine ⟨fun x => C.covers x.multiplicities, ha, hz, ?_⟩
  have source := DisjointPlacements.lines full .bare (slotFamily ι) (port_family_full ι)
    (fun _ => (k.simpleSystem H).simple) (fun _ => k.lines_simpleSystem H safe)
  have moved :=
    DetectsClasses.rays (source.positiveFamily.along C.multiplicities C.multiplicities_injective)
    _ (BeltSystem.test_top T l (port_family_full ι) concert circ c iso (BoundaryClassification.parityFormula sh.oneToThree))
  refine moved.of_isomorphic fun x => (Morita.BundledCategory.Isomorphic.trans
      (g.top _ _ (C.spans x))
    (BeltSystem.place_like T l (port_family_full ι) P (fun w => (k.simpleSystem H).simple w.weightLabel) ?_ x)).symm
  rw [Word.weightLabel_nil]
  exact (k.simpleSystem H).simple_nil.trans (vacuum_iso F k)

section
variable {X : ι → Manifold.Collars.CollaredPiece 2} {M N : Manifold.Collars.CollaredPiece 2}
  {v : Annulus.BandDuality.DisjointPlacements X M}
    (hv : v.Full)

private lemma desc_flows {w₀ w₁ : Annulus.BandDuality.DisjointPlacements X N}
    (e : ∃ p, DisjointPlacements.Through p ∧ p 0 = w₀ ∧ p 1 = w₁) :
    Isotopic (hv.desc w₀.embeddings) (hv.desc w₁.embeddings) := by
  obtain ⟨p, h, rfl, rfl⟩ := e
  let ρ := Set.projIcc 0 1 (show (0 : ℝ) ≤ 1 by norm_num)
  have r : Skein.PhasedTangle.Retracts (s := unitInterval) ρ := by
    intro x; simp [ρ]
  refine ⟨_, ?_, ?_, hv.desc_wide (b := fun t => (p (ρ t)).embeddings) (h ρ r)⟩
  · rw [show ρ 0 = 0 from r 0]
  · rw [show ρ 1 = 1 from r 1]

lemma desc_post (j : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    hv.desc (v.post N j).embeddings = j :=
  Manifold.Collars.OrientedEmbedding.ext_fun (funext fun x => by
    obtain ⟨i, y, rfl⟩ := hv x
    exact hv.desc_on _ i y)

end

include concert circ c iso in
theorem BeltComparison.placementInjectiveAtOne [BoundaryClassification] :
    PlacementInjectiveAtOne F P k := by
  intro n sh ι fin A a z sa sz M v hv j e
  obtain ⟨C, stamp, sep⟩ := beltSystem_joint sh.oneToThree A.essentialClass A.inj
    (fun _ _ => A.one_nonperipheralClass sh.oneToThree)
  let l := C.flat sep
  obtain ⟨T⟩ := C.seamWidth
  have cover {x} (s : Spans A x) : C.covers x := by
    intro u m; obtain ⟨i, rfl⟩ := s u m; exact ⟨i, stamp i⟩
  have test :=
    BeltSystem.test_top T l hv concert circ c iso (BoundaryClassification.parityFormula
        sh.oneToThree)
    ⟨a, cover sa⟩ ⟨z, cover sz⟩
  have tuple (x : C.Label) :
      (fun i => (k.simpleSystem H).simple (C.multiplicities x i)) = Caps k H A x.val := by
    funext i
    rw [BeltSystem.multiplicities, BeltSystem.swipe, stamp]
  rw [tuple, tuple] at test
  let p := P.into_flows .bare M (slab n) (desc_flows hv (T.harness_whole l sep))
  let q := P.into_flows .bare M (slab n) (desc_flows hv
    (harness_path sh.oneToThree (C.whole sep) A stamp))
  have trill := test.of_equivalent (p.symm.trans q)
  rw [← e, desc_post] at trill
  exact fun _ _ g d => trill.gap.inj d.le g

end PageCuts

end

end OAI.Geometry.ExoticSphere
