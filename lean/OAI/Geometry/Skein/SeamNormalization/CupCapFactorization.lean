import OAI.Geometry.Skein.CupCap.NestedProfiles
import OAI.Geometry.Skein.CylinderMovie.Composition
import OAI.Geometry.Skein.SeamNormalization.BandReplacement
import OAI.Geometry.Skein.SeamNormalization.InsertionProfiles
import OAI.Geometry.Skein.SeamNormalization.MeridianCoordinates

/-!
Product framings in meridian coordinates express a cylinder insertion through cup and cap
operations.
-/

/-! Product sheet profiles in meridian coordinates. -/

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open _root_.OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

open CylinderReparam

def centralPair : OrderedPair :=
  ⟨leftCup, rightCup, cupIntervals_ordered.2.1.le⟩

namespace Depth
variable (d : Depth)

def capFork : OrderedPair :=
  ⟨d.leftEnd, d.rightEnd, (d.leftEnd_fit.2.trans d.rightEnd_fit.1).le⟩

def cupFork : OrderedPair :=
  ⟨⟨d.west, by
    change ‖-(d.val/2)‖ + d.val/6 ≤ 1
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (half_pos d.pos)]
    linarith [d.lt_one]⟩,
   ⟨d.east, by
    change ‖d.val/2‖ + d.val/6 ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (half_pos d.pos)]
    linarith [d.lt_one]⟩,
   d.sep.le⟩

end Depth

variable {p q : SurfacePoints h Y} {Z : Manifold.Collars.CollaredPiece 2}

/-- Product projection in either band chart. -/
def projectTime (Y : Manifold.Collars.OrientedManifold 2) :
    (Ambient Y.cylinder).X → (TangleCategory.cylinder Y).X :=
  fun z => (z.1.1, ⟨bandTime z.2, by
    unfold bandTime; constructor <;> linarith [z.2.2.1, z.2.2.2]⟩)

def suspendedFrame (a : SeamNormalization.CylinderTangle p q) : Field (Ambient Y.cylinder) :=
  gaugePull (Ambient Y.cylinder) (B := TangleCategory.cylinder Y) (projectTime Y) 1 a.field

variable {x y : DecoratedTangle (site (nil h Z))}

structure CircularMovie (m : CircleProduct Y Z.inside) (a : SeamNormalization.CylinderTangle p q)
    (F : Movie K x y) :
    Prop where
  marks : F.val.labeledGerms = []
  band : sample (TangleCategory.cylinder Y) m.band.f F.val.field = suspendedFrame a
  join : sample (TangleCategory.cylinder Y) m.join.f F.val.field = suspendedFrame a

/-- A placement of unit sector p into the hall. -/
abbrev CylinderOperation (Z : Manifold.Collars.CollaredPiece 2) (p : SurfacePoints h Y) :=
  Unary (label p p).signature (site (nil h Z))

structure RealizesInsertion (f : CylinderOperation Z p)
    (e : Manifold.Collars.OrientedEmbedding Y.cylinder.inside Z.inside)
    (x : DecoratedTangle (site (nil h Z))) : Prop where
  slot : (f.placements ()).f = e.f
  phase : f.gauges () = 1
  unit : applyUnary f (constantDecoration (boundaryOfBeads p)) = x

variable [HasMovieOperations] [IntervalOperations]
variable {m : CircleProduct Y Z.inside} {f : CylinderOperation Z p} {g : CylinderOperation Z q}

structure CupCapFactorization (d : Depth) (a : SeamNormalization.CylinderTangle p q)
    (F : Movie K x y)
    (hf : RealizesInsertion f m.band x) (hg : RealizesInsertion g m.join y) : Prop where
  seam : applyUnary f (cupTarget a d.cupFork) = applyUnary g (capSource a d.capFork)
  eval : classOf F =
    classOf (splice (castEnds (placeUnary g (capMovie K a d.capFork)) rfl hg.unit)
      (castEnds (placeUnary f (cupMovie K a d.cupFork)) hf.unit seam))

end

end OAI.Geometry.Skein.SeamNormalization

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open _root_.OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

variable {Z : Manifold.Collars.CollaredPiece 2}

def inWithoutBoundary (x : DecoratedTangle (site (nil h Z))) :
    DecoratedTangle (site (closedSite h Z.inside)) :=
  realizeNear (a := x.field) x.compatible (decoratedTangle EnhancedSewing.emptyTangle)
    (x.agree (decoratedTangle EnhancedSewing.emptyTangle))

lemma inWithoutBoundary_injective : Injective (inWithoutBoundary (Z := Z) (h := h)) :=
  fun _ _ e => DecoratedTangle.ext (by have := congrArg DecoratedTangle.field e; exact this)

variable {x y z : DecoratedTangle (site (nil h Z))}

lemma fringeWithoutBoundary (p : Field (Ambient Z)) :
    EndCondition x y p ↔ EndCondition (inWithoutBoundary x) (inWithoutBoundary y) p :=
  ⟨fun h => ⟨h.initialSlice, h.finalSlice, h.off⟩, fun h => ⟨h.initialSlice, h.finalSlice, h.off⟩⟩

def filmWithoutBoundary (F : Movie K x y) : Movie K (inWithoutBoundary x) (inWithoutBoundary y) :=
  ⟨F.val, Movie.admissible F, (fringeWithoutBoundary _).mp (Movie.endCondition F)⟩

private lemma eval_move {W : Manifold.Collars.OrientedManifold 4} {D E : BoundaryCondition h W}
    {a b : BallGerm.Generator K D} {a' b' : BallGerm.Generator K E} (l : D.L = E.L)
    (ends : ∀ p, D.ends p ↔ E.ends p)
    (ea : a.val = a'.val) (eb : b.val = b'.val) :
    classOf a = classOf b ↔ classOf a' = classOf b' := by
  have h : D = E := by
    have := funext fun p => propext (ends p)
    cases D; cases E; dsimp at *; subst_vars; rfl
  subst E
  obtain rfl := Subtype.ext ea
  obtain rfl := Subtype.ext eb
  rfl

lemma eval_filmWithoutBoundary {F G : Movie K x y} :
    classOf (filmWithoutBoundary F) = classOf (filmWithoutBoundary G) ↔ classOf F = classOf G :=
  (eval_move (a := F) (a' := filmWithoutBoundary F) (b := G) (b' := filmWithoutBoundary G) rfl
      fringeWithoutBoundary rfl rfl).symm

lemma filmWithoutBoundary_splice [HasMovieOperations] (G : Movie K y z) (F : Movie K x y) :
    filmWithoutBoundary (splice G F) = splice (filmWithoutBoundary G) (filmWithoutBoundary F) :=
  let h := splice_spec G F
  eq_splice _ _ _ ⟨h.lower, h.upper, h.seam, h.pins⟩

variable {N : Manifold.Collars.OrientedManifold 3}

def CircleProduct.zeroSeam (m : CircleProduct Y N) (h : PhaseMode) : Seam (closedSite h N) Y where
  band := m.band
  proper := m.proper
  away := Set.disjoint_left.mpr (by rintro _ _ ⟨z, _⟩; exact isEmptyElim (show Empty from z.1))

end

end OAI.Geometry.Skein.SeamNormalization

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open _root_.OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

open SeamGrammar CylinderReparam

namespace Depth
variable (d : Depth)

def opening (Y : Manifold.Collars.OrientedManifold 2) :
    Manifold.Collars.OrientedEmbedding Y.cylinder.inside Y.cylinder.inside where
  f := Prod.map id (contractProfile * d.compression).bandMap
  preservesOrientation := by
    change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand _)
      (Manifold.Orientation.withBand _) _
    rw [Manifold.Orientation.withBand_eq]
    exact (Manifold.Orientation.PreservesOrientation.identity _).prod (contractProfile *
        d.compression).bandMap_pos
  inj := injective_id.prodMap (contractProfile * d.compression).bandMap_strict.injective

lemma opening_aperture (z) : ((d.opening Y).f z).2.val = d.bandScale.f z.2.val :=
  d.compression_aperture _

lemma opening_mem {z} : z ∈ range (d.opening Y).f ↔ |z.2.val| < 3*d.val/4 := by
  have e : z ∈ range (d.opening Y).f ↔ z.2 ∈ range (contractProfile * d.compression).bandMap :=
    ⟨by rintro ⟨_, rfl⟩; exact ⟨_, rfl⟩, fun ⟨x, h⟩ => ⟨(z.1, x), Prod.ext rfl h⟩⟩
  rw [e, CollarProfile.range_bandMap, mem_ofPred, CollarProfile.mul_apply, d.compression_aperture,
    CollarProfile.mul_apply, d.compression_aperture]
  change _ ∈ Ioo d.bandScale.lo d.bandScale.hi ↔ _
  rw [d.aperture_lo, d.aperture_hi, abs_lt]
  rfl

end Depth

variable {p q : SurfacePoints h Y} {w : PhasedSite h}

def narrowEmbedding (σ : Seam w Y) (d : Depth) :
    Manifold.Collars.OrientedEmbedding Y.cylinder.inside w.piece.inside :=
  (d.opening Y).comp σ.band

variable {σ : Seam w Y} {d : Depth} {x : DecoratedTangle (site w)}

lemma narrowEmbedding_range : range (narrowEmbedding σ d).f = slab σ (3*d.val/4) := by
  change range (σ.band.f ∘ (d.opening Y).f) = _
  rw [range_comp, show range (d.opening Y).f = sliceSet Y (3*d.val/4) from
    Set.ext fun _ => d.opening_mem]
  rfl

lemma ProductNearSeam.narrowEmbedding_unit (hx : ProductNearSeam σ p d.val x) :
    gaugePull (TangleCategory.cylinder Y) (narrowEmbedding σ d).f 1 x.field =
      (constantDecoration (boundaryOfBeads p)).field := by
  funext z
  have h : |((d.opening Y).f z).2.val| < 3*d.val/4 := d.opening_mem.mp ⟨z,rfl⟩
  have e := place_here (d.opening Y) z
  refine (pullField_comp e.smoothAt (band_here' σ _).smoothAt x.field).symm.trans ?_
  refine (gaugePull_mono (hx _ (h.trans (by linarith [d.pos])))).trans ?_
  exact (pullField_comp e.smoothAt smoothAt_fst (boundaryOfBeads p).field).trans
    (pullField_comp (bandIncl_here z).smoothAt smoothAt_fst (boundaryOfBeads p).field).symm

structure CylinderInsertion (σ : Seam w Y) (d : Depth) (p : SurfacePoints h Y)
    (x : DecoratedTangle (site w)) (f : Unary (label p p).signature (site w)) : Prop where
  slot : (f.placements ()).f = (narrowEmbedding σ d).f
  phase : f.gauges () = 1
  unit : applyUnary f (constantDecoration (boundaryOfBeads p)) = x

lemma ProductNearSeam.exists_cylinderInsertion (hx : ProductNearSeam σ p d.val x) :
    ∃ f, CylinderInsertion σ d p x f := by
  let S : InsertionSample (fun _ : Unit => (label p p).signature) (site w) :=
    ⟨fun _ => narrowEmbedding σ d, fun _ _ h => (h rfl).elim,
      fun _ => constantDecoration (boundaryOfBeads p), x, fun _ => congrArg Field.frame hx.narrowEmbedding_unit⟩
  refine ⟨S.insertion, rfl, ?_, S.insert_inputs⟩
  have h := congrArg Field.phase hx.narrowEmbedding_unit
  change (x.phase ∘ _) / 1 = _ at h
  rw [div_one] at h
  exact div_eq_one.mpr h

lemma Depth.aperture_cup (d : Depth) (s : SmoothCutoff) (x t) :
    s.cup d.west d.east (d.bandScale.f x, t) = s.cupFlow centralPair (x, t) := by
  change s.sweep _ (d.hillProfile s) _ = _
  simp only [SmoothCutoff.sweep, d.aperture_hillProfile]
  rfl

lemma Depth.sample_cup (d : Depth) (a : SeamNormalization.CylinderTangle p q) (s : SmoothCutoff) :
    sample (TangleCategory.cylinder Y) (d.opening Y).f (render a (s.cup d.west d.east)) =
      render a (s.cupFlow centralPair) := by
  funext ⟨z, t⟩
  refine render_change a (sample_smooth (place_here (d.opening Y) z).smoothAt)
    (SweepLift.cup s d).flow.smooth (s.cupFlow_regular centralPair).smooth ?_
  refine .of_forall fun ⟨z, t⟩ => Prod.ext rfl ?_
  change s.cup d.west d.east (((d.opening Y).f z).2.val, bandTime t) = _
  rw [d.opening_aperture, d.aperture_cup]
  rfl

variable [IntervalOperations] [HasMovieOperations]
variable {f : Unary (label p p).signature (site w)}
variable {a : SeamNormalization.CylinderTangle p q} {s : SmoothCutoff}

lemma CylinderInsertion.seamMovie (hf : CylinderInsertion σ d p x f)
    (hx : ProductNearSeam σ p d.val x) (ha : Covers s a.flat) :
    SeamMovie σ a d (s.cup d.west d.east)
      (castEnds (placeUnary f (cupSmoothCutoff K a centralPair ha)) hf.unit rfl) := by
  let F := castEnds (placeUnary f (cupSmoothCutoff K a centralPair ha)) hf.unit rfl
  have hF : UnaryPlaced f (cupSmoothCutoff K a centralPair ha).val F.val :=
    placeUnary_spec f _
  have off (z) (hz : z ∉ slab σ (3*d.val/4)) (t) :
      F.val.field (z, t) = still x (z, t) := by
    refine (hF.out (constantDecoration (boundaryOfBeads p)) ?_).trans (by rw [hf.unit])
    exact (show z ∉ _ by rw [hf.slot, narrowEmbedding_range]; exact hz)
  have e :
      sample (TangleCategory.cylinder Y) (narrowEmbedding σ d).f F.val.field =
        render a (s.cupFlow centralPair) := by
    have r := hF.field
    rw [hf.slot, hf.phase] at r
    exact r
  have reads : HasProfile σ (3*d.val/4) a (s.cup d.west d.east) F.val.field := by
    intro z hz t
    obtain ⟨z, rfl⟩ := d.opening_mem.mpr hz
    have u := place_here (d.opening Y) z
    exact (sample_cancel u).mp
      ((sample_comp u.smoothAt (band_here' σ _).smoothAt F.val.field).trans
        (congrFun (e.trans (d.sample_cup a s).symm) _))

  exact ⟨hF.pins, reads.extendLift (SweepLift.cup s d) (by linarith [d.pos]) off hx,
    fun z hz => off z (fun h => hz (slab_mono σ (by linarith [d.pos]) h))⟩

lemma ProductNearSeam.lift (hx : ProductNearSeam σ p d.val x) (ha : Covers s a.flat)
    {b} (hb : SweepLift s d b) :
    ∃ y, ∃ F : Movie K x y, SeamMovie σ a d b F := by
  obtain ⟨f, hf⟩ := hx.exists_cylinderInsertion
  exact ⟨_, (hf.seamMovie hx ha).exists_seamMovie_of_sweepLift (SweepLift.cup s d) hb⟩

end

end OAI.Geometry.Skein.SeamNormalization

/-! Product formula on profiles. -/

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder BallGerm CylinderMovie
open _root_.OAI.Geometry.Skein.CupCap hiding constantParam
open scoped ContDiff

variable {K : BallOperations} {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

variable {p q : SurfacePoints h Y} {a : SeamNormalization.CylinderTangle p q} {s : SmoothCutoff}
  {N : Manifold.Collars.OrientedManifold 3}

lemma projectTime_smoothAt (z) :
    SmoothAt (Ambient Y.cylinder) (TangleCategory.cylinder Y) (projectTime Y) z :=
  smoothAt_fst.fst.pair ((LocalDiffeoAt.smoothAt (positive_timeToBand.regular _)).comp smoothAt_snd)

lemma suspendedFrame_eq (ha : Covers s a.flat) :
    suspendedFrame a = render a (fun z => s z.2) := by
  rw [suspendedFrame, ← stripFrame_sat a ha, stripFrame_eq a s.smooth,
      render_eq a s.flow_of_cutoff.smooth]
  exact funext fun z => pullField_comp (projectTime_smoothAt z) (foldLine_smoothAt s.smooth) _

/-- Band coordinate minus 1 modulo 2 (off the seam). -/
def across (x : Band) : Band :=
  if h : 0 < x.val then ⟨x.val-1, by constructor <;> linarith [x.2.2]⟩ else
  if h : x.val < 0 then ⟨x.val+1, by constructor <;> linarith [x.2.1]⟩ else 0

lemma across_pos {x : Band} (hx : 0 < x.val) :
    (across x).val = x.val - 1 := by rw [across,dite_eq_left hx]

lemma across_neg {x : Band} (hx : x.val < 0) :
    (across x).val = x.val + 1 := by rw [across,dite_eq_right hx.not_gt,dite_eq_left hx]

lemma Depth.across_sweepOut (d : Depth) (s : SmoothCutoff) {x : Band} (hx : x.val ≠ 0) (t) :
    d.sweepOut s (x.val, t) = s.capFlow d.capFork ((across x).val, t) := by
  rcases hx.lt_or_gt with h|h
  · rw [across_neg h]
    exact d.sweepOut_rightEnd s ⟨x.2.1.le, h.le⟩ _
  rw [across_pos h]
  exact d.sweepOut_leftEnd s ⟨h.le, x.2.2.le⟩ _

abbrev crosswalk (Y : Manifold.Collars.OrientedManifold 2) :
    (TangleCategory.cylinder Y).X → (TangleCategory.cylinder Y).X :=
  Prod.map id across

namespace CircleProduct
variable (m : CircleProduct Y N)

lemma off_band {z : N.X} (hz : z ∉ range m.band.f) : ∃ y, z = m.join.f (y, 0) := by
  obtain ⟨y, x, ⟨l, r⟩, rfl⟩ := m.unroll_onto z
  rcases lt_trichotomy x 1 with h|rfl|h
  · exact (hz ⟨(y, ⟨x, by linarith, h⟩), rfl⟩).elim
  · exact ⟨y, (congrArg (fun t => m.unroll (y, t)) (add_zero (1 : ℝ))).symm⟩
  exfalso
  refine hz ⟨(y, ⟨x-2, by linarith, by linarith⟩), ?_⟩
  change m.unroll (y, x-2) = _
  rw [← m.unroll_add_two, sub_add_cancel]

lemma crosswalk_join (z : (TangleCategory.cylinder Y).X) (hz : z.2.val ≠ 0) :
    m.band.f z = m.join.f (crosswalk Y z) := by
  change m.unroll (z.1, z.2.val) = m.unroll (z.1, 1+(across z.2).val)
  rcases hz.lt_or_gt with h|h
  · rw [across_neg h, show 1+(z.2.val+1) = z.2.val+2 by ring, m.unroll_add_two]
  rw [across_pos h, add_sub_cancel]

lemma crosswalk_germ {z : (TangleCategory.cylinder Y).X} (hz : z.2.val ≠ 0) :
    m.band.f =ᶠ[𝓝 z] m.join.f ∘ crosswalk Y :=
  ((continuous_subtype_val.comp continuous_snd).continuousAt.eventually
    (eventually_ne_nhds hz)).mono (fun z => m.crosswalk_join z)

lemma crosswalk_localDiffeoAt {z : (TangleCategory.cylinder Y).X} (hz : z.2.val ≠ 0) :
    LocalDiffeoAt (TangleCategory.cylinder Y) (TangleCategory.cylinder Y) (crosswalk Y) z :=
  let m := refl Y
  ((m.join.preservesOrientation.pointwise _).of_comp_left m.join.inj
    ((m.band.preservesOrientation.pointwise _).germ (m.crosswalk_germ hz))).regular

lemma crosswalk_sample (P : Field (Ambient N.withoutBoundary)) {z : (TangleCategory.cylinder Y).X}
    (hz : z.2.val ≠ 0) (t) :
    sample (TangleCategory.cylinder Y) m.band.f P (z, t) =
      sample (TangleCategory.cylinder Y) (crosswalk Y) (sample (TangleCategory.cylinder Y) m.join.f
          P) (z, t) :=
  (sample_germ (m.crosswalk_germ hz) P).trans
    (sample_comp (crosswalk_localDiffeoAt hz).smoothAt (place_here m.join _).smoothAt P).symm

lemma crosswalk_cap (d : Depth) (a : SeamNormalization.CylinderTangle p q) (s : SmoothCutoff)
    {z : (TangleCategory.cylinder Y).X} (hz : z.2.val ≠ 0) (t) :
    sample (TangleCategory.cylinder Y) (crosswalk Y) (render a (s.capFlow d.capFork)) (z, t) =
      render a (d.sweepOut s) (z, t) := by
  refine render_change a (sample_smooth (crosswalk_localDiffeoAt hz).smoothAt)
    (s.capFlow_regular _).smooth (d.sweepOut_flow s).smooth ?_
  have hc := (continuous_subtype_val.comp continuous_fst.snd).continuousAt (x := (z, t))
  exact (hc.eventually (eventually_ne_nhds hz)).mono
    fun _ h => Prod.ext rfl (d.across_sweepOut s h _).symm

end CircleProduct

/-- A movie negative in one chart, stationary off that chart. -/
structure LocalMovie {w : PhasedSite h} (e : Manifold.Collars.OrientedEmbedding Y.cylinder.inside
      w.piece.inside) (x : DecoratedTangle (site w))
    (P : Field (seamSpacetime Y)) (A : Picture K w.piece) : Prop where
  marks : A.labeledGerms = []
  chart : sample (TangleCategory.cylinder Y) e.f A.field = P
  off (z) : z ∉ range e.f → ∀ t, A.field (z, t) = still x (z, t)

lemma LocalMovie.seamMovie {w : PhasedSite h} {σ : Seam w Y} {x y : DecoratedTangle (site w)}
    {F : Movie K x y} {b : ℝ × ℝ → ℝ} {d : Depth}
    (hF : LocalMovie σ.band x (render a b) F.val) (hb : SweepLift s d b) :
    SeamMovie σ a d b F := by
  have reads (r) : HasProfile σ r a b F.val.field := fun _ _ _ => congrFun hF.chart _
  refine ⟨hF.marks, reads _, fun z hz t => ?_⟩
  by_cases h : z ∈ range σ.band.f
  · obtain ⟨z, rfl⟩ := h
    have le : d.val ≤ |z.2.val| := le_of_not_gt (mt (slab_mem ..).mpr hz)
    exact (reads 1).outerLift hb z (abs_lt.mpr z.2.2) (by linarith [d.pos]) t
  exact hF.off z h t

namespace CircularMovie

variable {m : CircleProduct Y N} {x y z : DecoratedTangle (site (closedSite h N))} {F : Movie K x y}

lemma productMovie (hF : CircularMovie m a F) (ha : Covers s a.flat) :
    ProductMovie (m.zeroSeam h) 1 a s F :=
  ⟨AvoidsMarks.empty hF.marks, fun _ _ _ => congrFun (hF.band.trans (suspendedFrame_eq ha)) _⟩

lemma continuation (hF : CircularMovie m a F) (ha : Covers s a.flat) (d : Depth)
    {A : Picture K N.withoutBoundary} (hA : LocalMovie m.join y (render a (s.capFlow d.capFork))
        A) :
    ReplacesBand (m.zeroSeam h) 1 F.val (render a (d.sweepOut s)) A where
  marks := hA.marks.trans hF.marks.symm
  read z hz t := by
    by_cases e : z.2.val ≠ 0
    · change sample (TangleCategory.cylinder Y) m.band.f A.field _ = _
      rw [m.crosswalk_sample _ e, hA.chart, CircleProduct.crosswalk_cap _ _ _ e]
    rw [not_ne_iff] at e
    have ho : m.band.f z ∉ range m.join.f := by
      rw [m.complement, notMem_compl_iff]
      exact ⟨z.1, congrArg m.band.f (Prod.ext rfl (Subtype.ext e.symm))⟩
    trans bandSample (m.zeroSeam h) (still y) (z, t)
    · exact sample_mono (hA.off _ ho t)
    rw [(hF.productMovie ha).finish.band_still hz]
    have l : |z.2.val| ≤ d.val/3 := by rw [e, abs_zero]; linarith [d.pos]
    exact (render_high a (d.sweepOut_flow s).smooth (d.sweepOut_center s l _).ge).symm
  out z hz t := by
    obtain ⟨v, rfl⟩ := m.off_band (z := z) (by
      rintro ⟨z, rfl⟩
      exact hz ⟨z, abs_lt.mpr z.2.2, rfl⟩)
    apply (sample_cancel (place_here m.join _)).mp
    refine (congrFun hA.chart _).trans (Eq.trans ?_ (congrFun (hF.join.trans (suspendedFrame_eq ha))
          _).symm)
    exact render_germ a ((continuous_fst.continuousAt.eventually
      (Icc_mem_nhds d.leftEnd_fit.2 d.rightEnd_fit.1)).mono fun _ h => d.cap_middle s h _)

variable [HasMovieOperations]

theorem factor_after_idle (hF : CircularMovie m a F) (ha : Covers s a.flat) {d : Depth}
    {b : ℝ × ℝ → ℝ} (hb : SweepLift s d b)
    {P : Movie K x z} (hP : SeamMovie (m.zeroSeam h) a d b P) {z'}
    {G : Movie K z' y} (hG : LocalMovie m.join y (render a (s.capFlow d.capFork)) G.val) :
    ∃ e : z = z',
      classOf (splice F (idle K x)) = classOf (splice G (castEnds P rfl e)) := by
  have f := hF.productMovie ha
  have g := hF.continuation ha d hG
  obtain ⟨H, hH⟩ := f.sweepOut d.lt_one hb hP
  obtain ⟨rfl, -⟩ := (Movie.endCondition H).unique (Movie.endCondition G)
    (congrArg GermDiagram.field (hH.unique g))
  exact ⟨rfl, f.renew d.lt_one hb hP g⟩

end CircularMovie

end

end OAI.Geometry.Skein.SeamNormalization

namespace OAI.Geometry.Skein.SeamNormalization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SeamGrammar CylinderReparam Manifold.Gluing

def offsetPair : OrderedPair :=
  let l : Interval := ⟨⟨-2/3, 1/9, by norm_num⟩, by norm_num⟩
  let r : Interval := ⟨⟨1/3, 4/9, by norm_num⟩, by norm_num⟩
  ⟨l, r, by rw [LittleDisks.Homothety.hi_eq, LittleDisks.Homothety.lo_eq]; norm_num [l, r]⟩

namespace Depth
variable (d : Depth)

def quarter : Depth := ⟨d.val/4, by linarith [d.pos], by linarith [d.lt_quarter]⟩

lemma sideProfile_east : d.sideProfile true (-1) = -(1 - 2*d.val) := by
  rw [← d.sideProfile_west]
  exact congrArg (fun x => -d.sideProfile false x) (neg_neg _)

def offsetInsertion : SideAttachment true where
  intervalProfile :=
    ⟨Manifold.Collars.IncreasingDiffeo.affine d.val (d.val-1) d.pos,
     by dsimp [Manifold.Collars.IncreasingDiffeo.affine]; linarith,
     by dsimp [Manifold.Collars.IncreasingDiffeo.affine]; linarith [d.lt_one]⟩
  profile := d.sideProfile true
  fixesEnd := d.sideProfile_hugs true
  order := by
    change d.val * 1 + _ ≤ d.sideProfile true (-1)
    rw [d.sideProfile_east]
    linarith

lemma offsetInsertion_front (t : Band) :
    d.offsetInsertion.intervalProfile.bandMap (offsetPair.l.bandMap t) =
    (d.quarter.insertionProfile true).bandMap t := by
  apply deep_inj true
  apply Subtype.ext
  rw [deep_true, deep_true, CollarProfile.bandMap_val, CollarProfile.bandMap_val,
      d.quarter.insertionProfile_east, contractProfile_apply, halfProfile_apply, endpoint]
  change 3/4 * ((d.val * (-2/3 + 1/9 * t.val) + (d.val-1) + 1) / 2) =
    d.val/4/2 + d.val/4/6 * t.val
  ring

lemma offsetInsertion_back (t : Band) :
    d.offsetInsertion.intervalProfile.bandMap (offsetPair.r.bandMap t) =
    (d.insertionProfile true).bandMap t := by
  apply deep_inj true
  apply Subtype.ext
  rw [deep_true, deep_true, CollarProfile.bandMap_val, CollarProfile.bandMap_val,
      d.insertionProfile_east, contractProfile_apply, halfProfile_apply, endpoint]
  change 3/4 * ((d.val * (1/3 + 4/9 * t.val) + (d.val-1) + 1) / 2) =
    d.val/2 + d.val/6 * t.val
  ring

lemma insertionProfile_deep (t : Band) :
    d.quarter.val ≤ (deep true ((d.insertionProfile true).bandMap t)).val := by
  rw [deep_true, CollarProfile.bandMap_val, d.insertionProfile_east]
  refine le_trans ?_ (d.east.mono.monotone t.2.1.le)
  change d.val/4 ≤ d.east.lo
  rw [d.east_lo]
  linarith [d.pos]

lemma sideProfile_deep (t : Band) :
    d.quarter.val ≤ (deep true ((d.sideProfile true).bandMap t)).val := by
  refine (d.insertionProfile_deep t).trans ?_
  rw [deep_true, deep_true]
  exact contractProfile.mono ((halfProfile true).mono
      (CollarProfile.Before.lt d.insertionProfile_sideProfile t t).le)

end Depth

end

end OAI.Geometry.Skein.SeamNormalization
