import OAI.Geometry.Skein.WeightedTangle.PortAction.TubeSystems

/-!
A contraction of a port tube preserves the axial half-interval and has a smooth depth coordinate
near the boundary.
-/

/-! Normalizing cone coordinates. -/

namespace OAI.Geometry.Skein.WeightedTangle.PortAction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology FramedFamily
open PhasedTangle hiding ordinaryUnary
open TangleCategory (Frame support pullFrame)
open PortShape OAI.CategoryTheory.DG _root_.CategoryTheory Category

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra (Operation ObjectFamily Unary)
open PortCharts (All)
open OAI.CategoryTheory.DG.SubstitutionSystem

namespace TubeContraction
open ArcSubdivision (disk ambientOrientation transverseOrientation axisPoint)
open scoped ContDiff

abbrev ballChart : OpenPartialHomeomorph Plane Plane :=
  OpenPartialHomeomorph.univUnitBall

def radialContraction (s : Scale) (y : Plane) :=
  s.val • ballChart (s.val⁻¹ • y)

lemma radialContraction_bound (s : Scale) (y) : ‖radialContraction s y‖ < s.val := by
  rw [radialContraction, norm_smul, Real.norm_of_nonneg s.prop.1.le]
  exact mul_lt_of_lt_one_right s.prop.1
    (mem_ball_zero_iff.mp (ballChart.map_source (mem_univ _)))

lemma radialContraction_zero (s : Scale) : radialContraction s 0 = 0 := by
  simp [radialContraction, ballChart]

def inverseRadial (s : Scale) (y : Plane) :=
  s.val • ballChart.symm (s.val⁻¹ • y)

lemma inverseRadial_radialContraction (s : Scale) :
    LeftInverse (inverseRadial s) (radialContraction s) := by
  intro y
  rw [inverseRadial, radialContraction, inv_smul_smul₀ s.prop.1.ne',
    ballChart.left_inv (mem_univ _), smul_inv_smul₀ s.prop.1.ne']

lemma radialContraction_inj (s : Scale) : Injective (radialContraction s) :=
  (inverseRadial_radialContraction s).injective

lemma radialContraction_smooth (s : Scale) : ContDiff ℝ ∞ (radialContraction s) :=
  (OpenPartialHomeomorph.contDiff_univUnitBall.comp
    (contDiff_id.const_smul _)).const_smul _

lemma radialContraction_smoothGerm (s : Scale) (y) :
    SmoothAt ArcSubdivision.disk ArcSubdivision.disk (radialContraction s) y :=
  (smoothAt_self_iff ..).mpr (.of_forall fun _ => (radialContraction_smooth s).contDiffAt)

lemma inverseRadial_smoothGerm (s : Scale) (y) :
    SmoothAt ArcSubdivision.disk ArcSubdivision.disk (inverseRadial s) (radialContraction s y) := by
  have h (x : Plane) := contDiffAt_id (𝕜 := ℝ) (n:=∞) (x := x)
  have m : s.val⁻¹ • radialContraction s y ∈ disc := by
    rw [radialContraction, inv_smul_smul₀ s.prop.1.ne']
    exact ballChart.map_source (mem_univ _)
  apply (smoothAt_self_iff ..).mpr
  have j := ((h (radialContraction s y)).const_smul (s.val⁻¹)).continuousAt
  filter_upwards [j.eventually (Metric.isOpen_ball.eventually_mem m)] with x hx
  exact ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
    (Metric.isOpen_ball.mem_nhds hx)).comp x ((h x).const_smul _)).const_smul _

lemma radialContraction_here (s : Scale) (y) :
    LocalDiffeoAt ArcSubdivision.disk ArcSubdivision.disk (radialContraction s) y := by
  have d := (inverseRadial_smoothGerm s y).d_comp (radialContraction_smoothGerm s y)
  rw [show inverseRadial s ∘ radialContraction s = id from funext
      (inverseRadial_radialContraction s), d_id] at d
  refine (radialContraction_smoothGerm s y).localDiffeoAt_inj
    (LeftInverse.injective (fun x => DFunLike.congr_fun d.symm x)) rfl

lemma radialContraction_d (s : Scale) :
    derivAt ArcSubdivision.disk ArcSubdivision.disk (radialContraction s) 0 =
      derivAt ArcSubdivision.disk ArcSubdivision.disk id 0 := by
  let g (y : Plane) : ℝ := (√(1 + ‖s.val⁻¹ • y‖ ^ 2))⁻¹
  have e : radialContraction s = fun y => g y • id y := by
    funext y
    change s.val • g y • s.val⁻¹ • y = _
    rw [smul_comm s.val, smul_inv_smul₀ s.prop.1.ne']
    rfl
  have smooth : ContDiff ℝ ∞ g :=
    ((contDiff_const.add ((contDiff_norm_sq ℝ).comp
      (contDiff_id.const_smul _))).sqrt (fun _ => by dsimp; positivity)).inv
      (fun _ => by dsimp; positivity)
  have h : SmoothAt ArcSubdivision.disk R g 0 :=
    (smoothAt_self_iff ..).mpr (.of_forall fun _ => smooth.contDiffAt)
  erw [e, h.d_smul smoothAt_id]
  simp [g]
  rfl

lemma radialContraction_positive (s : Scale) :
    Manifold.Orientation.PreservesOrientation ArcSubdivision.transverseOrientation ArcSubdivision.transverseOrientation
      (radialContraction s) := by
  have p :=
    ArcSubdivision.positive_jet ((Manifold.Orientation.PreservesOrientation.identity
          ArcSubdivision.transverseOrientation).pointwise 0)
    (radialContraction_smoothGerm s 0) (radialContraction_zero s).symm (radialContraction_d s).symm
  exact Manifold.Orientation.positive_of fun y => p.extend (convex_univ :
      Convex ℝ (univ : Set Plane)).isPreconnected
    (fun x _ => radialContraction_here s x) (mem_univ _) (mem_univ y)

def depthScale (s : Scale) (y : Plane) := s.val * (1 - ‖y‖ ^ 2)

lemma depthScale_pos (s : Scale) {y} (hy : y ∈ disc) : 0 < depthScale s y :=
  mul_pos s.prop.1 (by nlinarith [mem_ball_zero_iff.mp hy, norm_nonneg y])

lemma depthScale_le (s : Scale) (y) : depthScale s y ≤ s.val :=
  mul_le_of_le_one_right s.prop.1.le (by nlinarith [sq_nonneg ‖y‖])

/-- Cone normalization. -/
def shrinkTube (s : Scale) (z : PortCoordinates) : PortCoordinates :=
  (radialContraction s z.1, depthScale s z.1 * z.2)

lemma flip_shrinkTube (s : Scale) (z) : shrinkTube s (inversion z) = inversion (shrinkTube s z) :=
  Prod.ext rfl (mul_neg ..)

lemma shrinkTube_inj (s : Scale) {z z' : PortCoordinates} (hz : z.1 ∈ disc)
    (e : shrinkTube s z = shrinkTube s z') :
    z = z' := by
  have h := radialContraction_inj s (congrArg Prod.fst e)
  have v : depthScale s z.1 * z.2 = depthScale s z'.1 * z'.2 := congrArg Prod.snd e
  rw [← h] at v
  exact Prod.ext h (mul_left_cancel₀ (depthScale_pos s hz).ne' v)

lemma shrinkTube_positive (s : Scale) {z : PortCoordinates} (hz : z.1 ∈ disc) :
    Manifold.Orientation.PreservesOrientationAt ArcSubdivision.ambientOrientation ArcSubdivision.ambientOrientation
      (shrinkTube s) z := by
  rcases z with ⟨y, t⟩
  let k (z : PortCoordinates) := depthScale s z.1 * z.2
  have h : ContDiff ℝ ∞ (depthScale s) :=
    contDiff_const.mul ((contDiff_const (c := (1 : ℝ))).sub (contDiff_norm_sq ℝ))
  have sk : SmoothAt PortSpace LineM k (y, t) :=
    (smoothAt_fst.post (depthScale s) h R.atlas.dim).smul smoothAt_snd

  have a :=
    (Manifold.Orientation.positiveAt_over_iff (u := ArcSubdivision.transverseOrientation)
        (v := Manifold.Orientation.realOrientation) (v' := Manifold.Orientation.realOrientation)
        sk).mpr
    (Manifold.Orientation.positiveAt_real (.of_forall fun _ => by unfold k; fun_prop)
      (by simpa [k] using depthScale_pos s hz))
  exact a.comp (((radialContraction_positive s).prod
        (Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.realOrientation)).pointwise _)

lemma shrinkTube_axis (s : Scale) {z : PortCoordinates} (hz : z.1 ∈ disc) :
    pullFrame PortSpace (B := PortSpace) (shrinkTube s) axis z = axis z := by
  rcases z with ⟨y, t⟩
  by_cases k : y = 0
  · subst y
    apply (ArcSubdivision.preservesTransverseFrame_back (LocalDiffeoAt.smoothAt
          (shrinkTube_positive s hz).regular)).mp
    refine ⟨radialContraction_zero s, ?_⟩
    have j :=
      (radialContraction_smoothGerm s _).d_comp (smoothAt_fst (z := ArcSubdivision.axisPoint t) (B := LineM))
    have i :=
      (smoothAt_id (A := ArcSubdivision.disk)).d_comp (smoothAt_fst (z := ArcSubdivision.axisPoint t) (B := LineM))
    erw [radialContraction_d] at j
    exact j.trans i.symm
  have m : (shrinkTube s (y, t)).1 ≠ 0 :=
    (radialContraction_zero s) ▸ (radialContraction_inj s).ne k
  rw [pullFrame, not_not.mp (mt ArcSubdivision.axis_support.mp m),
    not_not.mp (mt (ArcSubdivision.axis_support (z := (y, t))).mp k)]
  rfl

abbrev scaleAt (H : Topology.Prismᵒᵖ) (v : ScaleFamily) (p : stageProductParameter H v) :=
  v.scale (Topology.Prism.right p)

lemma scaleAt_plot (H : Topology.Prismᵒᵖ) (v : ScaleFamily) :
    PlotScalar (fun p => (scaleAt H v p).val) := by
  let f : v.span ⟶ Topology.Prism.interval :=
    ⟨fun z => ⟨_, Ioo_subset_Icc_self (v.scale z).prop⟩, v.pl⟩
  exact plotVal_coord.reindex (Topology.Prism.snd _ _ ≫ f)

lemma shrinkTube_plot {s : P → Scale} (h : PlotScalar (fun p => (s p).val)) (p : P) (z) :
    PlotAt PortSpace PortSpace (fun p => shrinkTube (s p)) p z := by
  have y : PlotAt PortSpace ArcSubdivision.disk (fun _ => Prod.fst) p z := .const smoothAt_fst
  have t : PlotAt PortSpace R (fun _ => Prod.snd) p z := .const smoothAt_snd
  have a := h.use (B := PortSpace) (p := p) (x := z)
  have b : SmoothAt R R (Inv.inv (α := ℝ)) (s p).val :=
    (smoothAt_self_iff ..).mpr ((eventually_ne_nhds (s p).prop.1.ne').mono
      fun _ hn => contDiffAt_id.inv hn)
  exact (a.smul (((a.then_smoothGerm b).smul y).apply_smooth ballChart
    OpenPartialHomeomorph.contDiff_univUnitBall ArcSubdivision.disk.atlas.dim)).pair
    ((a.mul (y.apply_smooth _ ((contDiff_const (c := (1 : ℝ))).sub (contDiff_norm_sq ℝ)) R.atlas.dim)).mul t)

/-- Closed working cylinder. -/
abbrev closedTube : Set PortCoordinates :=
  (Metric.closedBall (0 : Plane) 1) ×ˢ Icc (-1 : ℝ) 1

lemma closedTube_compact : IsCompact closedTube := (isCompact_closedBall _ _).prod isCompact_Icc

lemma tube_closed : tube fullInterval ⊆ closedTube :=
  prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self

lemma shrinkTube_smoothAlong {s : P → Scale} (h : PlotScalar (fun p => (s p).val)) :
    SmoothAlong PortSpace PortSpace (fun p => shrinkTube (s p))
      (PortAction.cylinder P closedTube) :=
  SmoothAlong.compact (zone_compact closedTube_compact) (fun _ _ => shrinkTube_plot h _ _)

/-- Bound on full cylinder. -/
lemma shrinkTube_bound (s : Scale) {z} (hz : z ∈ closedTube) :
    ‖shrinkTube s z‖ ≤ s.val := by
  have d : 0 ≤ depthScale s z.1 := mul_nonneg s.prop.1.le
    (by nlinarith [mem_closedBall_zero_iff.mp hz.1, norm_nonneg z.1])
  rw [Prod.norm_def]
  refine max_le (radialContraction_bound s _).le ?_
  change ‖depthScale s z.1 * z.2‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg d]
  exact (mul_le_of_le_one_right d (abs_le.mpr hz.2)).trans (depthScale_le s _)

lemma uniform {X : Type*} [TopologicalSpace X] {x : X}
    {p : P → X → Prop}
    (h : ∀ q, ∀ᶠ z in 𝓝 (q, x), p z.1 z.2) :
    ∀ᶠ y in 𝓝 x, ∀ q, p q y := by
  have s : univ ×ˢ {x} ⊆ interior {z | p z.1 z.2} := by
    rintro ⟨q, y⟩ ⟨_, e⟩
    obtain rfl : y = x := e
    exact mem_interior_iff_mem_nhds.mpr (h q)
  obtain ⟨_, m, _, o, u, v, k⟩ := generalized_tube_lemma
    (prism_compact P) isCompact_singleton isOpen_interior s
  exact (o.eventually_mem (v (mem_singleton x))).mono fun y b q =>
    show (q,y) ∈ {z | p z.1 z.2} from interior_subset (k ⟨u (mem_univ q),b⟩)

variable {H : Topology.Prismᵒᵖ}

lemma eventually_scale_lt (H : Topology.Prismᵒᵖ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, ∀ p, (scaleAt H v p).val < ε := by
  obtain ⟨r, h, a⟩ := exists_between (lt_min he zero_lt_one)
  rw [lt_min_iff] at a
  filter_upwards [ScaleFamily.eventually_scale_le ⟨r, h, a.2⟩] with v w p
  exact lt_of_le_of_lt (show (scaleAt H v p).val ≤ r from w _) a.1

abbrev varyingContraction (H : Topology.Prismᵒᵖ) (v : ScaleFamily) (p) := shrinkTube (scaleAt H v p)

abbrev basePt (H : Topology.Prismᵒᵖ) (v : ScaleFamily) := parameterProjection (H, v)

abbrev origin : PortCoordinates := (0, 0)

lemma uniform_contraction {p : H.unop → PortCoordinates → Prop}
    (h : ∀ q, ∀ᶠ z in 𝓝 (q, TubeContraction.origin), p z.1 z.2) :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, ∀ q, ∀ z ∈ closedTube,
      p (basePt H v q) (varyingContraction H v q z) := by
  obtain ⟨ε, he, a⟩ := Metric.eventually_nhds_iff.mp (uniform h)
  filter_upwards [eventually_scale_lt H he] with v k q z hz
  exact a ((dist_zero_right _).trans_lt ((shrinkTube_bound _ hz).trans_lt (k q))) _

lemma uniform_contraction_pair {p : H.unop → PortCoordinates → PortCoordinates → Prop}
    (h : ∀ q, ∀ᶠ z in 𝓝 (q, TubeContraction.origin, TubeContraction.origin), p z.1 z.2.1 z.2.2) :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, ∀ q, ∀ z ∈ closedTube, ∀ w ∈ closedTube,
      p (basePt H v q) (varyingContraction H v q z) (varyingContraction H v q w) := by
  obtain ⟨ε, he, a⟩ := Metric.eventually_nhds_iff.mp
    (uniform (p := fun t (z : PortCoordinates × PortCoordinates) => p t z.1 z.2) h)
  filter_upwards [eventually_scale_lt H he] with v k q z hz w hw
  refine a (y := (varyingContraction H v q z, varyingContraction H v q w)) ?_ _
  exact max_lt
    ((dist_zero_right _).trans_lt ((shrinkTube_bound _ hz).trans_lt (k q)))
    ((dist_zero_right _).trans_lt ((shrinkTube_bound _ hw).trans_lt (k q)))

abbrev halfTube (b : Bool) := tube (halfInterval b)

lemma halfTube_closed (b) : halfTube b ⊆ closedTube :=
  (tube_mono (halfInterval_fullInterval b)).trans tube_closed

lemma halfTube_open (b) : IsOpen (halfTube b) :=
  Metric.isOpen_ball.prod (by cases b <;> apply isOpen_Ioo)

def absoluteDepth (z : PortCoordinates) : HalfCollar :=
  (z.1, if h : |z.2| ∈ OpenUnit then ⟨_,h⟩ else
    ⟨1/2, by constructor <;> norm_num⟩)

lemma absoluteDepth_flip (z) : absoluteDepth (inversion z) = absoluteDepth z := by
  simp [absoluteDepth, inversion]

lemma absoluteDepth_depth {b} {z : PortCoordinates} (h : z.2 ∈ halfInterval b) :
    (absoluteDepth z).2.val = |z.2| := by
  have k : |z.2| ∈ OpenUnit := by
    cases b
    · rwa [abs_of_pos h.1]
    · rw [abs_of_neg h.2]
      exact ⟨neg_pos.mpr h.2, neg_lt.mp h.1⟩
  simp [absoluteDepth, k]

lemma absoluteDepth_inc (b) (w) : absoluteDepth (inc b w) = w := by
  have k := abs_of_pos w.2.prop.1
  cases b <;> simp [absoluteDepth, inc, k]

lemma inc_absoluteDepth {b} {z : PortCoordinates} (h : z.2 ∈ halfInterval b) :
    inc b (absoluteDepth z) = z := by
  rw [inc, absoluteDepth_depth h]
  cases b
  · rw [abs_of_pos h.1]; rfl
  · rw [abs_of_neg h.2, neg_neg]; rfl

lemma shrinkTube_fullInterval (s : Scale) {z} (hz : z ∈ closedTube) :
    (shrinkTube s z).2 ∈ fullInterval :=
  abs_lt.mp ((norm_snd_le (shrinkTube s z)).trans_lt ((shrinkTube_bound s hz).trans_lt s.prop.2))

lemma shrinks_half (s : Scale) {b z} (hz : z ∈ halfTube b) :
    (shrinkTube s z).2 ∈ halfInterval b := by
  have h := shrinkTube_fullInterval s (halfTube_closed b hz)
  cases b
  · exact ⟨mul_pos (depthScale_pos s hz.1) hz.2.1, h.2⟩
  · exact ⟨h.1, mul_neg_of_pos_of_neg (depthScale_pos s hz.1) hz.2.2⟩

lemma halfInterval_halfGerm {p : H.unop → HalfCollar → Prop}
    (h : ∀ q, ∀ᶠ z in halfGerm q, p z.1 z.2)
    (b : Bool) :
    ∀ᶠ v in ScaleFamily.smallScaleFilter, ∀ q, ∀ z ∈ halfTube b,
      p (basePt H v q) (absoluteDepth (varyingContraction H v q z)) := by
  have j (q) :
      ∀ᶠ z in 𝓝 (q, TubeContraction.origin), z.2.2 ∈ halfInterval b →
        p z.1 (absoluteDepth z.2) := by
    have f : ∀ᶠ z in halfGerm q, p z.1 (absoluteDepth (inc b z.2)) := by simpa only [absoluteDepth_inc] using h q
    filter_upwards [halfGerm_visit (r := fun z => p z.1 (absoluteDepth z.2)) b f] with z a w
    cases b
    · exact a w.1
    · exact a w.2
  exact (uniform_contraction (H := H) (p := fun q z => z.2 ∈ halfInterval b → p q (absoluteDepth z))
      j).mono
    fun _ k q z hz => k q z (halfTube_closed b hz) (shrinks_half _ hz)

lemma absoluteDepth_smoothGerm {b} {z : PortCoordinates} (h : z.2 ∈ halfInterval b) :
    SmoothAt PortSpace HalfSpace absoluteDepth z := by
  have r := inc_here b (absoluteDepth z)
  have e := r.localDiffeoAt_inv.smoothAt
  have k := r.right
  rw [inc_absoluteDepth h] at e k
  refine e.congr ?_
  filter_upwards [k] with y hy
  exact (absoluteDepth_inc b _).symm.trans (congrArg _ hy)

lemma absoluteDepth_smoothAlong (b) (H : Topology.Prismᵒᵖ) (v : ScaleFamily) :
    SmoothAlong PortSpace HalfSpace (fun p => absoluteDepth ∘ varyingContraction H v p)
      (PortAction.cylinder _ (halfTube b)) := by
  have h : SmoothAlong PortSpace HalfSpace (fun _ : stageProductParameter H v => absoluteDepth)
      {z | z.2.2 ∈ halfInterval b} :=
    .const fun _ hz => absoluteDepth_smoothGerm (b := b) hz
  exact ((shrinkTube_smoothAlong (scaleAt_plot H v)).mono
    (fun _ hz => halfTube_closed b hz)).trans
    h (fun _ hz => shrinks_half _ hz)

end TubeContraction

end

end OAI.Geometry.Skein.WeightedTangle.PortAction
