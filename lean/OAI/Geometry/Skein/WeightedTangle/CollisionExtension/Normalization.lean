import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.ChartRefinement
import OAI.Geometry.Skein.WeightedTangle.CollisionExtension.FrameCorrection

/-!
A smooth local normalization of two strands gives a positively oriented crossing chart with
controlled displacement.
-/

/-! Gauge adjustment at far ends of both trails. -/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

def cutoffData : CutoffData := Classical.choice cutoffData_exists

abbrev bounds : ChartBounds := cutoffData.toChartBounds

structure Normalization where
  radius : ℝ
  scaledOffset : ℝ
  frames : Bool → ℝ → FrameMap

structure AdmissibleNormalization (G : Normalization) : Prop where
  radius_pos : 0 < G.radius
  offset_bound : |G.scaledOffset| ≤ 1/4
  aligned (i : Bool) {x y} : |x| < 2 → |y| < 2 →
    (G.frames i x).inverse.comp (G.frames i y) ∈ bounds.admissible
  positiveInsertion (i : Bool) {x} : |x| < 2 → 0 < (G.frames i x).det

def scaledPoint (D : LinearChart M) (i : Bool) (x : ℝ) :=
  linePoint i D.offset (D.radius * x)

def normalization (w : Profile M) (D : LinearChart M) : Normalization :=
  ⟨D.radius,D.offset/D.radius,fun i x => if |x| < 2 then localFrame w D i (scaledPoint D i x) else unit⟩

namespace Normalization

def sectionMat (G : Normalization) (i : Bool) (x : ℝ) : FrameMap :=
  G.radius • (G.frames i x).comp (jacobian i G.scaledOffset x)

def frame (G : Normalization) (i : Bool) (x : ℝ) :=
  G.sectionMat i (cutoffData.clip x)

def frameCorrection (G : Normalization) (i : Bool) (x : ℝ) :=
  ratio i G.scaledOffset x (cutoffData.clip x)
    ((G.frames i x).inverse.comp (G.frames i (cutoffData.clip x)))

def framePair (G : Normalization) (x : ℝ) : FramePair :=
  (G.frameCorrection false x, G.frameCorrection true x)

lemma uniformChart (G : Normalization) (x i) :
    component (G.framePair x) i = G.frameCorrection i x := by
  cases i <;> rfl

end Normalization

lemma clip_in (x) : |cutoffData.clip x| < 2 :=
  lt_of_le_of_lt (cutoffData.limit x) (by norm_num)

lemma abs_offset_div_radius_le {D : LinearChart M} (h : RadiusControlsOffset D) :
    |D.offset/D.radius| ≤ 1/4 :=
  (by rw [abs_div,abs_of_pos h.radius]
      apply (div_le_iff₀ h.radius).mpr
      linarith [h.bounds])

lemma fits {e x} (h : |e| ≤ 1/4) (m : |x| < 2) :
    (e, x) ∈ limits :=
  ⟨abs_le.mp h, abs_le.mp m.le⟩

lemma tip_norm {e : ℝ} (h : |e| ≤ 1/4) (i x) :
    ‖Crossing.pos e i x‖ < 1 := by
  have a : dist (Crossing.pos e i x) 0 < 1 := pos_mem ⟨e, h⟩ i x
  rwa [dist_zero_right] at a

lemma scaled_base {D : LinearChart M} (h : RadiusControlsOffset D)
    {x} (m : |x| < 2) {v} (n : ‖v‖ ≤ 3) :
    D.radius • (straighten (D.offset/D.radius) x v, x) ∈ base bounds D := by
  change ‖D.radius • _‖ < bounds.radiusFactor * D.radius
  rw [norm_smul, Real.norm_of_nonneg h.radius.le, mul_comm]
  exact mul_lt_mul_of_pos_right
    (cutoffData.bound (fits (abs_offset_div_radius_le h) m) _ n) h.radius

lemma scaled_tip {D : LinearChart M} (h : RadiusControlsOffset D) (x i) :
    D.radius • (straighten (D.offset/D.radius) x (Crossing.pos (D.offset/D.radius) i x), x) =
      scaledPoint D i x := by
  rw [straighten_path]
  cases i <;> simp [scaledPoint, linePoint, shift, smul_add, smul_smul ]
  rw [mul_comm, div_mul_cancel₀ _ h.radius.ne']

lemma run_base {D : LinearChart M} (h : RadiusControlsOffset D) (i) {x} (m : |x| < 2) :
    scaledPoint D i x ∈ base bounds D := by
  rw [← scaled_tip h]
  exact scaled_base h m (le_trans (tip_norm (abs_offset_div_radius_le h) i x).le (by norm_num))

lemma run_onLine (D : LinearChart M) (i x) : OnLine i D.offset (scaledPoint D i x) := by
  rw [scaledPoint, OnLine, axialProjection_linePoint]

lemma normalization_line (w : Profile M) (D : LinearChart M) (i) {x} (m : |x| < 2) :
    (normalization w D).frames i x = localFrame w D i (scaledPoint D i x) :=
  ite_eq_left m

lemma ValidChart.admissibleNormalization {s : WeightedTangle.Site M}
    {t : ∀ i, WeightedTangle.Site (L i)}
    {x : Term X g t s} {D} (h : ValidChart bounds x D) :
    AdmissibleNormalization (normalization x.profile D) where
  radius_pos := h.radius
  offset_bound := abs_offset_div_radius_le h.toRadiusControlsOffset
  aligned i _ _ m n := by
    rw [normalization_line _ _ _ m, normalization_line _ _ _ n]
    exact h.agrees (run_base h.toRadiusControlsOffset i m) (run_base h.toRadiusControlsOffset i n)
      i (run_onLine ..) (run_onLine ..)
  positiveInsertion i _ m := by
    rw [normalization_line _ _ _ m]
    exact (positiveInsertion_iff ..).mp
      ((h.straightensAt (run_base h.toRadiusControlsOffset i m)).positiveFrame i (run_onLine ..))

lemma det_smul_pos {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a : ℝ} {f : E →L[ℝ] E}
    (h : 0 < a) (k : 0 < f.det) : 0 < (a • f).det := by
  change 0 < LinearMap.det (a • f.toLinearMap)
  rw [LinearMap.det_smul]
  exact mul_pos (pow_pos h _) k

namespace AdmissibleNormalization
variable {G : Normalization}

lemma frame_pos (h : AdmissibleNormalization G) (i x) : 0 < (G.frame i x).det := by
  rw [Normalization.frame, Normalization.sectionMat]
  apply det_smul_pos h.radius_pos
  rw [det_comp]
  exact mul_pos (h.positiveInsertion i (clip_in x)) (angle_pos ..)

lemma allowed (h : AdmissibleNormalization G) {x} (m : |x| < cutoffData.edge) : Permissible (G.framePair x) := by
  have n := m.trans_le cutoffData.long
  exact cutoffData.validAdjust (fits h.offset_bound n) m _ (fun i =>
    ⟨_, h.aligned i n (clip_in x), G.uniformChart x i⟩)

lemma framePair_eq_id (h : AdmissibleNormalization G) {x} (m : |x| ≤ 3/4) : G.framePair x = identityPair := by
  have s i : G.frameCorrection i x = unit := by
    rw [Normalization.frameCorrection,cutoffData.same m,(invert (h.positiveInsertion i (by linarith : |x| < 2))).inverse_comp_self]
    exact ratio_same i _ _
  exact Prod.ext (s _) (s _)

lemma uniformChart (h : AdmissibleNormalization G) {x} (m : |x| < 2) (i) :
    (G.sectionMat i x).comp (component (G.framePair x) i) = G.frame i x := by
  rw [G.uniformChart, Normalization.frameCorrection, ratio, Normalization.frame,
      Normalization.sectionMat, Normalization.sectionMat]
  have cancel {A : FrameMap} (l : 0 < A.det) y :
      A (A.inverse y) = y :=
    DFunLike.congr_fun (invert l).self_comp_inverse _
  ext1 y
  simp only [ContinuousLinearMap.comp_apply, smul_apply, cancel (angle_pos i _ x),
    cancel (h.positiveInsertion i m)]

end AdmissibleNormalization

structure NormalizationPlot (G : P → Normalization) : Prop where
  admissible (p) : AdmissibleNormalization (G p)
  radius : PlotScalar (fun p => (G p).radius)
  scaledOffset : PlotScalar (fun p => (G p).scaledOffset)
  frames (i) (p) {x : ℝ} : |x| < 2 → PlotAt R FrameSpace (fun q => (G q).frames i) p x

lemma scalar_div {f g : P → ℝ} (a : PlotScalar f) (b : PlotScalar g)
    (n : ∀ p, g p ≠ 0) :
    PlotScalar (fun p => f p / g p) := by
  intro p
  have c : SmoothAt (vec (ℝ × ℝ)) R (fun y => y.1 / y.2) (f p, g p) :=
    (smoothAt_self_iff ..).mpr (by
      filter_upwards [(continuous_snd.continuousAt (x := (f p, g p))).eventually
        (isOpen_ne.eventually_mem (n p))] with z m
      exact contDiffAt_fst.div contDiffAt_snd m)
  exact (PlotAt.prodVec (a p) (b p)).then_smoothGerm c

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)}

lemma UniformChart.normalization_plot {D} (h : UniformChart bounds x D) (a : Plot x) :
    NormalizationPlot (fun p => normalization (x p).profile (D p)) where
  admissible p := (h.validChart p).admissibleNormalization
  radius := h.scale
  scaledOffset := scalar_div h.offset h.scale (fun p => (h.validChart p).radius.ne')
  frames i p t m := by
    have b : PlotAt R ChartSpace (fun q => scaledPoint (D q) i) p t :=
      (h.offset.use.prodVec (h.scale.use.mul PlotAt.identityMap)).apply_smooth
        _ (linePoint_smooth i) ChartSpace.atlas.dim
    apply (h.localFrame_plot a b (run_base (h.validChart p).toRadiusControlsOffset i m)
      (i := i) (.of_forall fun _ => run_onLine ..)).congr
    filter_upwards [(continuous_snd.abs.continuousAt (x := (p, t))).eventually
      (gt_mem_nhds m)] with y e
    exact (normalization_line _ _ _ e).symm

lemma compose_mat {p : P} {x : ℝ} {f g : P → ℝ → FrameMap}
    (u : PlotAt R FrameSpace f p x) (v : PlotAt R FrameSpace g p x) :
    PlotAt R FrameSpace (fun q y => (f q y).comp (g q y)) p x :=
  (u.prodVec v).apply_smooth _ (contDiff_fst.clm_comp contDiff_snd) rfl

namespace NormalizationPlot
variable {G : P → Normalization}

lemma angle (h : NormalizationPlot G) (i p x) :
    PlotAt R FrameSpace (fun q u => jacobian i (G q).scaledOffset u) p x :=
  (h.scaledOffset.use.prodVec PlotAt.identityMap).apply_smooth _ (angle_smooth i) rfl

lemma clip (p : P) (x) :
    PlotAt R R (fun _ => cutoffData.clip) p x :=
  PlotAt.identityMap.apply_smooth _ cutoffData.smooth R.atlas.dim

lemma sectionMat (h : NormalizationPlot G) (i p) {x : ℝ} (m : |x| < 2) :
    PlotAt R FrameSpace (fun q => (G q).sectionMat i) p x :=
  h.radius.use.smul (compose_mat (h.frames i p m) (h.angle i p x))

lemma frame (h : NormalizationPlot G) (i p x) :
    PlotAt R FrameSpace (fun q => (G q).frame i) p x :=
  (h.sectionMat i p (clip_in x)).comp (A := R) (B := R) (C := FrameSpace)
    (f := fun _ => cutoffData.clip) (g := fun q => (G q).sectionMat i) (clip p x)

lemma diskEquivalence (h : NormalizationPlot G) (i p) {x : ℝ} (m : |x| < 2) :
    PlotAt R FrameSpace (fun q => (G q).frameCorrection i) p x :=
  compose_mat ((h.angle i p x).then_smoothGerm (inv_smoothGerm (angle_pos ..)))
    (compose_mat
      (compose_mat
        ((h.frames i p m).then_smoothGerm (inv_smoothGerm ((h.admissible p).positiveInsertion i m)))
        ((h.frames i p (clip_in x)).comp (clip p x)))
      ((h.angle i p _).comp (clip p x)))

lemma framePair (h : NormalizationPlot G) (p) {x : ℝ} (m : |x| < 2) :
    PlotAt R (vec FramePair) (fun q => (G q).framePair) p x :=
  (h.diskEquivalence false p m).prodVec (h.diskEquivalence true p m)

end NormalizationPlot

open scoped ContDiff

structure SmoothNormalization (G : Normalization) : Prop extends AdmissibleNormalization G where
  smooth (i) : ContDiff ℝ ∞ (G.frame i)

lemma NormalizationPlot.smoothNormalization {G : P → Normalization} (h : NormalizationPlot G) (p) :
    SmoothNormalization (G p) :=
  ⟨h.admissible p, fun i => contDiff_iff_contDiffAt.mpr fun x =>
    ((smoothAt_self_iff ..).mp (h.frame i p x).smoothGerm.self_of_nhds).self_of_nhds⟩

lemma tails (G : Normalization) (i) : ConstantNearEnds (G.frame i) cutoffData.depth :=
  fun t x e => congrArg (G.sectionMat i) (cutoffData.stop t x e)

open scoped Classical in
def Normalization.framing (G : Normalization) : Framing :=
  if h : SmoothNormalization G then
    ⟨G.frame, h.toAdmissibleNormalization.frame_pos, h.smooth, ⟨_, cutoffData.valid, tails G⟩⟩
  else Crossing.standardFraming

open scoped Classical in
def Normalization.displacement (G : Normalization) : Offset :=
  if h : AdmissibleNormalization G then ⟨_, h.offset_bound⟩ else plus

lemma AdmissibleNormalization.displace {G : Normalization} (h : AdmissibleNormalization G) :
    G.displacement.val = G.scaledOffset := by
  rw [Normalization.displacement, dite_eq_left h]

lemma SmoothNormalization.frame {G : Normalization} (h : SmoothNormalization G) :
    G.framing.frame = G.frame := by
  rw [Normalization.framing, dite_eq_left h]

lemma NormalizationPlot.calibrated {G : P → Normalization} (h : NormalizationPlot G) :
    FramingPlot (fun q => (G q).framing) where
  frame i p x := by simp only [(h.smoothNormalization _).frame]; exact h.frame i p x
  constantNearEnds := ⟨_, cutoffData.valid, fun p i => by rw [(h.smoothNormalization p).frame]; exact tails _ _⟩

lemma NormalizationPlot.displacement_plot {G : P → Normalization} (h : NormalizationPlot G) :
    OffsetPlot (fun q => (G q).displacement) := by
  simp only [OffsetPlot, (h.admissible _).displace]
  exact h.scaledOffset

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

lemma mem_disc {v : Plane} (m : ‖v‖ < 2) : v ∈ disc :=
  Metric.mem_closedBall.mpr (by simpa using m.le)

open scoped ContDiff

lemma straighten_diff (e x : ℝ) : Differentiable ℝ (straighten e x) :=
  (straighten_smooth.comp ((contDiff_const (c := (e, x))).prodMk contDiff_id)).differentiable
    (by simp)

def window : Set PortCoordinates := {v | ‖v.1‖ < 2 ∧ |v.2| < cutoffData.edge}

lemma window_open : IsOpen window :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

def Normalization.sliceMap (G : Normalization) (x : ℝ) : Plane → Plane :=
  straighten G.scaledOffset x ∘ adjust (G.framePair x) (G.scaledOffset, x)

def Normalization.flat (G : Normalization) (v : PortCoordinates) : PortCoordinates :=
  (G.sliceMap v.2 v.1, v.2)

def Normalization.rescaledChart (G : Normalization) (v : PortCoordinates) :=
  G.radius • G.flat v

namespace AdmissibleNormalization
variable {G : Normalization}

lemma halfGerm_inj (h : AdmissibleNormalization G) {x} (m : |x| < cutoffData.edge) :
    InjOn (G.sliceMap x) disc :=
  (straighten_injective ..).injOn.comp ((h.allowed m).inj (fits h.offset_bound
        (m.trans_le cutoffData.long)))
    (mapsTo_univ _ _)

lemma launch_inj (h : AdmissibleNormalization G) : InjOn G.rescaledChart window := by
  rintro ⟨a, x⟩ ⟨n, m⟩ ⟨b, y⟩ ⟨k, _⟩ g
  have e :=
    smul_right_injective _ h.radius_pos.ne' (show _ • G.flat (a, x) = _ • G.flat (b, y) from g)
  obtain rfl : x = y := congrArg Prod.snd e
  exact Prod.ext (h.halfGerm_inj m (mem_disc n) (mem_disc k) (congrArg Prod.fst e)) rfl

lemma halfGerm_det (h : AdmissibleNormalization G) {x} (m : |x| < cutoffData.edge)
    {v} (n : v ∈ disc) :
    0 < (fderiv ℝ (G.sliceMap x) v).det := by
  have a : ContDiff ℝ ∞ (adjust (G.framePair x) (G.scaledOffset, x)) :=
    adjust_apply contDiff_const contDiff_const contDiff_id
  rw [Normalization.sliceMap, fderiv_comp _ (straighten_diff ..) (a.differentiable (by simp) _),
    det_comp, straighten_det]
  exact mul_pos (stretchFactor_pos x)
    (h.allowed m _ (fits h.offset_bound (m.trans_le cutoffData.long)) _ n).2.1

lemma halfGerm_tip (h : AdmissibleNormalization G) (i x) :
    (G.sliceMap x (Crossing.pos G.scaledOffset i x), x) = linePoint i G.scaledOffset x ∧
    fderiv ℝ (G.sliceMap x) (Crossing.pos G.scaledOffset i x) =
      (jacobian i G.scaledOffset x).comp (component (G.framePair x) i) := by
  obtain ⟨u, d⟩ := adjust_tip (e := G.scaledOffset) (x := x) (h.framePair_eq_id) i
  unfold Normalization.sliceMap
  rw [comp_apply, u, fderiv_comp _ (straighten_diff ..) d.differentiableAt,
    u, d.fderiv]
  exact ⟨straighten_path .., rfl⟩

end AdmissibleNormalization

structure DifferentialCondition (G : Normalization) (v : PortCoordinates) : Prop where
  pos : Manifold.Orientation.PreservesOrientationAt chartOrientation chartOrientation G.rescaledChart v
  transverseInclusion_eq (z : Plane) :
    derivAt ChartSpace ChartSpace G.rescaledChart v (transverseInclusion z) = G.radius • transverseInclusion (fderiv ℝ (G.sliceMap v.2) v.1 z)

lemma block (G : Normalization) (v : PortCoordinates)
    (s : SmoothAt ChartSpace ChartSpace G.flat v) :
    ∃ q : PortCoordinates →L[ℝ] Plane,
      derivAt ChartSpace ChartSpace G.flat v = q.prod axialProjection ∧
      q.comp transverseInclusion = fderiv ℝ (G.sliceMap v.2) v.1 := by
  have r : ContDiffAt ℝ ∞ G.flat v := ((smoothAt_self_iff ..).mp s).self_of_nhds
  let proj := ContinuousLinearMap.fst ℝ Plane ℝ
  have a := ((proj.contDiff.comp_contDiffAt _ r).differentiableAt (by simp)).hasFDerivAt
  refine ⟨fderiv ℝ (proj ∘ G.flat) v, (d_self ..).trans
    (show fderiv ℝ G.flat v = _ from (a.prodMk axialProjection.hasFDerivAt).fderiv), ?_⟩
  have j : HasFDerivAt (fun z => (z, v.2)) transverseInclusion v.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const ..)
  exact (a.comp _ j).fderiv.symm

lemma AdmissibleNormalization.read {G : Normalization} (h : AdmissibleNormalization G) {v}
    (m : v ∈ window)
    (s : SmoothAt ChartSpace ChartSpace G.flat v) : DifferentialCondition G v := by
  obtain ⟨q, e, b⟩ := block G v s
  have d : derivAt ChartSpace ChartSpace G.rescaledChart v = G.radius • q.prod axialProjection :=
    (d_scale s G.radius).trans (congrArg (G.radius • ·) e)
  have u : SmoothAt ChartSpace ChartSpace G.rescaledChart v := (smoothAt_const (B := R) _).smul s
  refine ⟨u.positive_iff.mpr ?_, fun z => ?_⟩
  · rw [d]
    apply (OrientedIso.iff_pos ChartSpace.atlas.dim).mpr
    apply det_smul_pos h.radius_pos
    rw [det_block, b]
    exact h.halfGerm_det m.2 (mem_disc m.1)
  · rw [d, ← b]
    rfl

namespace NormalizationPlot
variable {G : P → Normalization} {p : P} {v : PortCoordinates}

lemma flat (h : NormalizationPlot G) (m : v ∈ window) :
    PlotAt ChartSpace ChartSpace (fun q => (G q).flat) p v := by
  have x : PlotAt ChartSpace R (fun _ z => z.2) p v :=
    PlotAt.identityMap.apply_smooth _ contDiff_snd _
  have y : PlotAt ChartSpace (TangleCategory.Euclidean 2) (fun _ z => z.1) p v :=
    PlotAt.identityMap.apply_smooth _ contDiff_fst _
  have e := h.scaledOffset.use.prodVec x
  have k := (h.framePair p (m.2.trans_le cutoffData.long)).comp x
  have ad :=
    (k.prodVec (e.prodVec y)).apply_smooth _ adjust_smooth (TangleCategory.Euclidean 2).atlas.dim
  have z := (e.prodVec ad).apply_smooth _ straighten_smooth (TangleCategory.Euclidean 2).atlas.dim
  have b := (z.prodVec x).apply_smooth id contDiff_id ChartSpace.atlas.dim
  exact b

lemma rescaledChart (h : NormalizationPlot G) (m : v ∈ window) :
    PlotAt ChartSpace ChartSpace (fun q => (G q).rescaledChart) p v :=
  h.radius.use.smul (h.flat m)

lemma read (h : NormalizationPlot G) (p) (m : v ∈ window) :
    DifferentialCondition (G p) v :=
  (h.admissible p).read m ((h.flat (p := p) m).smoothGerm.self_of_nhds)

end NormalizationPlot

lemma tip_window {d : Offset} {x} (m : |x| < cutoffData.edge) (i) :
    (Crossing.pos d.val i x, x) ∈ window :=
  ⟨(tip_norm d.prop i x).trans (by norm_num), m⟩

namespace ValidChart
variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {x : Term X g t s} {D : LinearChart M}

lemma launch_mem (h : ValidChart bounds x D) {v} (m : v ∈ window) :
    (normalization x.profile D).rescaledChart v ∈ base bounds D := by
  have n := m.2.trans_le cutoffData.long
  have j :=
    h.admissibleNormalization.allowed m.2 _ (fits h.admissibleNormalization.offset_bound n) _
      (mem_disc m.1)
  exact scaled_base h.toRadiusControlsOffset n j.1.le

lemma launch_tip (h : ValidChart bounds x D) (r : ℝ) (i) :
    (normalization x.profile D).rescaledChart (Crossing.pos
        (normalization x.profile D).displacement.val i r, r) =
      scaledPoint D i r := by
  set G := normalization x.profile D
  have b := scaled_tip h.toRadiusControlsOffset r i
  rw [straighten_path] at b
  rw [h.admissibleNormalization.displace]
  exact (congrArg (G.radius • ·) (h.admissibleNormalization.halfGerm_tip i r).1).trans b

lemma through (h : ValidChart bounds x D) {v} (m : v ∈ window) (i) :
    OnLine i D.offset ((normalization x.profile D).rescaledChart v) ↔
      v.1 = Crossing.pos (normalization x.profile D).displacement.val i v.2 := by
  have j : axialProjection ((normalization x.profile D).rescaledChart v) = D.radius * v.2 := rfl
  rw [OnLine, j, ← show scaledPoint D i v.2 = linePoint i D.offset _ from rfl,
    ← h.launch_tip _ i]
  exact ⟨fun a => congrArg Prod.fst
    (h.admissibleNormalization.launch_inj m (tip_window m.2 i) a),
    fun b => congrArg _ (Prod.ext b rfl)⟩

lemma chartFamilies (h : ValidChart bounds x D) {r} (m : |r| < cutoffData.edge) (i)
    (j : DifferentialCondition (normalization x.profile D)
      (Crossing.pos (normalization x.profile D).displacement.val i r, r)) :
    transverseFrame (TangleCategory.pullFrame ChartSpace (B := ChartSpace)
        (normalization x.profile D).rescaledChart (pulledFrame x.profile D (D.weights i)))
      (Crossing.pos (normalization x.profile D).displacement.val i r, r) =
      (normalization x.profile D).frame i r := by
  set G := normalization x.profile D
  have n := m.trans_le cutoffData.long
  rw [← h.admissibleNormalization.uniformChart n i]
  ext1 z
  change pulledFrame x.profile D (D.weights i) (G.rescaledChart _)
    (derivAt ChartSpace ChartSpace G.rescaledChart _ (transverseInclusion z)) =
    D.radius • G.frames i r (jacobian i G.scaledOffset r (component (G.framePair r) i z))
  rw [j.transverseInclusion_eq, map_smul, h.launch_tip, h.admissibleNormalization.displace]
  dsimp only [Prod.fst, Prod.snd]
  rw [(h.admissibleNormalization.halfGerm_tip i r).2, normalization_line _ _ _ n]
  rfl

end ValidChart
end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame Euclidean)
open _root_.CategoryTheory
variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Manifold.TangentOrientation Manifold.Cutting Crossing

namespace CollisionExtension
variable {X Y : Labels} {g : Prop}

structure CrossingChart (M : Manifold.Collars.CollaredPiece 2) where
  chart : PortCoordinates → M.inside.X
  weights : Bool → ℝ
  framing : Framing
  offset : Offset

def chartImage (d : CrossingChart M) : Set M.inside.X := d.chart '' window

structure CrossingChartPlot (d : P → CrossingChart M) : Prop where
  plot (p) {v} : v ∈ window → PlotAt ChartSpace (Inner M) (fun q => (d q).chart) p v
  key (p q) : (d p).weights = (d q).weights
  transverseFrame : FramingPlot (fun p => (d p).framing)
  offset : OffsetPlot (fun p => (d p).offset)

structure Fits {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    (x : Term X g t s) (d : CrossingChart M) : Prop where
  sort : Sorted d.weights
  inj : InjOn d.chart window
  pos {v} : v ∈ window → Manifold.Orientation.PreservesOrientationAt chartOrientation M.inside.orientation d.chart v
  free {y} : y ∈ chartImage d → outside x y
  support {v} (h : v ∈ window) (c) :
    x.profile c (d.chart v) ≠ 0 ↔ ∃ i, d.weights i = c ∧ v.1 = Crossing.pos d.offset.val i v.2
  jet {v} (h : v ∈ window) (i) :
    v.1 = Crossing.pos d.offset.val i v.2 →
    TangleCategory.pullFrame ChartSpace d.chart (x.profile (d.weights i)) v = (branch d.framing d.offset i).jet v.2

def normalize (w : Profile M) (D : LinearChart M) : CrossingChart M :=
  ⟨D.Chart ∘ (normalization w D).rescaledChart, D.weights, (normalization w D).framing,
      (normalization w D).displacement⟩

lemma CrossingChartPlot.const {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {x : Term X g t s} {d} (h : Fits x d) :
    CrossingChartPlot (fun _ : P => d) :=
  ⟨fun _ _ m => .const (LocalDiffeoAt.smoothAt (h.pos m).regular), fun _ _ => rfl,
    FramingPlot.const _, PlotVal.const _⟩

section
variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    {x : Term X g t s} {D : LinearChart M}

lemma ValidChart.chartImage (h : ValidChart bounds x D) :
    chartImage (normalize x.profile D) ⊆ zone bounds D :=
  fun _ ⟨_, m, e⟩ => ⟨_, h.launch_mem m, e⟩

lemma ValidChart.chart_pos (h : ValidChart bounds x D) {v} (m : v ∈ window)
    (j : DifferentialCondition (normalization x.profile D) v) :
    Manifold.Orientation.PreservesOrientationAt chartOrientation M.inside.orientation
      (normalize x.profile D).chart v :=
  j.pos.comp ((h.straightensAt (h.launch_mem m)).pos)

lemma ValidChart.spans (h : ValidChart bounds x D) {v} (m : v ∈ window) (c) :
    x.profile c ((normalize x.profile D).chart v) ≠ 0 ↔
      ∃ i, D.weights i = c ∧ v.1 = Crossing.pos (normalize x.profile D).offset.val i v.2 := by
  have t := h.straightensAt (h.launch_mem m)
  constructor
  · intro n
    obtain ⟨i, rfl⟩ := t.rest _ n
    exact ⟨i, rfl, (h.through m i).mp ((t.lines i).mp n)⟩
  · rintro ⟨i, rfl, e⟩
    exact (t.lines i).mpr ((h.through m i).mpr e)

lemma ValidChart.hereCenteredCollision (h : ValidChart bounds x D) {z} (e : CenteredCollision D z) :
    z ∈ CollisionExtension.chartImage (normalize x.profile D) := by
  refine ⟨_, tip_window (d := (normalization x.profile D).displacement)
    (show |(0:ℝ)| < cutoffData.edge from by simpa using zero_lt_one.trans cutoffData.short)
    false, ?_⟩
  simp only [normalize, comp_apply, h.launch_tip, scaledPoint, linePoint, e.1, shift,
    Bool.cond_false, mul_zero, zero_smul, add_zero]
  exact e.2

end

open scoped ContDiff

lemma jet_read (s : Crossing.Strand) (r) (w : Frame ChartSpace)
    (nice : RegularFrameAt ChartSpace w ((s.framedPoint r).y, r))
    (hit : ∀ᶠ t in 𝓝 r, w ((s.framedPoint t).y, t) ≠ 0)
    (frame : transverseFrame w ((s.framedPoint r).y, r) = (s.framedPoint r).frame) :
    w ((s.framedPoint r).y, r) = s.jet r := by
  apply ContinuousLinearMap.ext
  rintro ⟨v, t⟩
  change Plane at v
  change ℝ at t
  have u : SmoothAt R ChartSpace (fun y => ((s.framedPoint y).y, y)) r :=
    (smoothAt_self_iff ..).mpr (.of_forall fun _ => (s.smooth_position.prodMk contDiff_id).contDiffAt)
  have e := tangent u nice hit t
  have d : derivAt R ChartSpace (fun y => ((s.framedPoint y).y, y)) r =
      (s.slope r).prod (.id ℝ _) :=
    (d_self ..).trans
      (((s.smooth_position.differentiable (by simp) _).hasFDerivAt).prodMk (hasFDerivAt_id _)).fderiv
  rw [d] at e
  change w _ (s.slope r t, t) = _ at e
  change w _ (v, t) = (s.framedPoint r).frame (v - s.slope r t)
  rw [← frame]
  change _ = w _ (v - s.slope r t, (0 : ℝ))
  conv_lhs =>
    rw [show (v, t) = (v - s.slope r t, (0 : ℝ)) + (s.slope r t, t) by simp, map_add, e, add_zero]

variable {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)}

variable {D : P → LinearChart M}

lemma UniformChart.crossingChart (h : UniformChart bounds x D) (a : Plot x) :
    CrossingChartPlot (fun p => normalize (x p).profile (D p)) where
  plot p _ m :=
    have c := (h.prints p).plot ((h.validChart p).launch_mem m)
    c.comp (A := ChartSpace) (B := ChartSpace) (C := Inner M) (g := fun p => (D p).Chart)
      (f := fun p => (normalization (x p).profile (D p)).rescaledChart) ((h.normalization_plot a).rescaledChart m)
  key := h.key
  transverseFrame := (h.normalization_plot a).calibrated
  offset := (h.normalization_plot a).displacement_plot

lemma UniformChart.fits (h : UniformChart bounds x D) (a : Plot x) (p) :
    Fits (x p) (normalize (x p).profile (D p)) := by
  let G := normalization (x p).profile (D p)
  let d := normalize (x p).profile (D p)
  have b := h.validChart p
  have gp := h.normalization_plot a
  have pos v (m : v ∈ window) :
      Manifold.Orientation.PreservesOrientationAt chartOrientation M.inside.orientation d.chart v :=
    b.chart_pos m (gp.read p m)
  refine ⟨b.sorted, b.inj.comp b.admissibleNormalization.launch_inj (fun _ m => b.launch_mem m),
    fun m => pos _ m, fun m => b.free (b.chartImage m),
    fun m c => b.spans m c, ?_⟩
  rintro ⟨y, r⟩ m i e
  change y = Crossing.pos d.offset.val i r at e
  subst y
  let s := branch d.framing d.offset i
  have free := h.field_zone (b.chartImage ⟨_, m, rfl⟩)
  have f := Filament.pull ((h.crossingChart a).plot p m) (pos _ m)
    (a.filament free ((D p).weights i))
  refine jet_read s r _ f.regular ?_ ?_
  · filter_upwards [(continuous_abs.continuousAt (x := r)).eventually (gt_mem_nhds m.2)]
      with t e
    have n := tip_window (d := d.offset) e i
    exact (support_back (A := ChartSpace) (B := Inner M) (pos _ n).regular _).mpr
      ((b.spans n _).mpr ⟨i, rfl, rfl⟩)
  · have v := (gp.read p m).pos
    have sb := (LocalDiffeoAt.smoothAt (A := ChartSpace) (B := ChartSpace) v.regular).pullFrame_comp
      ((b.localDiffeoAt (b.launch_mem m)).smoothAt) ((x p).profile ((D p).weights i))
    have j : transverseFrame (pullFrame ChartSpace d.chart ((x p).profile ((D p).weights i)))
        (Crossing.pos d.offset.val i r, r) = G.frame i r :=
      (congrArg (fun l : PortCoordinates →L[ℝ] Plane => l.comp transverseInclusion) sb.symm).trans
        (b.chartFamilies m.2 i (gp.read p m))
    exact j.trans (congrFun (congrFun (gp.smoothNormalization p).frame.symm i) r)

end CollisionExtension

end

end OAI.Geometry.Skein.WeightedTangle
