import OAI.Geometry.ExoticSphere.Diagram.ChargeTruncation
import OAI.Geometry.ExoticSphere.Diagram.CoilCancellation
import OAI.Geometry.ExoticSphere.Diagram.FrameReplacement

/-!
Writhe contributions of framed graphs in a cylinder determine the evaluation shifts for a crossing
and its resolutions.
-/

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open Skein.Projection.Braid

structure FramedGraphs (e : Bool) (w : BarrelFrame) (f : Bool → ℝ → Skein.Euclidean 2) (a : ℝ) :
    Prop where
  pos : 0 < a
  support_iff (p) : p ∈ barrel → (p ∈ TangleCategory.support w ↔ ∃ b, normalCoords p = f b (axisCoord p))
  smoothAt (b x) : SmoothAt R (TangleCategory.Euclidean 2) (f b) x
  short (b x) : ‖f b x‖ < 1
  tie (x) : f false x 0 = f true x 0 ↔ x = 0
  under : f (!e) 0 1 < f e 0 1
  slope : deriv (fun x => f true x 0) 0 < deriv (fun x => f false x 0) 0
  normalFrameAt (b v) : pullFrame (B := ambientSpace) LocalCrossings.CylinderModel (graphTube (f b)) w ((0 : ℝ), 0) v = a • v.2

abbrev lines (f : Bool → ℝ → Skein.Euclidean 2) (b : Bool) (x : ℝ) : ℝ × ℝ :=
  (f b x 0, f b x 1)

namespace FramedGraphs
variable {f : Bool → ℝ → Skein.Euclidean 2} {a : ℝ} {w : BarrelFrame} {e : Bool}
  (h : FramedGraphs e w f a)
include h

lemma tie_iff (x : ℝ) (i j : Bool) :
    f i x 0 = f j x 0 ↔ i = j ∨ x = 0 := by
  cases i <;> cases j
  · simp
  · simp [h.tie]
  · rw [eq_comm, h.tie]; simp
  · simp

lemma lower (i j : Bool) :
    f i 0 1 < f j 0 1 ↔ i = (!e) ∧ j = e := by
  have t := h.under
  cases i <;> cases j <;> cases e <;> simp at * <;> linarith

lemma separate (x : ℝ) : Injective (fun i => lines f i x) := by
  intro i j eq
  rcases (h.tie_iff x i j).mp (congrArg Prod.fst eq) with k|rfl
  · exact k
  have k : f i 0 1 = f j 0 1 := congrArg Prod.snd eq
  have t := h.under
  cases i <;> cases j <;> try rfl
  all_goals cases e <;> simp at t <;> linarith

lemma diff (i x) : DifferentiableAt ℝ (lines f i) x := by
  have s := (h.smoothAt i x).comp_smoothMap (smoothAt_unzip _)
  exact ((((smoothAt_self_iff ..).mp s.fst).self_of_nhds).differentiableAt (by decide)).prodMk
    ((((smoothAt_self_iff ..).mp s.snd).self_of_nhds).differentiableAt (by decide))

lemma realizes_crossing : IsCrossing (lines f) ⟨0, 0, e⟩ false true where
  tie := ⟨by decide, (h.tie _).mpr rfl⟩
  unique {i j} t := by
    have n := t.ne
    cases i <;> cases j <;> simp_all
  slope_lt := h.slope
  card_left := by
    change {k | f k 0 0 < f false 0 0}.ncard = 0
    rw [show {k | f k 0 0 < f false 0 0} = ∅ from
      eq_empty_of_forall_notMem (fun k => not_lt_of_ge
        ((h.tie_iff 0 false k).mpr (.inr rfl)).le), ncard_empty]
  under_eq := by
    change decide (f false 0 1 < f true 0 1) = e
    simp only [h.lower]
    cases e <;> decide

lemma registry : Disk.Barrel.Strands w (lines f) [⟨0, 0, e⟩] where
  differentiable i x _ := h.diff i x
  injective x _ := h.separate x
  sorted := by simp
  crossings c m := by
    obtain rfl := List.mem_singleton.mp m
    exact ⟨show (0:ℝ) ∈ strandInterval by constructor <;> norm_num,
      _, _, h.realizes_crossing⟩
  complete x _ i j t := ⟨_, List.mem_singleton.mpr rfl,
    (((h.tie_iff x i j).mp t.eq).resolve_left t.ne).symm⟩
  track x k v := by
    constructor
    · rintro ⟨m, n⟩
      obtain ⟨i, p⟩ := (h.support_iff _ m).mp n
      exact ⟨i, congrArg zip2.symm p.symm⟩
    rintro ⟨i, rfl⟩
    have y : normalCoords (axisPoint x (lines f i x)) = f i x := zip2_eta _
    have m : axisPoint x (lines f i x) ∈ barrel :=
      ⟨abs_le.mpr k, by rw [y]; exact (h.short i x).le⟩
    exact ⟨m, (h.support_iff _ m).mpr ⟨i, y⟩⟩
  continuousOn i x _ := (h.diff i x).continuousAt.continuousWithinAt
  separate x _ := h.separate x

lemma rates : CrossingData w [(0, e)] := h.registry.crossingData

omit h in
abbrev midpoint (f : Bool → ℝ → Skein.Euclidean 2) (i : Bool) := axialPoint 0 (f i 0)

lemma bore_chooseColor (i : Bool) : midpoint f i ∈ bore :=
  ⟨by change |(0:ℝ)| < _; norm_num,
    by rw [midpoint,normalCoord_axialPoint]; exact h.short i 0⟩

lemma mem_chooseColor (i : Bool) : midpoint f i ∈ barrel ∩ TangleCategory.support w :=
  have k := bore_subset (h.bore_chooseColor i)
  ⟨k, (h.support_iff _ k).mpr ⟨i, normalCoord_axialPoint ..⟩⟩

lemma below : Below w (midpoint f (!e)) (midpoint f e) :=
  ⟨(h.mem_chooseColor _).1, (h.mem_chooseColor _).2, (h.mem_chooseColor _).1,
      (h.mem_chooseColor _).2,
    Prod.ext rfl ((h.tie_iff _ _ _).mpr (.inr rfl)), h.under⟩

lemma unique {p q} (k : Below w p q) : p = midpoint f (!e) ∧ q = midpoint f e := by
  obtain ⟨⟨x, y⟩, z⟩ := p
  obtain ⟨s, t⟩ := q
  obtain ⟨m, n, r, u, eq, l⟩ := k
  obtain rfl : s = (x, y) := eq.symm
  obtain ⟨i, g⟩ := (h.support_iff _ m).mp n
  obtain ⟨j, d⟩ := (h.support_iff _ r).mp u
  change zip2 (y, z) = f i x at g
  change zip2 (y, t) = f j x at d
  have a : f i x 1 < f j x 1 := by rw [← g,← d]; exact l
  obtain rfl := ((h.tie_iff x i j).mp (by rw [← g, ← d]; rfl)).resolve_left
    (fun e => a.ne (by rw [e]))

  obtain ⟨rfl, rfl⟩ := (h.lower _ _).mp a
  rw [midpoint, midpoint, ← g, ← d]; exact ⟨rfl, rfl⟩

omit h in
abbrev differential (f : Bool → ℝ → Skein.Euclidean 2) (i : Bool) :
    ModelSpace LocalCrossings.CylinderModel →L[ℝ] Solid :=
  derivAt LocalCrossings.CylinderModel ambientSpace (graphTube (f i)) ((0 : ℝ), 0)

omit h in
abbrev endpoint (f : Bool → ℝ → Skein.Euclidean 2) (i) := differential f i ((1 : ℝ), 0)

lemma frame_apply_derivative (i v) : w (midpoint f i) (differential f i v) = a • v.2 := by
  rw [midpoint, ← graphTube_core]
  exact h.normalFrameAt i v

lemma rises (i) : Rises spaceOrientation w (midpoint f i) (endpoint f i) := by
  have k := (graphTube_pos (h.smoothAt i)).pointwise ((0 : ℝ), 0)
  have y : OrientedIso ((tubular Manifold.Orientation.realOrientation).field ((0 : ℝ), 0))
      (spaceOrientation.field (midpoint f i)) (differential f i) := by
    rw [midpoint, ← graphTube_core]
    exact (LocalDiffeoAt.smoothAt k.regular).positive_iff.mp k
  let L : Skein.Euclidean 2 →L[ℝ] Skein.Euclidean 2 := a • ContinuousLinearMap.id ..
  have p : 0 < L.det := by
    change 0 < LinearMap.det (a • (LinearMap.id : Skein.Euclidean 2 →ₗ[ℝ] Skein.Euclidean 2))
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    exact pow_pos h.pos _
  rw [Rises, show ContinuousLinearMap.toSpanSingleton ℝ (endpoint f i) =
      (differential f i).comp (.inl ℝ ℝ (Skein.Euclidean 2)) from DFunLike.ext _ _ fun x => by
        change x • differential f i ((1 : ℝ), 0) = differential f i (x, 0)
        rw [← map_smul]; exact congrArg _ (Prod.ext (mul_one x) (smul_zero _))]
  rw [PositiveNormalForm.post_iff y,
    show (w (midpoint f i)).comp (differential f i) = L.comp (.snd ℝ ℝ (Skein.Euclidean 2)) from
      DFunLike.ext _ _ (h.frame_apply_derivative i)]
  exact (PositiveNormalForm.standard Manifold.Orientation.realOrientation (0 : ℝ)).adjust p

omit h in
abbrev dy (f : Bool → ℝ → Skein.Euclidean 2) (i) := deriv (fun x => f i x 0) 0

lemma lowerStrands_shadow (i) : (endpoint f i).1 = (1, dy f i) := by
  have s := LocalDiffeoAt.smoothAt ((graphTube_pos (h.smoothAt i)).regular ((0 : ℝ), 0))
  let y := fun x => f i x 0
  let z := fun x => f i x 1
  have j := (h.smoothAt i 0).comp_smoothMap (smoothAt_unzip _)
  have y' : SmoothAt R R y (0 : ℝ) := j.fst
  have z' : SmoothAt R R z (0 : ℝ) := j.snd
  erw [endpoint, differential, ← s.d_slice_left,
    show (fun x => graphTube (f i) (x, 0)) = (fun x => ((id x, y x), z x)) from
      funext (graphTube_core _)]
  erw [(smoothAt_id.pair y').d_pair z', smoothAt_id.d_pair y', d_id, d_self]
  rfl

lemma lowerStrands_kill (i) : w (midpoint f i) (endpoint f i) = 0 :=
  (h.frame_apply_derivative i _).trans (smul_zero _)

lemma frame_at_center (i) (v : Solid) (k : v.1.1 = 0) :
    w (midpoint f i) v = a • zip2 (v.2, -v.1.2) := by
  have eq := h.frame_apply_derivative i ((0 : ℝ), zip2 (v.2, -v.1.2))
  erw [differential, graphTube_d (h.smoothAt i), quarterTurn_apply] at eq; rw [zip2_fst, zip2_snd, neg_neg, ← k] at eq
  exact eq

lemma cog (i j) :
    wedge (w (midpoint f j) (endpoint f i)) (w (midpoint f j) Diagram.vertical) =
      a^2 * (dy f i - dy f j) := by
  have x : ((endpoint f i - endpoint f j).1.1) = 0 := by simp [h.lowerStrands_shadow]
  have w := h.frame_at_center j _ x
  rw [map_sub, h.lowerStrands_kill, sub_zero] at w
  rw [w, h.frame_at_center _ Diagram.vertical rfl]
  simp [wedge, Diagram.vertical, h.lowerStrands_shadow, zip2_fst, zip2_snd]
  ring

lemma marked_writhe : CrossingSign w (fun _ => 1) (midpoint f (!e)) (Disk.Matching.sign e) := by
  refine ⟨_, h.below, fun _ t => (h.unique t).2,
    h.bore_chooseColor _, h.bore_chooseColor _, _, h.rises _, ?_⟩
  rw [h.cog]
  dsimp only
  cases e
  · have n : a^2 * (dy f true - dy f false) < 0 :=
      mul_neg_of_pos_of_neg (pow_pos h.pos _) (sub_neg.mpr h.slope)
    rw [Bool.not_false, ite_eq_right (not_lt.mpr n.le)]
    exact ⟨n.ne, rfl⟩
  · have n : 0 < a^2 * (dy f false - dy f true) :=
      mul_pos (pow_pos h.pos _) (sub_pos.mpr h.slope)
    rw [Bool.not_true, ite_eq_left n]
    exact ⟨n.ne', rfl⟩

lemma crossing_writhe (k : TransverseBoundary w) (s : PositiveVertical w) :
    CrossingWritheCount w (fun _ => 1) (Disk.Matching.sign e) := by
  classical
  refine ⟨k, s, {midpoint f (!e)}, fun _ => Disk.Matching.sign e,
    fun _ _ t => Finset.mem_singleton.mpr (h.unique t).1,?_,by simp⟩
  simpa using h.marked_writhe

end FramedGraphs
end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open Disk.WritheRelations

lemma D_axle (p) : axisCoord (middleBox.place p) = middleBox.halfLength * axisCoord p := zero_add _

lemma middleBox_normal_coord (p) :
    normalCoords (middleBox.place p) = middleBox.radius • normalCoords p := by
  rw [middleBox.normalCoord_place, show horizontalNormal middleBox.lateralCenter = 0 from zip2_zero,
      zero_add]

namespace BendProfile
variable (m : BendProfile) (e : Bool)

abbrev rescaledStrand (b : Bool) (x : ℝ) :=
  middleBox.radius⁻¹ • m.twistedCenter e b (middleBox.halfLength * x)

lemma scale (b x) :
    middleBox.radius • m.rescaledStrand e b x = m.twistedCenter e b (middleBox.halfLength*x) :=
  smul_inv_smul₀ middleBox.radius_pos.ne' _

lemma text_smoothAt (b x) : SmoothAt R (TangleCategory.Euclidean 2) (m.rescaledStrand e b) x :=
  (smoothAt_const (B := R) _).smul
    (((smoothAt_const (B := R) _).mul smoothAt_id).comp_smoothMap (m.smoothAt_twistedCenter e b _))

lemma text_short (b x) : ‖m.rescaledStrand e b x‖ < 1 := by
  rw [rescaledStrand, norm_smul, m.norm_twistedCenter]
  norm_num [middleBox]

lemma text_support_iff (p) :
    m.crossingSupport e (middleBox.place p) ↔ ∃ b, normalCoords p = m.rescaledStrand e b
      (axisCoord p) := by
  rw [crossingSupport, D_axle, middleBox_normal_coord]
  apply exists_congr; intro b
  rw [← m.scale, smul_right_inj middleBox.radius_pos.ne']

lemma y_opposite (x) :
    m.rescaledStrand e false x 0 = -(m.rescaledStrand e true x 0) := by
  rw [rescaledStrand, rescaledStrand, show false = (!true) from rfl, m.twistedCenter_not, smul_neg]
  rfl

lemma text_tie (x) :
    m.rescaledStrand e false x 0 = m.rescaledStrand e true x 0 ↔ x = 0 := by
  rw [m.y_opposite, rescaledStrand, PiLp.smul_apply, smul_eq_mul]
  constructor
  · intro k
    have h : m.twistedCenter e true (middleBox.halfLength*x) 0 = 0 :=
      (mul_eq_zero_iff_left (inv_pos.mpr middleBox.radius_pos).ne').mp (by linarith)
    rcases lt_trichotomy x 0 with l|l|l
    · exact ((m.twistedCenter_left e _ (mul_neg_of_pos_of_neg middleBox.halfLength_pos l)).ne'
          h).elim
    · exact l
    · exact ((m.twistedCenter_right e _ (mul_pos middleBox.halfLength_pos l)).ne h).elim
  rintro rfl
  rw [mul_zero, (m.twistedCenter_zero ..).1, mul_zero, neg_zero]

lemma text_under : m.rescaledStrand e (!e) 0 1 < m.rescaledStrand e e 0 1 := by
  simp only [rescaledStrand, PiLp.smul_apply, smul_eq_mul, mul_zero, (m.twistedCenter_zero ..).2]
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr middleBox.radius_pos)
  cases e <;> norm_num [rowHeight, sideSign]

lemma text_slope :
    deriv (fun x => m.rescaledStrand e true x 0) 0 <
    deriv (fun x => m.rescaledStrand e false x 0) 0 := by
  let y := fun x => m.twistedCenter e true x 0
  have j (x) : DifferentiableAt ℝ y x :=
    (((smoothAt_self_iff ..).mp ((m.smoothAt_twistedCenter e true x).comp_smoothMap (smoothAt_unzip _)).fst).self_of_nhds).differentiableAt
      (by decide)
  have l :=
    (((j _).hasDerivAt.comp (0 : ℝ) ((hasDerivAt_id' _).const_mul middleBox.halfLength)).const_mul
        middleBox.radius⁻¹).deriv
  have k : deriv (fun x => m.rescaledStrand e true x 0) 0 < 0 := by
    apply l.trans_lt
    rw [mul_zero, mul_one]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr middleBox.radius_pos)
      (mul_neg_of_neg_of_pos (m.twistedCenter_deriv e) middleBox.halfLength_pos)
  rw [show (fun x => m.rescaledStrand e false x 0) = -(fun x => m.rescaledStrand e true x 0) from
    funext (m.y_opposite e), deriv.neg]
  exact k.trans (neg_pos.mpr k)

end BendProfile

abbrev middleRescale (p : ℝ × Skein.Euclidean 2) :=
  (middleBox.halfLength * p.1, middleBox.radius • p.2)

lemma press_key_zero : middleRescale (0, 0) = (0, 0) := Prod.ext (mul_zero _) (smul_zero _)

lemma smoothAt_key (p) :
    SmoothAt LocalCrossings.CylinderModel LocalCrossings.CylinderModel middleRescale p :=
  ((smoothAt_const (B := R) _).mul smoothAt_fst).pair ((smoothAt_const (B := R) _).smul
      smoothAt_snd)

lemma verticalVelocity_key (p v) :
    (derivAt LocalCrossings.CylinderModel LocalCrossings.CylinderModel middleRescale p v).2 =
      middleBox.radius • v.2 := by
  have s :
      SmoothAt LocalCrossings.CylinderModel (TangleCategory.Euclidean 2) Prod.snd p := smoothAt_snd
  let L : Skein.Euclidean 2 →L[ℝ] Skein.Euclidean 2 := middleBox.radius • ContinuousLinearMap.id ..
  erw [((smoothAt_const (B := R) middleBox.halfLength).mul smoothAt_fst).d_pair
      ((smoothAt_const (B := R) middleBox.radius).smul s),
    s.d_post L _, d_snd]
  rfl

lemma BendProfile.press_slopeRatio (m : BendProfile) (e b) :
    middleBox.place ∘ graphTube (m.rescaledStrand e b) = m.twistedTube e b ∘ middleRescale := by
  funext p
  apply extPoint
  · exact D_axle _
  change normalCoords (middleBox.place (axialPoint p.1 (m.rescaledStrand e b p.1 +
          quarterTurn p.2))) =
    normalCoords (axialPoint _ (m.twistedCenter e b (middleBox.halfLength*p.1) + quarterTurn (middleBox.radius • p.2)))
  rw [middleBox_normal_coord, normalCoord_axialPoint, normalCoord_axialPoint, smul_add, m.scale,
      map_smul]

variable {M : OpenManifold 3} {o : Orientation.Field M} {d : AttachedChart o}
  {s : ExteriorSupport d true} {m : BendProfile} {e : Bool}

namespace FrameReplacement
variable (r : FrameReplacement s m e)

abbrev band := d.middleChart.read r.framing

lemma verticalVelocity (b v) :
    pullFrame (B := ambientSpace) LocalCrossings.CylinderModel (graphTube (m.rescaledStrand e b))
      r.band ((0 : ℝ), 0) v =
      (10*middleBox.radius) • v.2 := by
  let t := graphTube (m.rescaledStrand e b)
  let z := ((0 : ℝ), (0 : Skein.Euclidean 2))
  have k : middleBox.place (t z) ∈ outerBox.interior := by
    change (middleBox.place ∘ graphTube (m.rescaledStrand e b)) z ∈ _
    rw [m.press_slopeRatio, comp_apply,
      show middleRescale z = _ from press_key_zero]
    exact ((m.realizes_tubes e).field b 0).mpr (by norm_num)
  have st : SmoothAt LocalCrossings.CylinderModel ambientSpace t z :=
    LocalDiffeoAt.smoothAt ((graphTube_pos (m.text_smoothAt e b)).regular z)
  have h :
      SmoothAt LocalCrossings.CylinderModel ambientSpace (m.twistedTube e b) (middleRescale z) := by
    rw [show middleRescale z = _ from press_key_zero]
    exact LocalDiffeoAt.smoothAt ((m.realizes_tubes e).pos b 0).regular
  erw [pullFrame_mono (d.chart.trace middleBox_within_outerBox r.framing k),
    st.pullFrame_comp (middleBox.smoothAt _), m.press_slopeRatio,
    ← (smoothAt_key _).pullFrame_comp h, pullFrame_eq, ContinuousLinearMap.comp_apply,
    show middleRescale z = _ from press_key_zero, r.twistedFrame.standardFrameAlong b 0
      (by norm_num),
    normalProjection_apply, verticalVelocity_key, mul_smul (10 : ℝ) middleBox.radius]

lemma framedGraphs : FramedGraphs e r.band (m.rescaledStrand e) (10*middleBox.radius) := by
  refine ⟨mul_pos (by norm_num) middleBox.radius_pos, ?_, m.text_smoothAt e, m.text_short e,
    m.text_tie e, m.text_under e, m.text_slope e, r.verticalVelocity⟩
  intro p h
  rw [band, AttachedChart.middleChart, d.chart.trace_supp middleBox_within_outerBox _ h,
    r.twistedFrame.support_iff _ (middleBox_within_outerBox ((middleBox.place_body p).mpr h)), m.text_support_iff]

lemma vertical : PositiveVertical r.band :=
  fun p h k =>
    d.chart.trace_vertical middleBox_within_outerBox _ h (r.twistedFrame.vertical _
        (middleBox_within_outerBox ((middleBox.place_body p).mpr h))
      ((d.chart.trace_supp middleBox_within_outerBox _ h).mp k))

lemma rates : CrossingData r.band [(0, e)] := r.framedGraphs.rates

lemma hem : d.middleChart.boundaryGerm (middlePort true) r.framing :=
  d.chart.hem_through middleBox_within_outerBox (middle_ordered true) coreBox.compact_body.isClosed
    coreBox_within_middleBox
    (fun _ k n => (s.type_originalFrame k).congr (r.replaces.read k n).symm)

abbrev diagram := ColoredLink.blueLink r.framing r.tidy

lemma writhe_eq : WritheCount d.middleChart r.diagram (Disk.Matching.sign e) := by
  left
  have g : weight r.diagram = fun _ => 1 :=
    funext fun x => ite_eq_right (fun h => h rfl)
  rw [show combinedFrame r.diagram = r.framing from add_zero _, g]
  exact r.framedGraphs.crossing_writhe (flies r.hem) r.vertical

lemma writheRelation_twist [T2Space M.X] : WritheRelation o r.diagram s.initial (Disk.Matching.sign e) := by
  simpa only [sub_zero] using WritheRelation.replaceInChart d.middleChart (m := r.diagram)
    (n := s.initial) ⟨r.replaces.germ, .rfl⟩ r.writhe_eq s.initial_writhe_zero

end FrameReplacement
end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open Disk.WritheRelations Disk.Matching

/-- Leaf with sign indexing the through strand. -/
abbrev skeinRelation : ResolutionRelation :=
  fun X e a p b => Leaf X.orientation (fun i => if i = e then a else b) p

variable {X : Manifold.Collars.OrientedManifold 3} {e : Bool} {a p b : Ribbon X.toOpenManifold}

lemma page (F : Realizability) (book : RealizesSplitTriple X e a p b) :
    skeinRelation X e a p b := by
  obtain ⟨c, m, v, sp⟩ := book
  obtain ⟨d, k, s, g⟩ := SplitThrough.exists_initialFrame ⟨v.throughLanes, sp⟩
  obtain ⟨t, tp⟩ := v.frameReplacement k (g true)
  obtain ⟨r, z, rb⟩ := v.reversedPatch k (g false)
  have eq : EqOn s.originalFrame t.framing d.middleChart.slotᶜ :=
    subset_of_mem_nhdsSet t.replaces.germ.symm
  refine ⟨e, t.framing, t.tidy, d.middleChart, middlePort true, tp, (middle_ordered true).signs,
    d.middleChart.tangle t.hem (fun _ _ => t.tidy.frameRegularity _), t.rates, t.vertical, ?_⟩
  intro i
  dsimp only
  by_cases h : i = e
  · subst i
    rw [ite_eq_left rfl, Coloring.smoothing_run]
    exact ⟨s.initial,_,g true,t.writheRelation_twist,(resolution_laws s).first, mirror_singleSlot eq (.refl _)⟩
  rw [ite_eq_right h, Coloring.smoothing, ite_eq_right (Ne.symm h)]
  refine ⟨r.correctedDiagram, _, rb, ?_, ResolutionLaws.second F (resolution_laws s) z,
      mirror_singleSlot eq (.refl _)⟩
  simpa using t.writheRelation_twist.trans r.writheRelation_corrected.symm

theorem skein_reduction (F : Realizability) : CrossingReduction skeinRelation :=
  reduction_to_split.mono (fun _ _ _ _ _ => page F)

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
