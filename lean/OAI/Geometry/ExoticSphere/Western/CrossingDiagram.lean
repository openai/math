import OAI.Geometry.ExoticSphere.Western.RoundedCaps
import OAI.Geometry.ExoticSphere.Western.TorusShear

/-!
The six arcs between four endpoints realize the crossing and its two smoothings in a common chart.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Western.ThroughLinks.CrossingChart
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Skein.FramedFamily Skein.FramedCurve
open Manifold.Surface (smoothCircle)

open Diagram

/-! ## Parameters -/

def margin : Interval := ⟨-0.05, 1.05, by norm_num⟩

def verticalRange : Interval := ⟨-0.575, 0.4, by norm_num⟩

lemma margin_sub : seg ⊆ margin.op :=
  Icc_subset_Ioo (by norm_num [margin]) (by norm_num [margin])

structure Height (f : ℝ → ℝ) : Prop where
  smoothAt (t) : SmoothAt R R f t
  value : MapsTo f seg verticalRange.op

structure Crossing where
  center : ℝ
  halfWidth : ℝ
  transitionWidth : ℝ
  deep : stepRadius ≤ transitionWidth
  wide : transitionWidth < halfWidth
  pos : Bool
  heightA : ℝ
  heightB : ℝ
  heightC : ℝ
  heightD : ℝ
  heightAC : ℝ → ℝ
  heightBD : ℝ → ℝ
  valid_heightAC : Height heightAC
  valid_heightBD : Height heightBD
  heightAC_zero : heightAC 0 = heightA
  heightAC_one : heightAC 1 = heightC
  heightBD_zero : heightBD 0 = heightB
  heightBD_one : heightBD 1 = heightD
  «over» : if pos then heightBD (1/2) < heightAC (1/2) else heightAC (1/2) < heightBD (1/2)
  transition : ℝ → ℝ
  monotoneTransition : MonotoneTransition transition
  tails : Tails transition transitionWidth 0 1
  torusMap : ℝ → ℝ → Torus

def interpolate (a b t : ℝ) := Diagram.mix t a b

lemma interpolate_height {a b} (ha : a ∈ verticalRange.op) (hb : b ∈ verticalRange.op) :
    Height (interpolate a b) :=
  ⟨fun _ => mix_smoothAt smoothAt_id (smoothAt_const _) (smoothAt_const _),
    fun _ ht => mix_convex (convex_Ioo _ _) ht ha hb⟩

lemma interpolate0 (a b) : interpolate a b 0 = a := by simp [interpolate, Diagram.mix]

lemma interpolate1 (a b) : interpolate a b 1 = b := by simp [interpolate, Diagram.mix]

namespace Crossing
variable (r : Crossing)

lemma valid_heightA : r.heightA ∈ verticalRange.op :=
  r.heightAC_zero ▸ r.valid_heightAC.value seg_zero

lemma valid_heightB : r.heightB ∈ verticalRange.op :=
  r.heightBD_zero ▸ r.valid_heightBD.value seg_zero

lemma valid_heightC : r.heightC ∈ verticalRange.op :=
  r.heightAC_one ▸ r.valid_heightAC.value seg_one

lemma valid_heightD : r.heightD ∈ verticalRange.op :=
  r.heightBD_one ▸ r.valid_heightBD.value seg_one

lemma stepRadius_lt_width : stepRadius ≤ r.halfWidth := r.deep.trans r.wide.le

lemma halfWidth_pos : 0 < r.halfWidth := stepRadius_pos.trans_le r.stepRadius_lt_width

def band : Interval :=
  ⟨r.center-r.halfWidth, r.center+r.halfWidth, by linarith [r.halfWidth_pos]⟩

lemma band_cl {s} : s ∈ r.band.cl ↔ |s-r.center| ≤ r.halfWidth := by
  rw [abs_le]
  constructor <;> rintro ⟨l, u⟩ <;> dsimp [band] at * <;> constructor <;> linarith

lemma band_op {s} : s ∈ r.band.op ↔ |s-r.center| < r.halfWidth := by
  rw [abs_lt]
  constructor <;> rintro ⟨l, u⟩ <;> dsimp [band] at * <;> constructor <;> linarith

def prism : Prism := ⟨margin, r.band, verticalRange⟩

def chart (x : Solid) : NodeCoordinates := (r.torusMap x.1.1 x.2, x.1.2)

structure CompatibleFrame (v : NodeCoordinates → ModelSpace node) : Prop where
  range : r.band.cl ⊆ Icc (-1) 1
  positive : ∀ x ∈ r.prism.block, Manifold.Orientation.PreservesOrientationAt spaceOrientation nodeOrientation r.chart x
  inj : InjOn r.chart r.prism.block
  high : ∀ x ∈ r.prism.block, derivAt ambientSpace node r.chart x Diagram.vertical = v (r.chart x)

def region : Set Solid := {x | x.1.2 ∈ r.band.cl}

def InChart (x : Solid) := x.1.1 ∈ seg ∧ x.2 ∈ verticalRange.op

structure EmbeddedStrand (a : ℝ → Solid) : Prop where
  smoothAt (t) : SmoothAt R ambientSpace a t
  imm (t) : ImmersionAt R floorPlane (shadow a) t
  inj : Injective (shadow a)
  inChart (t) : InChart (a t)
  mem_closedBox (t) : (a t).1.2 ∈ r.band.cl ↔ |t| ≤ r.halfWidth
  mem_openBox (t) : (a t).1.2 ∈ r.band.op ↔ |t| < r.halfWidth

lemma forward : |r.halfWidth| = r.halfWidth := abs_of_pos r.halfWidth_pos

lemma backward : |-r.halfWidth| = r.halfWidth := by rw [abs_neg,r.forward]

variable {r} {a b : ℝ → Solid} {w v : ℝ}

lemma width_ne (hw : |w| = r.halfWidth) : w ≠ 0 :=
  abs_pos.mp (hw.symm ▸ r.halfWidth_pos)

lemma EmbeddedStrand.elbow (ha : r.EmbeddedStrand a) (hw : |w| = r.halfWidth) :
    r.prism.Elbow (a ∘ widthParam w) where
  smooth _ _ := (ha.smoothAt _).comp (widthParam_imm (width_ne hw) _).smoothAt
  flat := ⟨fun _ _ => (ha.imm _).comp (widthParam_imm (width_ne hw) _),
    (ha.inj.comp (widthParam_inj (width_ne hw))).injOn⟩
  maps _ ht := ⟨margin.sub (margin_sub (ha.inChart _).1),
    (ha.mem_closedBox _).mpr ((widthParam_le w ht).trans hw.le)⟩
  inner _ ht := ⟨margin_sub (ha.inChart _).1,
    (ha.mem_openBox _).mpr ((widthParam_lt (width_ne hw) ht).trans_le hw.le)⟩
  left h := by
    have := (ha.mem_openBox _).mp h.2
    rw [widthParam_zero, abs_neg, hw] at this
    exact lt_irrefl _ this
  right h := by
    have := (ha.mem_openBox _).mp h.2
    rw [widthParam_one, hw] at this
    exact lt_irrefl _ this
  height _ _ := (ha.inChart _).2

lemma EmbeddedStrand.trace (ha : r.EmbeddedStrand a) (hw : |w| = r.halfWidth) :
    (a ∘ widthParam w) '' seg = range a ∩ r.region := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨_, rfl⟩, (ha.mem_closedBox _).mpr ((widthParam_le w ht).trans hw.le)⟩
  rintro _ ⟨⟨u, rfl⟩, hu⟩
  obtain ⟨t, ht, rfl⟩ := widthParam_surj (width_ne hw) (((ha.mem_closedBox _).mp hu).trans hw.ge)
  exact ⟨t, ht, rfl⟩

lemma EmbeddedStrand.pair (ha : r.EmbeddedStrand a) (hb : r.EmbeddedStrand b) (hw : |w| = r.halfWidth) (hv : |v| = r.halfWidth) :
    ((a ∘ widthParam w) '' seg ∪ (b ∘ widthParam v) '' seg) = (range a ∪ range b) ∩ r.region := by
  rw [ha.trace hw, hb.trace hv, union_inter_distrib_right]

lemma EmbeddedStrand.pair' (ha : r.EmbeddedStrand a) (hb : r.EmbeddedStrand b) (hw : |w| = r.halfWidth) (hv : |v| = r.halfWidth) :
    ((a ∘ widthParam w) '' seg ∪ (b ∘ widthParam v) '' seg) = (range b ∪ range a) ∩ r.region := by
  rw [ha.pair hb hw hv, union_comm]

lemma EmbeddedStrand.inChartₛ (ha : r.EmbeddedStrand a) : range a ⊆ {x | InChart x} := by
  rintro _ ⟨_, rfl⟩
  exact ha.inChart _

lemma sep (h : ∀ t u, shadow a t ≠ shadow b u) (w v) :
    Disjoint (shadow (a ∘ widthParam w) '' seg) (shadow (b ∘ widthParam v) '' seg) := by
  rw [disjoint_left]
  rintro _ ⟨_, _, rfl⟩ ⟨_, _, e⟩
  exact h _ _ e.symm

variable (r)

/-- Graph strand. -/
def strand (x h : ℝ → ℝ) (t : ℝ) : Solid := ((x (smoothStep t), r.center+t), h (smoothStep t))

lemma whole_strand {x h : ℝ → ℝ} (sx : ∀ t, SmoothAt R R x t)
    (mx : MapsTo x seg seg) (hh : Height h) :
    r.EmbeddedStrand (r.strand x h) where
  smoothAt _ := (((sx _).comp (smoothStep_smoothAt _)).pair (imm_add _ _).smoothAt).pair
    ((hh.smoothAt _).comp (smoothStep_smoothAt _))
  imm t := (imm_add r.center t).of_comp
    (((sx _).comp (smoothStep_smoothAt _)).pair (imm_add _ _).smoothAt) smoothAt_snd
  inj _ _ e := add_left_cancel (congrArg Prod.snd e)
  inChart _ := ⟨mx (smoothStep_seg _), hh.value (smoothStep_seg _)⟩
  mem_closedBox _ := by rw [r.band_cl]; simp [strand]
  mem_openBox _ := by rw [r.band_op]; simp [strand]

/-- Arch strand. -/
def capStrand (e : ℝ) (x h : ℝ → ℝ) (t : ℝ) : Solid :=
  ((x t, capHeight r.center e t), h (x t))

lemma whole_capStrand {e} (he : Sign e) {x h : ℝ → ℝ} (hx : MonotoneTransition x) (hh : Height h) :
    r.EmbeddedStrand (r.capStrand e x h) where
  smoothAt _ := ((hx.smoothAt _).pair (capHeight_smoothAt ..)).pair ((hh.smoothAt _).comp (hx.smoothAt _))
  imm t := by
    change ℝ at t
    rcases lt_or_ge |(t:ℝ)| stepRadius with lt|ge
    · exact ImmersionAt.of_comp (g := Prod.fst) (hx.imm lt) ((hx.smoothAt _).pair
          (capHeight_smoothAt ..)) smoothAt_fst
    · exact (capHeight_imm he r.center ge).of_comp ((hx.smoothAt _).pair (capHeight_smoothAt ..))
        smoothAt_snd
  inj _ _ E := hx.pair_inj he (congrArg Prod.fst E) (congrArg Prod.snd E)
  inChart _ := ⟨hx.seg _, hh.value (hx.seg _)⟩
  mem_closedBox _ := by dsimp [capStrand]; rw [r.band_cl, capHeight_gap he, roundedAbs_le r.stepRadius_lt_width]
  mem_openBox _ := by dsimp [capStrand]; rw [r.band_op, capHeight_gap he, roundedAbs_lt r.stepRadius_lt_width]

/-! ## Six whole arcs -/

def ac := r.strand id r.heightAC

def bd := r.strand (fun t => 1-t) r.heightBD

def ad := r.strand (fun _ => 0) (interpolate r.heightA r.heightD)

def bc := r.strand (fun _ => 1) (interpolate r.heightB r.heightC)

def ab := r.capStrand (-1) smoothStep (interpolate r.heightA r.heightB)

def dc := r.capStrand 1 r.transition (interpolate r.heightD r.heightC)

lemma ac_ok : r.EmbeddedStrand r.ac :=
  r.whole_strand (fun _ => smoothAt_id) (mapsTo_id _) r.valid_heightAC

lemma bd_ok : r.EmbeddedStrand r.bd :=
  r.whole_strand (fun _ => (smoothAt_const (B := R) (1 : ℝ)).sub smoothAt_id)
    (fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩) r.valid_heightBD

lemma ad_ok : r.EmbeddedStrand r.ad :=
  r.whole_strand (fun _ => smoothAt_const _) (fun _ _ => seg_zero)
    (interpolate_height r.valid_heightA r.valid_heightD)

lemma bc_ok : r.EmbeddedStrand r.bc :=
  r.whole_strand (fun _ => smoothAt_const _) (fun _ _ => seg_one)
    (interpolate_height r.valid_heightB r.valid_heightC)

lemma ab_ok : r.EmbeddedStrand r.ab :=
  r.whole_capStrand sign_neg_one smoothStep_monotoneTransition
    (interpolate_height r.valid_heightA r.valid_heightB)

lemma dc_ok : r.EmbeddedStrand r.dc :=
  r.whole_capStrand sign_one r.monotoneTransition (interpolate_height r.valid_heightD
      r.valid_heightC)

lemma through_sep (t u) : shadow r.ad t ≠ shadow r.bc u :=
  fun e => zero_ne_one (congrArg Prod.fst e : (0 : ℝ) = 1)

lemma switch_sep (t u) : shadow r.ab t ≠ shadow r.dc u :=
  fun e => ((capHeight_minus r.center t).trans (capHeight_plus r.center u)).ne (congrArg Prod.snd e)

lemma through_ends :
    r.ad (-r.halfWidth) = r.ac (-r.halfWidth) ∧ r.ad r.halfWidth = r.bd r.halfWidth ∧
    r.bc (-r.halfWidth) = r.bd (-r.halfWidth) ∧ r.bc r.halfWidth = r.ac r.halfWidth := by
  simp [ad, ac, bd, bc, strand, smoothStep_left (neg_le_neg r.stepRadius_lt_width),
      smoothStep_right r.stepRadius_lt_width,
    interpolate0, interpolate1, r.heightAC_zero, r.heightAC_one, r.heightBD_zero, r.heightBD_one]

lemma switch_ends :
    r.ab (-r.halfWidth) = r.ac (-r.halfWidth) ∧ r.ab r.halfWidth = r.bd (-r.halfWidth) ∧
    r.dc (-r.halfWidth) = r.bd r.halfWidth ∧ r.dc r.halfWidth = r.ac r.halfWidth := by
  simp [ab, ac, bd, dc, strand, capStrand, smoothStep_left (neg_le_neg r.stepRadius_lt_width),
      smoothStep_right r.stepRadius_lt_width,
    interpolate0, interpolate1, r.heightAC_zero, r.heightAC_one, r.heightBD_zero, r.heightBD_one, capHeight, roundedAbs_neg, roundedAbs_right r.stepRadius_lt_width,
    r.tails.left _ (neg_le_neg r.wide.le), r.tails.right _ r.wide.le]

/-! ## Crossing check -/

lemma cross_iff (hw : |w| = r.halfWidth) (hv : |v| = r.halfWidth) (t u) :
    shadow (r.ac ∘ widthParam w) t = shadow (r.bd ∘ widthParam v) u ↔
      t = 1/2 ∧ u = 1/2 := by
  change (smoothStep (widthParam w t), r.center + widthParam w t) =
    (1 - smoothStep (widthParam v u), r.center + widthParam v u) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨e, k⟩
    have s := add_left_cancel k
    rw [← s] at e
    have p := smoothStep_monotoneTransition.resolve stepRadius_center (show smoothStep 0 = smoothStep (widthParam w t) by rw [smoothStep_zero]; linarith)
    exact ⟨widthParam_inj (width_ne hw) (by rw [widthParam_mid, p]), widthParam_inj (width_ne hv)
        (by rw [widthParam_mid, p, s])⟩
  · rintro ⟨rfl, rfl⟩
    rw [widthParam_mid, widthParam_mid, smoothStep_zero]
    norm_num

lemma ac_z (w) : ((r.ac ∘ widthParam w) (1/2)).2 = r.heightAC (1/2) := by
  simp only [comp_apply, widthParam_mid, ac, strand, smoothStep_zero]

lemma bd_z (w) : ((r.bd ∘ widthParam w) (1/2)).2 = r.heightBD (1/2) := by
  simp only [comp_apply, widthParam_mid, bd, strand, smoothStep_zero]

lemma smoothStep_widthParam (w) :
    HasDerivAt (smoothStep ∘ widthParam w) (deriv smoothStep 0 * (2*w)) (1/2) :=
  (by rw [widthParam_mid w]; exact (smoothStep_smooth.differentiable (by simp) _).hasDerivAt :
    HasDerivAt smoothStep (deriv smoothStep 0) (widthParam w (1/2))).comp _ (widthParam_deriv ..)

lemma ac_vel (w) : vel (r.ac ∘ widthParam w) (1/2) = (deriv smoothStep 0 * (2*w), 2*w) :=
  ((smoothStep_widthParam w).prodMk ((widthParam_deriv w (1/2)).const_add r.center)).deriv

lemma bd_vel (w) : vel (r.bd ∘ widthParam w) (1/2) = (-(deriv smoothStep 0 * (2*w)), 2*w) :=
  (((smoothStep_widthParam w).const_sub 1).prodMk ((widthParam_deriv w (1/2)).const_add
        r.center)).deriv

lemma det_forward :
    0 < det (vel (r.ac ∘ widthParam r.halfWidth) (1/2)) (vel (r.bd ∘ widthParam r.halfWidth)
        (1/2)) := by
  rw [r.ac_vel, r.bd_vel, det]
  have := r.halfWidth_pos
  have := smoothStep_deriv stepRadius_center
  simp only [mul_neg, sub_neg_eq_add]
  positivity

lemma det_backward :
    0 < det (vel (r.bd ∘ widthParam r.halfWidth) (1/2)) (vel (r.ac ∘ widthParam (-r.halfWidth))
        (1/2)) := by
  rw [r.ac_vel, r.bd_vel, det]
  have := r.halfWidth_pos
  have := smoothStep_deriv stepRadius_center
  simp only [mul_neg, sub_neg_eq_add, neg_mul, neg_neg]
  positivity

def positiveDiagram : CrossingArcs where
  prism := r.prism
  a := ![r.ad ∘ widthParam r.halfWidth, r.ac ∘ widthParam r.halfWidth, r.ab ∘ widthParam r.halfWidth]
  b := ![r.bc ∘ widthParam r.halfWidth, r.bd ∘ widthParam r.halfWidth, r.dc ∘ widthParam r.halfWidth]

def negativeDiagram : CrossingArcs where
  prism := r.prism
  a := ![r.ab ∘ widthParam (-r.halfWidth), r.bd ∘ widthParam r.halfWidth, r.bc ∘ widthParam r.halfWidth]
  b := ![r.dc ∘ widthParam (-r.halfWidth), r.ac ∘ widthParam (-r.halfWidth), r.ad ∘ widthParam r.halfWidth]

lemma mid_inside : (1 : ℝ)/2 ∈ Ioo (0 : ℝ) 1 := by norm_num

lemma properPos (h : r.pos = true) : r.positiveDiagram.Proper where
  «over» i := by
    fin_cases i
    · exact r.ad_ok.elbow r.forward
    · exact r.ac_ok.elbow r.forward
    · exact r.ab_ok.elbow r.forward
  under i := by
    fin_cases i
    · exact r.bc_ok.elbow r.forward
    · exact r.bd_ok.elbow r.forward
    · exact r.dc_ok.elbow r.forward
  separate i ne := by
    fin_cases i
    · exact sep r.through_sep _ _
    · exact (ne rfl).elim
    · exact sep r.switch_sep _ _
  cross := by
    refine ⟨_, mid_inside, _, mid_inside, fun t _ u _ => r.cross_iff r.forward r.forward t u, ?_,
        r.det_forward⟩
    change ((r.bd ∘ widthParam r.halfWidth) _).2 < ((r.ac ∘ widthParam r.halfWidth) _).2
    rw [r.bd_z, r.ac_z]
    simpa [h] using r.over
  later := by simpa [positiveDiagram,widthParam_zero,widthParam_one] using r.through_ends
  earlier := by simpa [positiveDiagram,widthParam_zero,widthParam_one] using r.switch_ends

lemma properNeg (h : r.pos = false) : r.negativeDiagram.Proper where
  «over» i := by
    fin_cases i
    · exact r.ab_ok.elbow r.backward
    · exact r.bd_ok.elbow r.forward
    · exact r.bc_ok.elbow r.forward
  under i := by
    fin_cases i
    · exact r.dc_ok.elbow r.backward
    · exact r.ac_ok.elbow r.backward
    · exact r.ad_ok.elbow r.forward
  separate i ne := by
    fin_cases i
    · exact sep r.switch_sep _ _
    · exact (ne rfl).elim
    · exact (sep r.through_sep _ _).symm
  cross := by
    refine ⟨_, mid_inside, _, mid_inside, fun t _ u _ =>
      eq_comm.trans ((r.cross_iff r.backward r.forward u t).trans and_comm), ?_, r.det_backward⟩
    change ((r.ac ∘ widthParam (-r.halfWidth)) _).2 < ((r.bd ∘ widthParam r.halfWidth) _).2
    rw [r.bd_z, r.ac_z]
    simpa [h] using r.over
  later := by
    obtain ⟨a, b, c, d'⟩ := r.switch_ends
    simpa [negativeDiagram, widthParam_zero, widthParam_one] using And.intro b
      (And.intro a (And.intro d' c))
  earlier := by
    obtain ⟨a, b, c, d'⟩ := r.through_ends
    simpa [negativeDiagram, widthParam_zero, widthParam_one] using And.intro c
      (And.intro d' (And.intro a b))

def resolutionDiagram : CrossingArcs := if r.pos then r.positiveDiagram else r.negativeDiagram

lemma proper : r.resolutionDiagram.Proper := by
  cases h : r.pos
  · simpa [resolutionDiagram, h] using r.properNeg h
  · simpa [resolutionDiagram, h] using r.properPos h

lemma prism_eq : r.resolutionDiagram.prism = r.prism := by unfold resolutionDiagram; split <;> rfl

/-! ## Traces -/

def raw (i : Fin 3) : Set Solid :=
  if i = 1 then range r.ac ∪ range r.bd
  else if i = smoothingIndex r.pos then range r.ad ∪ range r.bc
  else range r.ab ∪ range r.dc

lemma raw_inChart (i) : r.raw i ⊆ {x | InChart x} := by
  unfold raw
  split_ifs
  · exact union_subset r.ac_ok.inChartₛ r.bd_ok.inChartₛ
  · exact union_subset r.ad_ok.inChartₛ r.bc_ok.inChartₛ
  · exact union_subset r.ab_ok.inChartₛ r.dc_ok.inChartₛ

lemma trace (i) : r.resolutionDiagram.trace i = r.raw i ∩ r.region := by
  unfold resolutionDiagram raw
  cases r.pos
  · fin_cases i
    · exact r.ab_ok.pair r.dc_ok r.backward r.backward
    · exact r.bd_ok.pair' r.ac_ok r.forward r.backward
    · exact r.bc_ok.pair' r.ad_ok r.forward r.forward
  · fin_cases i
    · exact r.ad_ok.pair r.bc_ok r.forward r.forward
    · exact r.ac_ok.pair r.bd_ok r.forward r.forward
    · exact r.ab_ok.pair r.dc_ok r.forward r.forward

def heightSlices (i : Fin 3) : HeightSlices := fun s =>
  {p | (p,s) ∈ r.chart '' r.raw i}

lemma trace_heightSlices (i) : CrossingChart.trace (r.heightSlices i) = r.chart '' r.raw i := rfl

lemma strand_at (x h : ℝ → ℝ) (p s) :
    (p, s) ∈ r.chart '' range (r.strand x h) ↔
      p = r.torusMap (x (smoothStep (s-r.center))) (h (smoothStep (s-r.center))) := by
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, k⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
    dsimp [strand]
    rw [add_sub_cancel_left]
  · rintro rfl
    exact ⟨_, ⟨s-r.center, rfl⟩, Prod.ext rfl (by dsimp [chart, strand]; ring)⟩

lemma capStrand_at (e) (x h : ℝ → ℝ) (p s) :
    (p, s) ∈ r.chart '' range (r.capStrand e x h) ↔
      p ∈ capSlices r.center e (fun t => r.torusMap (x t) (h (x t))) s := by
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, k⟩
    exact ⟨t, congrArg Prod.snd k, congrArg Prod.fst k⟩
  · rintro ⟨t, rfl, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, rfl⟩

lemma heightSlices_cross (s) :
    r.heightSlices 1 s =
      {r.torusMap (smoothStep (s-r.center)) (r.heightAC (smoothStep (s-r.center))),
        r.torusMap (1-smoothStep (s-r.center)) (r.heightBD (smoothStep (s-r.center)))} := by
  ext p
  rw [heightSlices, raw, ite_eq_left rfl, image_union]
  exact or_congr (r.strand_at ..) (r.strand_at ..)

lemma through_ne (p) : smoothingIndex p ≠ 1 := by cases p <;> decide

lemma heightSlices_through (s) :
    r.heightSlices (smoothingIndex r.pos) s =
      {r.torusMap 0 (interpolate r.heightA r.heightD (smoothStep (s-r.center))),
        r.torusMap 1 (interpolate r.heightB r.heightC (smoothStep (s-r.center)))} := by
  ext p
  rw [heightSlices, raw, ite_eq_right (through_ne _), ite_eq_left rfl, image_union]
  exact or_congr (r.strand_at ..) (r.strand_at ..)

lemma heightSlices_switch (s) :
    r.heightSlices (smoothingIndex (!r.pos)) s =
      capSlices r.center (-1) (fun t => r.torusMap (smoothStep t) (interpolate r.heightA r.heightB
            (smoothStep t))) s ∪
      capSlices r.center 1 (fun t => r.torusMap (r.transition t) (interpolate r.heightD r.heightC
            (r.transition t))) s := by
  ext p
  have ne : smoothingIndex (!r.pos) ≠ smoothingIndex r.pos := by cases r.pos <;> decide
  rw [heightSlices, raw, ite_eq_right (through_ne _), ite_eq_right ne, image_union]
  exact or_congr (r.capStrand_at ..) (r.capStrand_at ..)

lemma stages (p) (i : Fin 3) : i = 1 ∨ i = smoothingIndex p ∨ i = smoothingIndex (!p) := by
  cases p <;> fin_cases i <;> decide

lemma heightSlices_left (i) {s} (hs : s-r.center ≤ -r.transitionWidth) :
    r.heightSlices i s = {r.torusMap 0 r.heightA, r.torusMap 1 r.heightB} := by
  have l : s-r.center ≤ -stepRadius := hs.trans (neg_le_neg r.deep)
  rcases stages r.pos i with rfl|rfl|rfl
  · rw [r.heightSlices_cross, smoothStep_left l, r.heightAC_zero, r.heightBD_zero, sub_zero]
  · rw [r.heightSlices_through, smoothStep_left l, interpolate0, interpolate0]
  · rw [r.heightSlices_switch, capSlices_plus_empty (by linarith [stepRadius_pos]), union_empty,
      capSlices_tail sign_neg_one r.deep
        ((smoothStep_tails.mono r.deep).map (fun x => r.torusMap x (interpolate r.heightA r.heightB x))) (by linarith),
      interpolate0, interpolate1]

lemma heightSlices_right (i) {s} (hs : r.transitionWidth ≤ s-r.center) :
    r.heightSlices i s = {r.torusMap 0 r.heightD, r.torusMap 1 r.heightC} := by
  have l : stepRadius ≤ s-r.center := r.deep.trans hs
  rcases stages r.pos i with rfl|rfl|rfl
  · rw [r.heightSlices_cross, smoothStep_right l, r.heightAC_one, r.heightBD_one, sub_self,
        pair_comm]
  · rw [r.heightSlices_through, smoothStep_right l, interpolate1, interpolate1]
  · rw [r.heightSlices_switch, capSlices_minus_empty (by linarith [stepRadius_pos]), empty_union,
      capSlices_tail sign_one r.deep
        (r.tails.map (fun x => r.torusMap x (interpolate r.heightD r.heightC x))) (by linarith),
      interpolate0, interpolate1]

lemma within (i) : r.resolutionDiagram.trace i ⊆ r.prism.block := by
  rw [← r.prism_eq]
  exact r.proper.within i

def LocalModel (T : Fin 3 → HeightSlices) : Prop :=
  ∀ s, (∀ i, T i s = r.heightSlices i s) ∨
    (r.halfWidth < |s-r.center| ∧ ∀ i, T i s = T 1 s)

def corner (i : Fin 3) : Set Solid :=
  r.resolutionDiagram.trace i ∩ {x | |x.1.2-r.center| ≤ r.transitionWidth}

lemma corner_compact (i) : IsCompact (r.corner i) :=
  (r.proper.trace_compact i).inter_right
    (isClosed_le ((continuous_snd.comp continuous_fst).sub continuous_const).abs
      continuous_const)

lemma corner_center (i) : r.corner i ⊆ r.prism.center := by
  rintro x ⟨hx, k⟩
  rw [r.trace] at hx
  have s := r.raw_inChart i hx.1
  exact ⟨⟨margin_sub s.1, r.band_op.mpr ((show _ ≤ r.transitionWidth from k).trans_lt r.wide)⟩, s.2⟩

lemma heightSlices_here {p : NodeCoordinates} (hp : p.2 ∈ r.band.cl) (i) :
    p ∈ CrossingChart.trace (r.heightSlices i) ↔ p ∈ r.chart '' r.resolutionDiagram.trace i := by
  rw [r.trace_heightSlices, r.trace]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx, hp⟩, rfl⟩
  · exact fun hm => image_mono inter_subset_left hm

variable {r} {T : Fin 3 → HeightSlices} {g : NodeCoordinates → ModelSpace node}

lemma LocalModel.screen (h : r.LocalModel T) (k : r.CompatibleFrame g)
    (i) {x} (hx : x ∈ r.prism.block) :
    r.chart x ∈ CrossingChart.trace (T i) ↔ x ∈ r.resolutionDiagram.trace i := by
  have hp : (r.chart x).2 ∈ r.band.cl := hx.1.2
  obtain H|⟨l,_⟩ := h (r.chart x).2
  · have e :
        r.chart x ∈ CrossingChart.trace (T i) ↔ r.chart x ∈ CrossingChart.trace
          (r.heightSlices i) :=
      iff_of_eq (congrArg (fun s : Set Torus => (r.chart x).1 ∈ s) (H i))
    rw [e, r.heightSlices_here hp]
    constructor
    · rintro ⟨y, hy, eq⟩
      exact k.inj (r.within _ hy) hx eq ▸ hy
    · exact mem_image_of_mem _
  · exact (l.not_ge (r.band_cl.mp hp)).elim

lemma LocalModel.distinct (h : r.LocalModel T) {p : NodeCoordinates} {i j}
    (hi : p ∈ CrossingChart.trace (T i)) (hj : p ∉ CrossingChart.trace (T j)) :
    p ∈ r.chart '' r.corner i := by
  change p.1 ∈ T i p.2 at hi
  change p.1 ∉ T j p.2 at hj
  obtain H|⟨_,H⟩ := h p.2
  · rw [H i] at hi
    rw [H j] at hj
    have hp : |p.2-r.center| ≤ r.transitionWidth := by
      apply abs_le.mpr
      constructor
      · by_contra! l
        rw [r.heightSlices_left _ l.le] at hi hj
        exact hj hi
      · by_contra! l
        rw [r.heightSlices_right _ l.le] at hi hj
        exact hj hi
    obtain ⟨x, hx, rfl⟩ := (r.heightSlices_here (p := p)
      (r.band_cl.mpr (hp.trans r.wide.le)) i).mp hi
    exact ⟨x, ⟨hx, hp⟩, rfl⟩
  · rw [H i] at hi
    rw [H j] at hj
    exact (hj hi).elim

lemma LocalModel.stroke (h : r.LocalModel T) (k : r.CompatibleFrame g) :
    SkeinTriple g (CrossingChart.trace ∘ T) := by
  refine ⟨r.resolutionDiagram, r.chart, {
    proper := r.proper
    positive := by rw [r.prism_eq]; exact k.positive
    inj := by rw [r.prism_eq]; exact k.inj
    screen := by rw [r.prism_eq]; exact fun i _ => h.screen k i
    up := fun i x hx =>
      ⟨1, zero_lt_one, by rw [one_smul]; exact (k.high x (r.within i hx)).symm⟩
    vertical_eq := fun i x hx => (k.high x (r.within i hx)).symm
    outside := ?_ }, ?_⟩
  · rw [r.prism_eq]
    intro i
    have near j : (r.chart '' r.corner j)ᶜ ∈ 𝓝ˢ (r.chart '' r.prism.center)ᶜ := by
      have here : ∀ x ∈ r.corner j, LocalDiffeoAt ambientSpace node r.chart x :=
        fun x hx => (k.positive _ (r.within j hx.1)).regular
      have c := (r.corner_compact j).image_of_continuousOn (f := r.chart) (fun x hx =>
        (here _ hx).smoothAt.continuous.continuousWithinAt)
      exact c.isClosed.isOpen_compl.mem_nhdsSet.mpr
        (compl_subset_compl.mpr (image_mono (r.corner_center _)))
    filter_upwards [near i, near 1] with p hi hj
    exact ⟨⟨fun hp => by_contra fun hn => hi (h.distinct hp hn),
      fun hp => by_contra fun hn => hj (h.distinct hp hn)⟩, fun _ => rfl⟩

  · rw [r.prism_eq]
    rintro _ ⟨x, hx, rfl⟩
    exact k.range hx.1.2

end Crossing
end Western.ThroughLinks.CrossingChart

end

end OAI.Geometry.ExoticSphere
