import OAI.Geometry.ExoticSphere.CrossingBounds.ChartFilling
import OAI.Geometry.ExoticSphere.CrossingBounds.EnclosureHeight

/-!
A single chart encloses two crossing slots. Bounds on the hoop and vertical strands leave a seam for
the exterior filling.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.WeightedTangle
open Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders
open Skein.WeightedTangle.Crossing (Offset bump)
set_option genInjectivity false
open Skein.TangleCategory Skein.EnhancedSewing Skein.PhasedTangle Disk.Barrel Diagram
  Skein.FramedCurve
open Skein.WeightedTangle.Crossing (standardEnds endConfig)

namespace Enclosure

/-! Scaled enclosure coordinates. -/

def scale (p : Solid) : ℝ := 50 * p.1.1

def span (p : Solid) : ℝ := 80 * p.1.2

def depth (p : Solid) : ℝ := 40 * p.2

def chartCoords (s y z : ℝ) : Solid := ((s / 50, y / 80), z / 40)

lemma scale_box (s y z) : scale (chartCoords s y z) = s := by dsimp [scale, chartCoords]; ring

lemma span_box (s y z) : span (chartCoords s y z) = y := by dsimp [span, chartCoords]; ring

lemma depth_box (s y z) : depth (chartCoords s y z) = z := by dsimp [depth, chartCoords]; ring

lemma box_here (p) : chartCoords (scale p) (span p) (depth p) = p := by
  rcases p with ⟨⟨u, v⟩, z⟩
  dsimp [chartCoords, scale, span, depth]
  congr 2 <;> ring

lemma box_ext {p q} (h : scale p = scale q) (g : span p = span q)
    (k : depth p = depth q) : p = q := by
  rw [← box_here p, h, g, k, box_here]

lemma tangentMap_scale (p v) : TangentMap ambientSpace R scale p v (scale v) :=
  ((tangentMap_shaft p v).outgoingResolution (axialCoord_tangentMap ..)).scale 50

lemma tangentMap_span (p v) : TangentMap ambientSpace R span p v (span v) :=
  ((tangentMap_shaft p v).outgoingResolution (widthCoord_tangentMap ..)).scale 80

lemma tangentMap_depth (p v) : TangentMap ambientSpace R depth p v (depth v) :=
  ((tangentMap_shaft p v).outgoingResolution (heightCoord_tangentMap ..)).scale 40

lemma depth_zero {p} : depth p = 0 ↔ p.2 = 0 := by simp [depth]

lemma tip_norm {p} (h : depth p = 0) :
    ‖normalCoords p‖ = |span p| / 80 := by
  rw [normalCoords, depth_zero.mp h, Boundary.norm_tip, span, abs_mul,
    abs_of_pos (show (0:ℝ) < 80 by norm_num)]
  ring

lemma axle_norm (p) : |axisCoord p| = |scale p| / 50 := by
  rw [scale, abs_mul, abs_of_pos (show (0 : ℝ) < 50 by norm_num), axisCoord]; ring

lemma in_box {s y : ℝ} (h : |s| ≤ 50) (k : |y| ≤ 80) :
    chartCoords s y 0 ∈ barrel := by
  constructor
  · rw [axle_norm, scale_box]; linarith
  · rw [tip_norm (depth_box ..), span_box]; linarith

lemma in_inChartImage {s y : ℝ} (h : |s| < 50) (k : |y| < 80) :
    chartCoords s y 0 ∈ bore := by
  constructor
  · rw [axle_norm, scale_box]; linarith
  · rw [tip_norm (depth_box ..), span_box]; linarith

lemma deep_inChartImage {s y z : ℝ} (h : |s| < 50) (k : |y| < 60) (l : |z| < 2) :
    chartCoords s y z ∈ bore := by
  constructor
  · rw [axle_norm, scale_box]; linarith
  have e := norm_transverse (splitCoords (chartCoords s y z))
  change ‖normalCoords (chartCoords s y z)‖ ^ 2 = (y / 80)^2 + (z / 40)^2 at e
  nlinarith [sq_abs y, sq_abs z, abs_nonneg y, abs_nonneg z]

structure Safe (p : Solid) : Prop where
  s : |scale p| < 101/2
  y : |span p| < 90
  z : |depth p| < 50

lemma safe {p} (h : p ∈ barrel) : Safe p where
  s := by have := h.1; rw [axle_norm] at this; linarith
  y := by
    rw [span, abs_mul, abs_of_pos (show (0 : ℝ) < 80 by norm_num), ←shaft_widthCoord]
    linarith [cap_widthCoord (shaft_small h)]
  z := by
    rw [depth, abs_mul, abs_of_pos (show (0 : ℝ) < 40 by norm_num), ←shaft_heightCoord]
    linarith [cap_heightCoord (shaft_small h)]

lemma ct_scale : Continuous scale := by unfold scale; fun_prop

lemma ct_span : Continuous span := by unfold span; fun_prop

lemma ct_depth : Continuous depth := by unfold depth; fun_prop

lemma Safe.near {p} (h : Safe p) : ∀ᶠ q in 𝓝 p, Safe q := by
  filter_upwards [ct_scale.abs.continuousAt.eventually (gt_mem_nhds h.s),
    ct_span.abs.continuousAt.eventually (gt_mem_nhds h.y),
    ct_depth.abs.continuousAt.eventually (gt_mem_nhds h.z)]
    with q a b c
  exact ⟨a, b, c⟩

lemma Safe.lock {p} (h : Safe p) : |scale p| < 100 := h.s.trans (by norm_num)

variable (M : AnnularWords.Models) {m : ℕ} [EvenSize m] (i : Fin m) (d : Bool)

/-- Radius in centered y. -/
def bentCoord (p : Solid) := bendCoord (sign d * scale p) (span p)

def cover (p : Solid) :=
  torusPoint m (mid i + bentCoord d p) (base i (angleAt i (bentCoord d p)) - depth p) (scale p)

lemma cover_fst (p) :
    (cover i d p).1 =
      (angleAt i (bentCoord d p), angle m (base i (angleAt i (bentCoord d p)) - depth p)) := rfl

lemma ht_cover {p} (h : Safe p) : ht (cover i d p) = scale p :=
  ht_toBand _ _ _ h.lock

lemma Safe.angularOffset {p} (h : Safe p) : |bentCoord d p| < 100 := by
  have t : |bentCoord d p - span p| ≤ 2 := bendCoord_bound ..
  rw [abs_lt]; constructor <;> linarith [abs_le.mp t, abs_lt.mp h.y]

lemma cover_inj {p q} (h : Safe p) (g : Safe q) (e : cover i d p = cover i d q) : p = q := by
  have s := congrArg ht e
  rw [ht_cover _ _ h, ht_cover _ _ g] at s
  have a := congrArg Prod.fst e
  rw [cover_fst, cover_fst, Prod.mk.injEq] at a
  obtain ⟨l, r⟩ := a
  have y := congrArg (angularOffset i) l
  rw [angularOffset_angleAt _ (h.angularOffset d), angularOffset_angleAt _ (g.angularOffset d)] at y
  rw [l] at r
  rw [bentCoord, bentCoord, s] at y
  refine box_ext s ((bendCoord_strict _).injective y) ?_
  exact sub_right_inj.mp (angle_inj_small _ r (abs_lt.mpr (by
    constructor <;> linarith [abs_lt.mp h.z, abs_lt.mp g.z])))

private def orient (p : ℝ × ℝ) :=
  mid i + bendCoord (sign d * (50*p.2)) (80*p.1)

omit [EvenSize m] in
private lemma smooth_orient (p) : SmoothAt (R.prod R) R (orient i d) p :=
  (smooth_num _).add (bendCoord_smooth ((smooth_num _).mul ((smooth_num _).mul smoothAt_snd))
    ((smooth_num _).mul smoothAt_fst))

omit [EvenSize m] in
private lemma pos_floor :
    Manifold.Orientation.PreservesOrientation CrossingBounds.planeOrientation
      CrossingBounds.planeOrientation
      (fun p : ℝ × ℝ => (orient i d p, 50 * p.2)) := by
  have stretch (c : ℝ) (hc : 0 < c) :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation (fun x : ℝ => c*x) :=
    Manifold.Orientation.positive_real (by fun_prop) (by intro; simpa [deriv_const_mul_field] using hc)
  have side (u) :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation (fun v => orient i d (v, u)) :=
    ((stretch 80 (by norm_num)).comp (bendCoord_positive (sign d * (50*u)))).comp
      (Manifold.Orientation.positive_real (f := fun y => mid i+y) (by fun_prop) (by intro; simp))
  exact Manifold.Orientation.positive_of fun ⟨v, u⟩ =>
    Manifold.Orientation.positiveAt_skew_left (smooth_orient i d (v, u)) ((side u).pointwise v)
      ((stretch 50 (by norm_num)).pointwise u)

lemma positive_cover {p} (h : Safe p) :
    Manifold.Orientation.PreservesOrientationAt spaceOrientation thickenedPageWind (cover i d) p :=
  (pos_shaft.pointwise p).comp <| pos_chart m (pos_floor i d)
    (g := fun q => base i (angle m (orient i d q.2)) - 40*q.1)
    (fun _ => Manifold.Orientation.negative_real (by dsimp only; fun_prop)
      (by intro; dsimp only; norm_num [deriv_const_mul_field]))
    (fun q =>
      have sy : SmoothAt (R.prod (R.prod R)) R (orient i d ∘ Prod.snd) q :=
        smoothAt_comp smoothAt_snd (smooth_orient i d q.2)
      (smoothAt_comp (smoothAt_comp sy (here_angle m _).smoothAt) ((base i).smooth _)).sub
        ((smooth_num 40).mul smoothAt_fst))
    h.lock

lemma here_cover {p} (h : Safe p) : LocalDiffeoAt ambientSpace ThickenedPage (cover i d) p :=
  (positive_cover i d h).regular

def enclosureChart : Chart (State.toBandWind M) where
  f := cover i d
  pos p h := by
    rw [State.toBandWind, tor_dir]
    exact positive_cover i d (safe h)
  inj := fun _ hp _ hq => cover_inj i d (safe hp) (safe hq)

lemma tangentMap_cover {p} (h : Safe p) {v y}
    (g : TangentMap ambientSpace R (bentCoord d) p v y) :
    let a := angleAt i (bentCoord d p)
    TangentMap ambientSpace ThickenedPage (cover i d) p v
      (tangent m (cover i d p) y
        ((base i).differential a ((scaledTangent m a).symm y) - depth v) (scale v)) :=
  have u := ((TangentMap.rc (mid i)).add g).eq (zero_add y)
  tangentMap_torusPoint m u
    (((u.outgoingResolution (tangentMap_angle m _ _)).outgoingResolution
          ((base i).tangentMap ..)).sub (tangentMap_depth p v))
    (tangentMap_scale p v) h.lock

abbrev On (z) := MovingLoop.On m (centerState i d).profile (centerState i d).height z

section
variable {p : Solid}

lemma bentCoord_mark (b) (k : span p = poleOffset b) : bentCoord d p = poleOffset b := by
  rw [bentCoord, k, bendCoord_mark]

lemma pole (b) (k : span p = poleOffset b) (z : depth p = 0) :
    foot (leg i b) = (cover i d p).1 := by
  rw [cover_fst, bentCoord_mark d b k, z, sub_zero, base_mark, mark_angleAt]

private lemma depth_back (h : Safe p) (c)
    (e : angle m (c-depth p) = angle m c) : depth p = 0 := by
  have := angle_inj_small m e (abs_lt.mpr (by constructor <;> linarith [abs_lt.mp h.z]))
  linarith

lemma detect (h : Safe p) {k : Fin m}
    (e : foot k = (cover i d p).1) :
    ∃ b, k = leg i b ∧ span p = poleOffset b ∧ depth p = 0 := by
  rw [cover_fst] at e
  obtain ⟨b, rfl, y⟩ := pole_of_adjacent i (h.angularOffset d) (congrArg Prod.fst e.symm)
  refine ⟨b, rfl, (bendCoord_strict _).injective (y.trans (bendCoord_mark _ _).symm), ?_⟩
  rw [y] at e
  exact depth_back h _ ((congrArg Prod.snd e.symm).trans (base_mark i b).symm)

lemma onLoop_iff (h : Safe p) :
    On i d (cover i d p) ↔
      sign d * scale p = heightAdjustment (bentCoord d p) ∧ depth p = 0 := by
  unfold On MovingLoop.On
  rw [cover_fst, and_comm]
  refine and_congr ?_ ⟨depth_back h _, fun z => ?_⟩
  · change ht _ = heightProfile i d (angleAt i (bentCoord d p)) ↔ _
    rw [ht_cover _ _ h, heightProfile_angleAt _ _ (h.angularOffset d)]
    exact ⟨fun e => by rw [e, twice_sign], fun e => by rw [← e, twice_sign]⟩
  · rw [z, sub_zero]; rfl

lemma width_bound_on_loop (h : Safe p) (g : On i d (cover i d p)) : |span p| < 69 := by
  have t : |bentCoord d p| < 67 := heightAdjustment_narrow (by
    rw [← ((onLoop_iff _ _ h).mp g).1]
    apply (le_abs_self _).trans_lt
    rw [abs_scale]
    linarith [h.s])
  have u : |bentCoord d p - span p| ≤ 2 := bendCoord_bound ..
  rw [abs_lt]; constructor <;> linarith [abs_lt.mp t, abs_le.mp u]

lemma exit_iff (h : Safe p) {r} (g : |sign r * scale p - 50| < 1/2) :
    On i d (cover i d p) ↔
      r = d ∧ (∃ b, span p = endpointOffset b) ∧ depth p = 0 := by
  rw [onLoop_iff _ _ h]
  by_cases e : r = d
  · subst r
    rw [bentCoord, heightAdjustment_exit g.le]
    simp only [true_and]
  refine iff_of_false (fun y => ?_) (fun k => e k.1)
  obtain rfl : r = !d := by revert e; cases r <;> cases d <;> decide
  rw [sign_flip, neg_mul, y.1] at g
  linarith [abs_lt.mp g, heightAdjustment_range (bentCoord d p)]

abbrev OutsideSlots (p) := (centerState i d).OutsideSlots (cover i d p)

abbrev filling (x : Bool → State.Entry) := (centerState i d).filledLink M x

abbrev chartDiagram (x : Bool → State.Entry) :=
  (centerState i d).chartDiagram M (enclosureChart M i d) x

variable {i d} (x : Bool → State.Entry) (h : Safe p) (c : OutsideSlots i d p)
include h c

lemma chartDiagram_support :
    p ∈ TangleCategory.support (chartDiagram M i d x) ↔
      (∃ k : Fin m, foot k = (cover i d p).1) ∨ On i d (cover i d p) :=
  (here_cover i d h).supp_iff.trans (c.support M x)

lemma chartDiagram_flat (w : p ∈ TangleCategory.support (chartDiagram M i d x)) :
    depth p = 0 ∧ ‖normalCoords p‖ < 9/10 := by
  suffices depth p = 0 ∧ |span p| < 69 from ⟨this.1,by rw [tip_norm this.1]; linarith [this.2]⟩
  rcases (chartDiagram_support M x h c).mp w with ⟨k,e⟩|g
  · obtain ⟨b, _, u, z⟩ := detect i d h e
    exact ⟨z, by rw [u, abs_poleOffset]; norm_num⟩
  exact ⟨((onLoop_iff _ _ h).mp g).2, width_bound_on_loop _ _ h g⟩

lemma chartDiagram_mark (b) (k : span p = poleOffset b) (z : depth p = 0) (v) :
    axes (chartDiagram M i d x p v) =
      (depth v, -alternatingSign (leg i b) * span v / 2) := by
  have e := pole i d b k z
  have a :=
    (tangentMap_cover i d h (tangentMap_at_mark (tangentMap_span p v) b k)).back_apply
      (filling M i d x)
  unfold filling at a
  rw [c.vertical M x e] at a
  refine (congrArg axes a).trans ((through_tangent M _ e.symm ..).trans ?_)
  rw [bentCoord_mark _ b k, base_differential_mark, zero_sub, neg_neg]

lemma chartDiagram_exit (g : |sign d * scale p - 50| < 1/2)
    (b) (k : span p = endpointOffset b) (z : depth p = 0) (v) :
    axes (chartDiagram M i d x p v) =
      (depth v, -(sign d * sign b) * span v / 2) := by
  have e := (exit_iff i d h g).mpr ⟨rfl, ⟨b, k⟩, z⟩
  have a :=
    (tangentMap_cover i d h (tangentMap_at_endpointOffset ((tangentMap_scale p v).scale (sign d))
    (tangentMap_span p v) b g k)).back_apply (filling M i d x)
  unfold filling at a
  rw [c.eq_loopFrame M x e] at a
  let y := span v + sign b * (sign d * scale v)
  refine (congrArg axes a).trans ((movingLoop_tangent e y _ _).trans ?_)
  let r := angleAt i (bentCoord d p)
  let w := (scaledTangent m r).symm y
  have l : (heightProfile i d).differential r w = sign d * (sign b * y) := by
    unfold w r bentCoord
    rw [k]
    exact differential_endpointOffset i d g.le b y
  change ((base i).differential r w - 0 * (scale v - (heightProfile i d).differential r w) -
      ((base i).differential r w - depth v),
      (scale v - (heightProfile i d).differential r w)/2) = _
  rw [l, zero_mul, sub_zero, sub_sub_cancel]
  have f : sign b * y = sign b * span v + sign d * scale v := by
    dsimp only [y]; rw [mul_add, twice_sign]
  rw [f, mul_add, twice_sign]
  congr 1
  ring

end

def inset (b : Bool) (p : Solid) : Solid :=
  chartCoords (slotChartS (leg i b) (splitCoords p))
    (poleOffset b + slotChartY (leg i b) (splitCoords p)) p.2

lemma factor (b) {p} (h : InBox (splitCoords p)) :
    Enclosure.inset i b p ∈ bore ∧
    cover i d (Enclosure.inset i b p) = slotChart (leg i b) Crossing.collision (splitCoords p) := by
  let k := leg i b
  have u := slotChartS_bound k h
  have v := slotChartY_bound k h
  have w : |poleOffset b + slotChartY k (splitCoords p)| < 60 :=
    (abs_add_le _ _).trans_lt (by rw [abs_poleOffset]; linarith)
  have g : Enclosure.inset i b p ∈ bore :=
    deep_inChartImage (u.trans (by norm_num)) w h.z
  refine ⟨g, Prod.ext ?_ (Subtype.ext ?_)⟩
  · rw [cover_fst, slotChart_fst, Enclosure.inset, depth_box, bentCoord, span_box,
      bendCoord_middle _ (w.le.trans (by norm_num)), mark_angleAt_add, base_local i b v,
      slotChartX_eq, shaft_heightCoord]
    rw [show Crossing.collision.val = 0 from rfl, mul_zero, zero_mul, add_zero,
        angle_transverseOffset]
  have s := ht_cover i d (safe (bore_subset g))
  rw [show scale (Enclosure.inset i b p) = _ from scale_box ..,
      ← ht_slotChart _ Crossing.collision h] at s
  unfold ht at s
  exact mul_left_cancel₀ (by norm_num) s

lemma fits : (centerState i d).Fits M (enclosureChart M i d) (Enclosure.inset i) := by
  intro b
  apply mem_nhdsSet_iff_forall.mpr
  intro p h
  filter_upwards [splitCoords.continuous.continuousAt.eventually
    (shaft_inBox h).near] with q k
  exact factor i d b k

abbrev slot := (fits M i d).localSlot

lemma slot_clear (b) : (slot M i d b).Planar := by
  intro p h z
  refine ⟨show p.2 / 40 = 0 by rw [z, zero_div], 1/40, by norm_num, ?_⟩
  have a : TangentMap R ambientSpace (fun t : ℝ => (p.1, t)) p.2 (1 : ℝ) vertical :=
    (TangentMap.const (B := floorPlane) p.1).pair (TangentMap.self (A := R) p.2 _)
  have g := a.outgoingResolution (TangentMap.of ((slot M i d b).regular h).smoothAt)
  refine g.uniq ?_
  exact ((TangentMap.const (B := floorPlane) (Enclosure.inset i b p).1).pair
    ((TangentMap.self (A := R) p.2 (1 : ℝ)).div 40)).eq
      (by change ((0, 0), 1/40) = (1/40 : ℝ) • vertical; simp [vertical])

open SeamFilling

omit [EvenSize m] in
lemma kept (k : Fin m) : k ∈ keep i ↔ ∀ b, k ≠ leg i b := by
  simp [keep, leg, and_comm]

section
variable {z : ThickenedPage.X}

private lemma thread_zero
    (h : ∀ k ∈ keep i, foot k ≠ z.1) :
    PullbackFrame (reducedConfiguration M i) z = 0 := by
  have a : z.1 ∉ (reducedConfiguration M i).sites := by
    rw [reducedConfiguration, subconfiguration_sites]
    rintro ⟨k, g, e⟩; exact h k g e
  have g : (reducedConfiguration M i).w z.1 = 0 := by rw [FramedPoints.w,dite_eq_right a]
  exact pullFrame_mono (A := ThickenedPage) (B := page) (x := z) (f := Prod.fst)
    (b' := 0) g

lemma thread_clear {p} (h : Safe p) :
    PullbackFrame (reducedConfiguration M i) (cover i d p) = 0 := by
  apply thread_zero
  intro k g e
  obtain ⟨b, l, _⟩ := detect _ _ h e
  exact (kept _ _).mp g b l

private lemma thread_through {k} (g : k ∈ keep i) (e : foot k = z.1) :
    frame (through M m) z = PullbackFrame (reducedConfiguration M i) z := by
  rw [through_w]
  apply pullFrame_mono
  rw [← e, feet_w, reducedConfiguration, subconfiguration_w _ _ g]

lemma pole_low (low : |ht z| < 49) (b) (v : foot (leg i b) = z.1) :
    z ∈ (enclosureChart M i d).slot := by
  have h := in_inChartImage (low.trans (by norm_num))
    ((abs_poleOffset b).trans_lt (by norm_num))
  have e := (pole i d b (span_box (ht z) _ 0) (depth_box ..)).symm.trans v
  exact ⟨_, h, thickenedPage_ext (congrArg Prod.fst e) (congrArg Prod.snd e)
    ((ht_cover _ _ (safe (bore_subset h))).trans (scale_box ..))⟩

lemma mem_slot_of_low_loop (low : |ht z| < 49) (v : On i d z) :
    z ∈ (enclosureChart M i d).slot := by
  have l : sign d * ht z < 49 :=
    (le_abs_self _).trans_lt ((abs_scale d _).trans_lt low)
  have t : heightAdjustment (angularOffset i z.1.1) < 51 := by
    have e : ht z = heightProfile i d z.1.1 := v.2
    rw [e, heightProfile_val, twice_sign] at l
    exact l.trans (by norm_num)
  have h := in_inChartImage (low.trans (by norm_num))
    ((heightAdjustment_narrow t).trans (by norm_num))
  have e : (cover i d (chartCoords (ht z) (angularOffset i z.1.1) 0)).1 = z.1 := by
    rw [cover_fst, depth_box, bentCoord, span_box, scale_box, bendCoord_low l.le,
      angleAt_angularOffset, sub_zero]
    exact Prod.ext rfl v.1.symm
  exact ⟨_, h, thickenedPage_ext (congrArg Prod.fst e) (congrArg Prod.snd e)
    ((ht_cover _ _ (safe (bore_subset h))).trans (scale_box ..))⟩

lemma exterior (x) (low : |ht z| < 49) (h : z ∉ (enclosureChart M i d).slot) :
    filling M i d x z = PullbackFrame (reducedConfiguration M i) z := by
  have c := ((fits M i d).off h).self_of_nhds
  by_cases g : ∃ k : Fin m, foot k = z.1
  · obtain ⟨k, v⟩ := g
    have a : k ∈ keep i := (kept i k).mpr fun b e =>
      h (pole_low M i d low b ((congrArg foot e.symm).trans v))
    exact (c.vertical M x v).trans (thread_through M i a v)
  exact (c.filling_eq_zero M x g (mt (mem_slot_of_low_loop M i d low) h)).trans
    (thread_zero M i (fun k _ e => g ⟨k, e⟩)).symm

end

lemma lowers {x q} (h : (enclosureChart M i d).boundaryGerm q ((centerState i d).filledLink M x)) :
    Lowers i (State.outer h) := by
  apply ExteriorOperation.lowers
  constructor
  · intro p
    have s := ht_cover i d (safe (chamberCoords_barrel p))
    change 100 * ((State.outer h).placements () |>.f p).2.val = 50 * p.2.val at s
    linarith
  · intro p
    exact thread_clear M i d (safe (chamberCoords_barrel p))
  refine ⟨((fits M i d).nest h).toTangle.actual, 49/100, by norm_num, ?_⟩
  rw [(fits M i d).hit h, State.outer_slot, Chart.range_place]
  intro z l
  exact Enclosure.exterior M i d x (by
    rw [ht, abs_mul, abs_of_pos (show (0 : ℝ) < 100 by norm_num)]
    linarith)

end Enclosure
end CrossingBounds

end

end OAI.Geometry.ExoticSphere
