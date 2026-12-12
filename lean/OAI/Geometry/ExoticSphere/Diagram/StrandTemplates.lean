import OAI.Geometry.ExoticSphere.Disk.BarrelCharts
import OAI.Geometry.Manifold.CircleReparametrization
import OAI.Geometry.Skein.FramedCurve.NormalFrames

/-!
Straight and bent strands in a cylinder give local templates. An embedded arc extends to a
parametrization of its link component.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein
open Skein.TangleCategory Disk.Barrel

abbrev point (x y z : ℝ) : Solid := ((x, y), z)

abbrev axialPoint (x : ℝ) (v : Skein.Euclidean 2) : Solid := point x (v 0) (v 1)

lemma normalCoord_axialPoint (x v) : normalCoords (axialPoint x v) = v := zip2_eta _

lemma extPoint {p q : Solid} (a : axisCoord p = axisCoord q) (w : normalCoords p = normalCoords q) :
    p = q :=
  splitCoords.injective (Prod.ext w a)

lemma smoothAt_axialPoint {n} {M : OpenManifold n} {a : M.X} {x : M.X → ℝ}
    {v : M.X → Skein.Euclidean 2}
    (ax : SmoothAt M R x a) (y : SmoothAt M (TangleCategory.Euclidean 2) v a) :
    SmoothAt M ambientSpace (fun z => axialPoint (x z) (v z)) a := by
  have h :
      LocalDiffeoAt ((TangleCategory.Euclidean 2).prod R) ambientSpace splitCoords.symm
        (v a, x a) := by
    rw [← splitCoords.apply_symm_apply (v a, x a)]
    exact LocalDiffeoAt.of_left (positive_axisCoord.regular _)
      (Eventually.of_forall splitCoords.left_inv)
  exact h.smoothAt.comp (y.pair ax)

abbrev horizontalNormal (r : ℝ) : Skein.Euclidean 2 := zip2 (r, 0)

lemma normalCoord_level (x y) : normalCoords (point x y 0) = horizontalNormal y := rfl

open Skein Skein.SeparatingCut.Phases

lemma yplane (r) : inPlane (horizontalNormal r) = r := by
  apply Complex.ext <;> simp [inPlane, horizontalNormal, zip2_fst, zip2_snd]

lemma norm_y (r) : ‖horizontalNormal r‖ = |r| := by
  rw [← inPlane.norm_map, yplane, Complex.norm_real, Real.norm_eq_abs]

def sideSign (e : Bool) : ℝ := if e then 1 else -1

abbrev rowHeight (b : Bool) : ℝ := sideSign b * (1/2)

lemma sideSign_not (e) : sideSign (!e) = -(sideSign e) := by cases e <;> norm_num [sideSign]

lemma row_not (b) : rowHeight (!b) = -rowHeight b := by
  rw [rowHeight, rowHeight, sideSign_not, neg_mul]

lemma abs_sideSign (e) : |sideSign e| = 1 := by cases e <;> norm_num [sideSign]

lemma abs_row (b) : |rowHeight b| = 1/2 := by rw [rowHeight,abs_mul,abs_sideSign]; norm_num

lemma row_ne (b) : rowHeight b ≠ 0 := abs_pos.mp (by rw [abs_row]; norm_num)

abbrev strandCenter (b : Bool) := horizontalNormal (rowHeight b)

lemma norm_strandCenter (b) : ‖strandCenter b‖ = 1/2 := by rw [strandCenter, norm_y, abs_row]

lemma strandCenter_not (b) : strandCenter (!b) = - strandCenter b := by
  apply inPlane.injective
  rw [strandCenter, strandCenter, _root_.map_neg, yplane, yplane, row_not, Complex.ofReal_neg]

lemma row_inj : Injective rowHeight := by
  intro a b e
  cases a <;> cases b <;> try rfl
  all_goals norm_num [rowHeight, sideSign] at e

lemma strandCenter_inj : Injective strandCenter :=
  fun _ _ e => row_inj (congrArg (fun v : Skein.Euclidean 2 => v 0) e)

def rotateNormal (a : ℝ) := rotationMatrix (spin a)

lemma smoothAt_rotateNormal {n} {M : OpenManifold n} {p : M.X} {a : M.X → ℝ}
    {v : M.X → Skein.Euclidean 2}
    (h : SmoothAt M R a p) (k : SmoothAt M (TangleCategory.Euclidean 2) v p) :
    SmoothAt M (TangleCategory.Euclidean 2) (fun z => rotateNormal (a z) (v z)) p :=
  smoothAt_action ((h.comp_smoothMap (spin_here _).smoothAt).comp_smoothMap
      (smoothAt_rotationMatrix _)) k

lemma norm_rotateNormal (a v) : ‖rotateNormal a v‖ = ‖v‖ := rotationMatrix_norm ..

lemma rotateNormal_add (a b v) : rotateNormal a (rotateNormal b v) = rotateNormal (a+b) v := by
  have : spin (a+b) = spin a * spin b := by rw [spin,spin,spin,mul_add,Circle.exp_add]
  rw [rotateNormal, rotateNormal, rotateNormal, this, rotationMatrix_mul]
  rfl

lemma rotateNormal_zero (v) : rotateNormal 0 v = v := by
  rw [rotateNormal, spin, mul_zero, Circle.exp_zero, rotationMatrix_one]
  rfl

lemma rotateNormal_neg (a v) : rotateNormal (-a) (rotateNormal a v) = v := by
  rw [rotateNormal_add, neg_add_cancel, rotateNormal_zero]

lemma rotateNormal_inj (a) : Injective (rotateNormal a) :=
  LeftInverse.injective (rotateNormal_neg a)

lemma rotateNormal_half (b v) : rotateNormal (rowHeight b) v = -v := by
  apply inPlane.injective
  rw [rotateNormal, rotationMatrix_plane, _root_.map_neg, spin, Circle.coe_exp,
      Complex.exp_ofReal_mul_I]
  cases b
  · rw [show 2 * Real.pi * rowHeight false = -Real.pi by unfold rowHeight sideSign; split <;> [contradiction;ring]]
    simp
  · rw [show 2 * Real.pi * rowHeight true = Real.pi by unfold rowHeight sideSign; split <;> [ring;contradiction]]
    simp

lemma rotateNormal_strandCenter (a b) :
    rotateNormal a (strandCenter b) 0 = Real.cos (2*Real.pi*a)*rowHeight b ∧
    rotateNormal a (strandCenter b) 1 = Real.sin (2*Real.pi*a)*rowHeight b := by
  have h := rotationMatrix_plane (spin a) (strandCenter b)
  rw [← rotateNormal, strandCenter, yplane, spin, Circle.coe_exp, Complex.exp_ofReal_mul_I,
      Complex.ext_iff] at h
  simpa [inPlane, strandCenter, rowHeight, -Complex.ofReal_cos, -Complex.ofReal_sin,
      -Complex.ofReal_mul] using h

structure BendProfile where
  roundedAbs : ℝ → ℝ
  stretch : ℝ → ℝ
  parameter : ℝ
  parameter_lt_roundedAbs (x) : parameter < roundedAbs x
  even (x) : roundedAbs (-x) = roundedAbs x
  roundedAbs_eq (x) : 1/4 ≤ |x| → roundedAbs x = |x|
  roundedAbs_le (x) : |x| ≤ 1/4 → roundedAbs x ≤ 1/4
  stretch_eq (x) : 1/2 ≤ |x| → stretch x = 2*|x|
  stretch_le (x) : |x| ≤ 1 → stretch x ≤ 2
  stretch_ge (x) : 1/2 ≤ stretch x
  stretch_big (x) : 2*|x| ≤ stretch x
  parameter_pos : 0 < parameter
  smooth_roundedAbs (x) : SmoothAt R R roundedAbs x
  smooth_stretch (x) : SmoothAt R R stretch x
  rotation : ℝ → ℝ
  rotation_west (x) : x ≤ -parameter → rotation x = 0
  rotation_east (x) : parameter ≤ x → rotation x = 1/2
  rotation_neg (x) : x < 0 → rotation x ∈ Ico (0 : ℝ) (1/4)
  rotation_pos (x) : 0 < x → rotation x ∈ Ioc (1/4 : ℝ) (1/2)
  rotation_zero : rotation 0 = 1/4
  deriv_rotation : 0 < deriv rotation 0
  smooth_rotation (x) : SmoothAt R R rotation x

def ThroughLanes (p : Solid) : Prop := ∃ b, normalCoords p = strandCenter b

namespace BendProfile
variable (m : BendProfile)

abbrev angle (e : Bool) (x : ℝ) : ℝ := sideSign e * m.rotation x

def twistedCenter (e b : Bool) (x : ℝ) : Skein.Euclidean 2 :=
  rotateNormal (m.angle e x) (strandCenter b)

def crossingSupport (e : Bool) (p : Solid) : Prop :=
  ∃ b, normalCoords p = m.twistedCenter e b (axisCoord p)

def smoothingSupport (p : Solid) : Prop := |axisCoord p| = m.roundedAbs (m.stretch (axisCoord p) * p.1.2) ∧ p.2 = 0

lemma roundedAbs_pos (x) : 0 < m.roundedAbs x := m.parameter_pos.trans (m.parameter_lt_roundedAbs x)

lemma stretch_pos (x) : 0 < m.stretch x := (by norm_num : (0 : ℝ) < 1/2).trans_le (m.stretch_ge x)

lemma k_le : m.parameter ≤ 1/4 :=
  (m.parameter_lt_roundedAbs 0).le.trans (m.roundedAbs_le 0 (by simp))

lemma k_half : m.parameter ≤ 1/2 := m.k_le.trans (by norm_num)

lemma smoothAt_angle (e x) : SmoothAt R R (m.angle e) x :=
  (smoothAt_const (sideSign e) (B := R)).mul (m.smooth_rotation x)

lemma angle_not (e x) : m.angle (!e) x = -(m.angle e x) := by
  rw [angle, angle, sideSign_not, neg_mul]

lemma angle_west (e x) (l : x ≤ -m.parameter) : m.angle e x = 0 :=
  (congrArg (fun v => sideSign e * v) (m.rotation_west x l)).trans (mul_zero _)

lemma angle_east (e x) (l : m.parameter ≤ x) : m.angle e x = rowHeight e := by
  rw [angle, m.rotation_east x l, rowHeight]

lemma norm_twistedCenter (e b x) : ‖m.twistedCenter e b x‖ = 1/2 := by
  rw [twistedCenter, norm_rotateNormal, norm_strandCenter]

lemma twistedCenter_west (e b x) (l : x ≤ -m.parameter) :
    m.twistedCenter e b x = strandCenter b := by
  rw [twistedCenter, m.angle_west e x l, rotateNormal_zero]

lemma twistedCenter_east (e b x) (l : m.parameter ≤ x) :
    m.twistedCenter e b x = strandCenter (!b) := by
  rw [twistedCenter, m.angle_east e x l, rotateNormal_half, strandCenter_not]

lemma twistedCenter_not (e b x) : m.twistedCenter e (!b) x = -m.twistedCenter e b x := by
  rw [twistedCenter, strandCenter_not, _root_.map_neg, twistedCenter]

lemma smoothAt_twistedCenter (e b x) :
    SmoothAt R (TangleCategory.Euclidean 2) (m.twistedCenter e b) x :=
  smoothAt_rotateNormal (m.smoothAt_angle e x) (smoothAt_const _)

lemma twistedCenter_zero (e b) :
    m.twistedCenter e b 0 0 = 0 ∧ m.twistedCenter e b 0 1 = sideSign e * rowHeight b := by
  rw [twistedCenter, (rotateNormal_strandCenter ..).1, (rotateNormal_strandCenter ..).2, angle,
      m.rotation_zero]
  have e1 : 2 * Real.pi * (sideSign true * (1/4)) = Real.pi / 2 := by change _ * (1 * _) = _; ring
  have e2 : 2 * Real.pi * (sideSign false * (1/4)) = -(Real.pi / 2) := by change _ * (-1 * _) = _; ring
  cases e
  · rw [e2]; simp [sideSign]
  · rw [e1]; simp [sideSign]

lemma twistedCenter_fst (e b x) :
    m.twistedCenter e b x 0 = Real.cos (2*Real.pi*m.rotation x)* rowHeight b := by
  rw [twistedCenter, (rotateNormal_strandCenter ..).1, angle]
  cases e <;> simp [sideSign]

lemma twistedCenter_left (e x) (l : x < 0) : 0 < m.twistedCenter e true x 0 := by
  rw [m.twistedCenter_fst]
  have ⟨a, b⟩ := m.rotation_neg x l
  exact mul_pos (Real.cos_pos_of_mem_Ioo (by constructor <;> nlinarith [Real.pi_pos])) (by norm_num [rowHeight, sideSign])

lemma twistedCenter_right (e x) (l : 0 < x) : m.twistedCenter e true x 0 < 0 := by
  rw [m.twistedCenter_fst]
  have ⟨a, b⟩ := m.rotation_pos x l
  exact mul_neg_of_neg_of_pos (Real.cos_neg_of_pi_div_two_lt_of_lt
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])) (by norm_num [rowHeight,sideSign])

lemma twistedCenter_deriv (e) : deriv (fun x => m.twistedCenter e true x 0) 0 < 0 := by
  simp_rw [m.twistedCenter_fst]
  have u : DifferentiableAt ℝ m.rotation 0 :=
    (((smoothAt_self_iff ..).mp (m.smooth_rotation 0)).self_of_nhds).differentiableAt (by decide)
  rw [((u.hasDerivAt.const_mul (2*Real.pi)).cos.mul_const (rowHeight true)).deriv, m.rotation_zero,
    show 2*Real.pi*(1/4) = Real.pi/2 by ring, Real.sin_pi_div_two]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num)
    (mul_pos (by positivity) m.deriv_rotation)) (by norm_num [rowHeight,sideSign])

lemma B_small_y {p} (h : m.smoothingSupport p) : |p.1.2| ≤ 1/2 := by
  let x := axisCoord p
  let u := m.stretch x * p.1.2
  have e : |x| = m.roundedAbs u := h.1
  have l : |u| ≤ m.stretch x/2 := by
    rcases le_total (1/4) |u| with t|t
    · rw [m.roundedAbs_eq _ t] at e
      linarith [m.stretch_big x]
    · linarith [m.stretch_ge x]
  rw [show |u| = m.stretch x * |p.1.2| from (abs_mul ..).trans
    (by rw [abs_of_pos (m.stretch_pos _)])] at l
  exact le_of_mul_le_mul_left (by linarith) (m.stretch_pos x)

lemma B_norm {p} (h : m.smoothingSupport p) : ‖normalCoords p‖ ≤ 1/2 := by
  rw [normalCoords, h.2]
  change ‖horizontalNormal _‖ ≤ _
  rw [norm_y]
  exact m.B_small_y h

end BendProfile
end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

variable {M : OpenManifold 3} {o : Orientation.Field M}

abbrev entryPoint (b : Bool) := point (-(3/4)) (rowHeight b) 0

lemma entryPoint_mem (b) : entryPoint b ∈ barrel :=
  ⟨by norm_num [axisCoord], (norm_strandCenter _).le.trans (by norm_num)⟩

def Split (c : Chart o) (a : Ribbon M) : Prop :=
  c.f (entryPoint false) ∉ connectedComponentIn a.s (c.f (entryPoint true))

structure SupportInChart (t : ℝ) (c : Chart o) (a : Ribbon M) (S : Solid → Prop) : Prop where
  support_iff (p) : p ∈ barrel → (c.f p ∈ a.s ↔ S p)
  up (p) : p ∈ barrel → |axisCoord p| ≤ t → c.f p ∈ a.s →
    a.v (c.f p) = derivAt ambientSpace M c.f p Diagram.vertical

def Away (c : Chart o) (a b : Ribbon M) : Prop :=
  EqOn a.v b.v (c.f '' {p ∈ barrel | |axisCoord p| ≤ 1/2})ᶜ

structure CrossingAndResolution (t : ℝ) (c : Chart o) (m : BendProfile) (e : Bool)
    (a p b : Ribbon M) : Prop where
  throughLanes : SupportInChart t c a ThroughLanes
  cross : SupportInChart t c p (m.crossingSupport e)
  bent : SupportInChart t c b m.smoothingSupport
  crossing_agrees_off : Away c a p
  smoothing_agrees_off : Away c a b

def RealizesSplitTriple (Y : Manifold.Collars.OrientedManifold 3) (e : Bool)
    (a p b : Ribbon Y.toOpenManifold) :
    Prop :=
  ∃ c : Chart Y.orientation, ∃ m, CrossingAndResolution (9/10) c m e a p b ∧ Split c a

lemma mem_support_iff (a : Ribbon M) (x) : x ∈ a.s ↔ a.v x ≠ 0 :=
  ⟨fun m e => a.out x m (e ▸ Submodule.zero_mem _),
    fun h => by_contra fun n => h (a.zero x n)⟩

lemma entryPoint_throughLanes (b : Bool) : ThroughLanes (entryPoint b) := ⟨_, rfl⟩

lemma SupportInChart.lower {t s} {c : Chart o} {a S} (h : SupportInChart t c a S) (l : s ≤ t) :
    SupportInChart s c a S :=
  ⟨h.support_iff, fun _ i j => h.up _ i (j.trans l)⟩

lemma CrossingAndResolution.lower {t s} {c : Chart o} {m e a p b}
    (v : CrossingAndResolution t c m e a p b) (l : s ≤ t) :
    CrossingAndResolution s c m e a p b :=
  ⟨v.throughLanes.lower l, v.cross.lower l, v.bent.lower l, v.crossing_agrees_off,
      v.smoothing_agrees_off⟩

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open Manifold.PlanarIsotopy

lemma exists_profile {f : ℝ → ℝ} {a b : ℝ} (ab : a < b)
    (pos : ∀ x ∈ Icc a b, Manifold.Orientation.PreservesOrientationAt
        Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation f x) :
    ∃ p : Manifold.Collars.IncreasingDiffeo, ∀ x ∈ Icc a b, f =ᶠ[𝓝 x] p := by
  have at_x (x) (m : x ∈ Icc a b) : ∃ p : Manifold.Collars.IncreasingDiffeo, f =ᶠ[𝓝 x] p :=
    Manifold.Collars.IncreasingDiffeo.extend_germ (LocalDiffeoAt.smoothAt (pos x m).regular) ((Manifold.Orientation.emitsReal_iff _).mp (pos x m).preserves)
  obtain ⟨p, L⟩ := at_x a ⟨le_rfl, ab.le⟩
  obtain ⟨q, U⟩ := at_x b ⟨ab.le, le_rfl⟩
  let g := fun x => if x < a then p x else if b < x then q x else f x
  have l {x} (m : x < a) : g x = p x := ite_eq_left m
  have u {x} (m : b < x) : g x = q x :=
    (ite_eq_right (ab.trans m).not_gt).trans (ite_eq_left m)
  have eq (x) (m : x ∈ Icc a b) : f =ᶠ[𝓝 x] g := by
    rcases m.1.eq_or_lt with rfl|lo
    · filter_upwards [L, eventually_lt_nhds ab] with y e lt
      simp [g, e, lt.not_gt]
    rcases m.2.eq_or_lt with rfl|hi
    · filter_upwards [U, eventually_gt_nhds ab] with y e lt
      simp [g, e, lt.not_gt]
    filter_upwards [eventually_gt_nhds lo, eventually_lt_nhds hi] with y v w
    simp [g, v.not_gt, w.not_gt]

  have h :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation g := by
    refine Manifold.Orientation.positive_of fun x => ?_
    rcases lt_or_ge x a with v|v
    · exact (p.positive.pointwise x).germ ((eventually_lt_nhds v).mono fun _ m => (l m).symm)
    rcases lt_or_ge b x with w|w
    · exact (q.positive.pointwise x).germ ((eventually_gt_nhds w).mono fun _ m => (u m).symm)
    exact (pos x ⟨v, w⟩).germ (eq _ ⟨v, w⟩)
  have s : ContDiff ℝ ∞ g := h.regular.contMDiff.contDiff
  exact ⟨⟨g, s, fun x => (Manifold.Orientation.emitsReal_iff _).mp (h.preserves x),
        s.continuous.surjective
    (q.top.congr' ((eventually_gt_atTop b).mono fun _ m => (u m).symm))
    (p.bot.congr' ((eventually_lt_atBot a).mono fun _ m => (l m).symm))⟩, eq⟩

lemma exists_circle_extension (p : Manifold.Collars.IncreasingDiffeo) {a b : ℝ} (ab : a < b)
    (l : b < a+1) (k : p b < p a+1) :
    ∃ w : CircleLift, ∀ x ∈ Icc a b, p.fn =ᶠ[𝓝 x] w := by
  let pn :=
    ((Manifold.Collars.IncreasingDiffeo.translate (-1)).trans p).trans
      (Manifold.Collars.IncreasingDiffeo.translate 1)
  obtain ⟨q, i, j, u, v, L, H⟩ :=
    p.splice pn l
      (by simpa [pn, Manifold.Collars.IncreasingDiffeo.translate, Manifold.Collars.IncreasingDiffeo.trans])

  have period : ∀ᶠ x in 𝓝 a, q (x+1) = q x + 1 := by
    have ja : j-1 < a := by linarith
    filter_upwards [eventually_lt_nhds (ab.trans u), eventually_gt_nhds ja] with x h k
    rw [H _ (by linarith), L _ h.le]
    simp [pn, Manifold.Collars.IncreasingDiffeo.translate, Manifold.Collars.IncreasingDiffeo.trans]
  obtain ⟨w, e⟩ := CircleLift.periodize q a period
  exact ⟨_, fun x m =>
    (show p.fn =ᶠ[𝓝 x] q from
      (eventually_lt_nhds (m.2.trans_lt u)).mono fun y t => (L y t.le).symm).trans
      (e x ⟨m.1, m.2.trans l.le⟩).symm⟩

lemma positive_or_negative {n : ℕ} {A B : OpenManifold n} (o : Orientation.Field A)
    (e : Orientation.Field B) {f x}
    (h : LocalDiffeoAt A B f x) :
    Manifold.Orientation.PreservesOrientationAt o e f x ∨
      Manifold.Orientation.PreservesOrientationAt o e.neg f x := by
  rcases Orientation.eq_or_eq_neg (map (AtlasOrientation.derivativeEquiv h) n (o.field x)) (e.field (f x))
    (by simp [B.atlas.dim]) with a|a
  · exact Or.inl ⟨h, a⟩
  · exact Or.inr ⟨h, a⟩

lemma ray_pos (a : ℝ) {z : Circle} (n : z ≠ spin a) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.circleOrientation
      Manifold.Orientation.realOrientation (liftAngle a) z := by
  obtain ⟨t, m, rfl⟩ := spin_lift n
  exact (spin_positive.pointwise t).of_comp_right
    (((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.realOrientation).pointwise t).germ
    (eventually_of_mem (isOpen_Ioo.mem_nhds m) (fun _ h =>
      (liftAngle_spin (Ioo_subset_Ico_self h)).symm)))

abbrev circleModel := CurveShape.loop.dom

lemma wind_up {a b : ℝ} (ab : a < b) (l : b < a+1) {f : ℝ → Circle}
    (h : ∀ x ∈ Icc a b, LocalDiffeoAt R circleModel f x)
    (z : Circle) (miss : ∀ x ∈ Icc a b, f x ≠ z) :
    ∃ w : Circle → Circle, Bijective w ∧ (∀ x, LocalDiffeoAt circleModel circleModel w x) ∧
      ∀ x ∈ Icc a b, f =ᶠ[𝓝 x] w ∘ spin := by
  have am : a ∈ Icc a b := ⟨le_rfl, ab.le⟩
  obtain ⟨g, inv, r, p⟩ :
      ∃ g : Circle → Circle, Involutive g ∧ (∀ x, LocalDiffeoAt circleModel circleModel g x) ∧
      Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation Manifold.Orientation.circleOrientation (g ∘ f) a := by
    rcases positive_or_negative Manifold.Orientation.realOrientation Manifold.Orientation.circleOrientation (h a am) with k|k
    · exact ⟨id, fun _ => rfl, fun _ => localDiffeoAt_id, k⟩
    exact ⟨CurveShape.loop.flip, CurveShape.loop.invol, CurveShape.loop.flip_here,
        k.comp (CurveShape.loop.negative.negL.pointwise _)⟩
  obtain ⟨c, cz⟩ := spin_surj (g z)
  have sr (x) (m : x ∈ Icc a b) :
      Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation Manifold.Orientation.realOrientation (liftAngle c ∘ (g ∘ f)) x :=
    (p.extend isPreconnected_Icc (fun x h' => (r _).comp (h x h')) am m).comp
      (ray_pos c (by rw [cz]; exact inv.injective.ne (miss x m)))
  obtain ⟨u, e⟩ := exists_profile ab sr
  obtain ⟨w, k⟩ := exists_circle_extension u ab l (by
    rw [← (e b ⟨ab.le, le_rfl⟩).eq_of_nhds, ← (e a am).eq_of_nhds]
    exact (liftAngle_mem ..).2.trans_le (by gcongr; exact (liftAngle_mem ..).1))

  refine ⟨g ∘ w.act, inv.bijective.comp ⟨w.act_inj, w.act_surj⟩,
    fun x => (r _).comp (w.act_positive.regular x), fun x m => ?_⟩
  filter_upwards [(e x m).trans (k x m)] with y h
  rw [comp_apply, comp_apply, w.act_spin, ← h, comp_apply, spin_liftAngle, comp_apply, inv]

variable {n : ℕ} {M : OpenManifold n}

structure EmbeddedCircle (a : Ribbon M) (f : Circle → M.X) : Prop where
  reg : ∀ t, ImmersionAt circleModel M f t
  inj : Injective f
  mem : ∀ t, f t ∈ a.s

variable {a : Ribbon M} {f : Circle → M.X}

lemma EmbeddedCircle.sub (h : EmbeddedCircle a f) : range f ⊆ a.s := range_subset_iff.mpr h.mem

lemma EmbeddedCircle.loop_component (h : EmbeddedCircle a f) : FramedCurve.EmbeddedArc M .loop f :=
  ⟨fun _ _ => h.reg _, h.inj.injOn⟩

lemma EmbeddedCircle.join (h : EmbeddedCircle a f) : IsConnected (range f) := by
  rw [← image_univ]
  exact h.loop_component.connected

lemma EmbeddedCircle.component [T2Space M.X] (h : EmbeddedCircle a f) {x} (m : x ∈ range f) :
    range f = connectedComponentIn a.s x := by
  rw [← image_univ]
  exact h.loop_component.eq_of_sub (a.curveSet.component (h.sub m))
    isPreconnected_connectedComponentIn
    (by
      change f '' univ ⊆ _
      rw [image_univ]
      exact h.join.2.subset_connectedComponentIn m h.sub)
    (fun _ t => t.elim)

lemma EmbeddedCircle.map (h : EmbeddedCircle a f) (t) : Filter.map f (𝓝 t) = 𝓝[a.s] f t := by
  obtain ⟨r, rfl⟩ := spin_surj t
  rw [← (spin_here r).map, map_map]
  have i : ImmersionAt R M (f ∘ spin) r := (h.reg _).comp (spin_here r).immersionAt
  exact (a.curveSet.curve _ (h.mem _)).full i
    (tendsto_nhdsWithin_iff.mpr ⟨i.smoothAt.continuous, Eventually.of_forall fun _ => h.mem _⟩)

lemma EmbeddedCircle.follow (h : EmbeddedCircle a f) {g : ℝ → M.X} {x}
    (i : ImmersionAt R M g x) (m : ∀ᶠ y in 𝓝 x, g y ∈ a.s)
    (t : g x ∈ range f) :
    LocalDiffeoAt R circleModel (invFun f ∘ g) x ∧ g =ᶠ[𝓝 x] f ∘ invFun f ∘ g := by
  obtain ⟨z, e⟩ := t
  obtain ⟨r, _, p, q⟩ := i.change (h.reg z) e.symm (uniqueMDiffOn_univ _ trivial) (by
    rw [nhdsWithin_univ, h.map, e]; exact tendsto_nhdsWithin_iff.mpr ⟨i.smoothAt.continuous, m⟩)
  rw [nhdsWithin_univ] at q
  have k : r =ᶠ[𝓝 x] invFun f ∘ g := q.mono fun y e => by
    rw [comp_apply, e, comp_apply]
    exact (leftInverse_invFun h.inj _).symm
  exact ⟨(p.congr k).localDiffeoAt rfl, q.trans (k.fun_comp f)⟩

lemma exists_embeddedCircle [T2Space M.X] {x} (m : x ∈ a.s) :
    ∃ f, EmbeddedCircle a f ∧ x ∈ range f := by
  obtain ⟨ι, _, g, h, e⟩ := loops a.compact a.interiorPoint
  rw [← e] at m
  obtain ⟨i, t, _, rfl⟩ := mem_iUnion.mp m
  refine ⟨g i, ⟨fun y => (h.embeddedArc i).reg y trivial,
    fun _ _ => (h.embeddedArc i).inj trivial trivial, ?_⟩, mem_range_self t⟩
  rw [← e]
  exact fun y => route_subset i ⟨y, trivial, rfl⟩

def angularParam (x : ℝ) := x / 4 + 1/2

def angularParamBack (t : ℝ) := (t - 1/2) * 4

def circleParam (x : ℝ) := spin (angularParam x)

lemma angularParam_bt (x) : angularParamBack (angularParam x) = x := by
  unfold angularParamBack angularParam; ring

lemma angularParam_tb (t) : angularParam (angularParamBack t) = t := by
  unfold angularParam angularParamBack; ring

lemma angularParam_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation angularParam :=
  Manifold.Orientation.positive_real (by unfold angularParam; fun_prop)
    (fun x => by unfold angularParam; rw [(((hasDerivAt_id' x).div_const 4).add_const (1/2)).deriv]; norm_num)

lemma angularParamBack_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation angularParamBack :=
  angularParam_pos.inverse angularParam_bt (fun t => ⟨_, angularParam_tb t⟩)

lemma circleParam_pos :
    Manifold.Orientation.PreservesOrientation Manifold.Orientation.realOrientation
      Manifold.Orientation.circleOrientation circleParam :=
  angularParam_pos.comp spin_positive

lemma circleParam_here (x) : LocalDiffeoAt R circleModel circleParam x := circleParam_pos.regular x

lemma angularParam_mem {x : ℝ} (m : |x| ≤ 1) : angularParam x ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨l, u⟩ := abs_le.mp m
  unfold angularParam
  constructor <;> linarith

lemma angularParam_unique {x t : ℝ} (m : |x| ≤ 1) (s : t ∈ seg)
    (e : circleParam x = spin t) : angularParam x = t := by
  have ⟨l, u⟩ := angularParam_mem m
  rcases lt_trichotomy (angularParam x) t with k|k|k
  · exact (spin_ne k (by linarith [s.2]) e).elim
  · exact k
  exact (spin_ne k (by linarith [s.1]) e.symm).elim

def angularCoordinate (z : Circle) := angularParamBack (liftAngle 0 z)

lemma angularCoordinate_circleParam {x} (m : |x| ≤ 1) : angularCoordinate (circleParam x) = x := by
  unfold angularCoordinate circleParam
  rw [liftAngle_spin (by simpa using Ioo_subset_Ico_self (angularParam_mem m)), angularParam_bt]

structure EmbeddedArc (a : Ribbon M) (g : ℝ → M.X) : Prop where
  reg (x : ℝ) : |x| < 1 → ImmersionAt R M g x
  inj : InjOn g {x | |x| < 1}
  mem (x) : |x| < 1 → g x ∈ a.s

lemma EmbeddedArc.embeddedCircle [T2Space M.X] {g : ℝ → M.X} (h : LocalCrossings.EmbeddedArc a g)
    {r : ℝ} (rp : 0 < r) (r1 : r < 1) :
    ∃ f, EmbeddedCircle a f ∧ ∀ x : ℝ, |x| ≤ r → g =ᶠ[𝓝 x] f ∘ circleParam := by
  obtain ⟨f, c, m⟩ := exists_embeddedCircle (h.mem 0 (by simp))
  let S := {x : ℝ | |x| < 1}
  have s : S = Ioo (-1) 1 := Set.ext fun x => (abs_lt : |x| < 1 ↔ _)
  have op : IsOpen S := s.symm ▸ isOpen_Ioo
  have pc : IsPreconnected S := s.symm ▸ isPreconnected_Ioo

  have sub : g '' S ⊆ range f := by
    rw [c.component m]
    exact (pc.image g
        (fun x k => (h.reg x k).smoothAt.continuous.continuousWithinAt)).subset_connectedComponentIn
      ⟨_, by simp [s], rfl⟩ (image_subset_iff.mpr fun _ k => h.mem _ k)
  let q := invFun f ∘ g
  have Q (x : ℝ) (k : x ∈ S) : LocalDiffeoAt R circleModel q x ∧ g =ᶠ[𝓝 x] f ∘ q :=
    c.follow (h.reg x k) (eventually_of_mem (op.mem_nhds k) h.mem) (sub ⟨_, k, rfl⟩)
  obtain ⟨y, l, u⟩ := exists_between r1
  have Y : y ∈ S := abs_lt.mpr ⟨by linarith, u⟩
  have b {t} (k : t ∈ Icc (angularParam (-r)) (angularParam r)) : |angularParamBack t| ≤ r := by
    unfold angularParam at k; unfold angularParamBack
    rw [abs_le]; constructor <;> linarith [k.1, k.2]
  obtain ⟨w, bij, j, e⟩ := wind_up (show angularParam (-r) < angularParam r by unfold angularParam; linarith)
    (by unfold angularParam; linarith)
    (f := q ∘ angularParamBack)
    (fun t k => (Q _ ((b k).trans_lt r1)).1.comp (angularParamBack_pos.regular _))
    (q y)
    (fun t k v => l.not_ge (by
      rw [← h.inj ((b k).trans_lt r1) Y
        (((Q _ ((b k).trans_lt r1)).2.eq_of_nhds.trans (congrArg f v)).trans
          (Q y Y).2.eq_of_nhds.symm)]
      exact (abs_le.mp (b k)).2))

  refine ⟨f ∘ w, ⟨fun t => (c.reg _).comp (j t).immersionAt, c.inj.comp bij.1, fun t => c.mem _⟩,
    fun x k => ((Q _ (k.trans_lt r1)).2).trans ?_⟩
  have K : angularParam x ∈ Icc (angularParam (-r)) (angularParam r) := by
    obtain ⟨p, r⟩ := abs_le.mp k
    unfold angularParam; constructor <;> linarith
  filter_upwards [(LocalDiffeoAt.continuous (angularParam_pos.regular x)).eventually (e _ K)] with y
    v
  rw [comp_apply, angularParam_bt] at v
  exact congrArg f v

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
