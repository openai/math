import OAI.Geometry.ExoticSphere.PageFibration.NodeFlow
import OAI.Geometry.ExoticSphere.PageFibration.WindingNumber

/-!
Radial models of the orbit surfaces give height and angle coordinates on both sides of the central
region.
-/

/-! Planar models of orbit pants in `P`, `C`=side Q case C, `B`=side Q case B. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace PageFibration
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting Manifold.Surface
open Set Function Filter _root_.Topology
open Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
  Manifold.PlanarIsotopy Skein.FramedCurve

variable {s t : ℝ} {z : ℂ}

def lo : ℝ := 256/22-16

def seamInterval := Ioo lo 6

def wide := Icc (-6.5 : ℝ) 6.5

lemma wide_of (h : s ∈ seamInterval) : s ∈ wide :=
  ⟨(by norm_num [lo] : (-6.5 : ℝ) ≤ lo).trans h.1.le,
   h.2.le.trans (by norm_num)⟩

lemma seamInterval_of (h : s ∈ Icc (-4 : ℝ) 4) : s ∈ seamInterval :=
  ⟨(by norm_num [lo] : lo < -4).trans_le h.1,
   h.2.trans_lt (by norm_num)⟩

lemma seamInterval_zero : (0 : ℝ) ∈ seamInterval := by norm_num [seamInterval, lo]

inductive PuncturedDisk | leftProduct | rightProduct | rightCable
deriving DecidableEq

namespace PuncturedDisk

def rightModel (k : Bool) : PuncturedDisk := if k then rightProduct else rightCable

def productModel (b : Bool) : PuncturedDisk := if b then rightProduct else leftProduct

def part (k b : Bool) : PuncturedDisk := if b then rightModel k else leftProduct

variable (r : PuncturedDisk)

def side := r != leftProduct

def orientHeight (s : ℝ) := if r.side then -s else s

def edge := if r.side then lo else 6

def powRad (t : ℝ) := if r = rightCable then t^2 else t

def radiusAtHeight (s : ℝ) := r.powRad (PageCharts.radiusAtHeight r.side s)

def altitude (t : ℝ) := heightOfRadius r.side (if r = rightCable then Real.sqrt t else t)

def radius := r.powRad 22

def left : ℂ := if r = rightCable then 0 else -1

def hole (i : Bool) : ℂ := if i then 1 else r.left

def disk : Set ℂ := {z | ‖z‖ < r.radius ∧ z ≠ r.left ∧ z ≠ 1}

def height (z : ℂ) := r.altitude ‖z‖

lemma pc_side (b : Bool) : (productModel b).side = b := by cases b <;> rfl

lemma pc_disk (b : Bool) : (productModel b).disk = twicePuncturedDisk := by cases b <;> rfl

lemma pc_h (b : Bool) (z : ℂ) : (productModel b).height z = heightOfRadius b ‖z‖ := by
  cases b <;> rfl

lemma Q_side (k : Bool) : (rightModel k).side = true := by cases k <;> rfl

lemma part_side (k b : Bool) : (part k b).side = b := by cases b; rfl; exact Q_side k

lemma out_out (s : ℝ) : r.orientHeight (r.orientHeight s) = s := by
  simp [orientHeight]; split <;> simp

lemma out_injective : Injective r.orientHeight := (show Involutive _ from r.out_out).injective

lemma edge_wide : r.edge ∈ wide := by
  unfold edge; split <;> norm_num [wide, lo]

lemma rad_edge : r.radiusAtHeight r.edge = r.radius := by
  unfold PuncturedDisk.radiusAtHeight edge radius
  congr 1
  cases r.side <;> norm_num [PageCharts.radiusAtHeight, lo]

lemma out_lt_edge (hs : s ∈ seamInterval) : r.orientHeight s < r.orientHeight r.edge := by
  unfold orientHeight edge; split; exact neg_lt_neg hs.1; exact hs.2

private lemma six (hs : s ∈ wide) : 0 < 16 + s := by linarith [hs.1]

private lemma higher (hs : s ∈ wide) : 10 < PageCharts.radiusAtHeight true s :=
  (lt_div_iff₀ (six hs)).mpr (by linarith [hs.2])

lemma rad_hi (hs : s ∈ wide) : 9 < r.radiusAtHeight s := by
  cases r
  · change 9 < 16 + _
    linarith [hs.1]
  · exact lt_trans (by norm_num) (higher hs)
  · change 9 < PageCharts.radiusAtHeight true s ^ 2
    nlinarith [higher hs]

lemma rad_pos (hs : s ∈ wide) : 0 < r.radiusAtHeight s := lt_trans (by norm_num) (r.rad_hi hs)

lemma lt_rad (hs : s ∈ wide) (ht : 0 ≤ t) :
    t < r.radiusAtHeight s ↔ r.orientHeight (r.altitude t) < r.orientHeight s := by
  have aux (x : ℝ) : x < PageCharts.radiusAtHeight true s ↔ -heightOfRadius true x < -s := by
    unfold heightOfRadius; dsimp
    rw [neg_lt_neg_iff, lt_sub_iff_add_lt, add_comm s,
      lt_div_iff₀ (by positivity), mul_comm, ← lt_div_iff₀ (six hs),
      max_lt_iff]
    exact (and_iff_left (higher hs)).symm
  cases r
  · change t < 16 + s ↔ t - 16 < s
    constructor <;> intro <;> linarith
  · exact aux t

  · exact (Real.sqrt_lt ht (rightProduct.rad_pos hs).le).symm.trans (aux _)

lemma le_rad (hs : s ∈ wide) :
    t ≤ r.radiusAtHeight s ↔ r.orientHeight (r.altitude t) ≤ r.orientHeight s := by
  have aux (x : ℝ) : x ≤ PageCharts.radiusAtHeight true s ↔ -heightOfRadius true x ≤ -s := by
    unfold heightOfRadius; dsimp
    rw [neg_le_neg_iff, le_sub_iff_add_le, add_comm s,
      le_div_iff₀ (by positivity), mul_comm, ← le_div_iff₀ (six hs),
      max_le_iff]
    exact (and_iff_left (higher hs).le).symm
  cases r
  · change t ≤ 16 + s ↔ t - 16 ≤ s
    constructor <;> intro <;> linarith
  · exact aux t
  · exact (Real.sqrt_le_iff.trans (and_iff_right (rightProduct.rad_pos hs).le)).symm.trans (aux _)

lemma eq_rad (hs : s ∈ wide) (ht : 0 ≤ t) :
    t = r.radiusAtHeight s ↔ r.altitude t = s := by
  conv_rhs => rw [← r.out_injective.eq_iff]
  simp only [le_antisymm_iff]
  exact and_congr (r.le_rad hs) (not_lt.symm.trans ((r.lt_rad hs ht).not.trans not_lt))

lemma altitude_rad (hs : s ∈ wide) : r.altitude (r.radiusAtHeight s) = s :=
  (r.eq_rad hs (r.rad_pos hs).le).mp rfl

lemma rad_lt (hs : s ∈ wide) (ht : t ∈ wide) :
    r.radiusAtHeight s < r.radiusAtHeight t ↔ r.orientHeight s < r.orientHeight t := by
  rw [lt_rad _ ht (r.rad_pos hs).le, altitude_rad _ hs]

lemma rad_in (hs : s ∈ seamInterval) : r.radiusAtHeight s < r.radius := by
  rw [← rad_edge, rad_lt _ (wide_of hs) r.edge_wide]
  exact r.out_lt_edge hs

lemma h_continuous : Continuous r.height := by
  unfold PuncturedDisk.height altitude
  split
  · exact (heightOfRadius_continuous _).comp (continuous_norm.sqrt)
  · exact (heightOfRadius_continuous _).comp continuous_norm

lemma h_edge (hz : z ∈ r.disk) : r.orientHeight (r.height z) < r.orientHeight r.edge :=
  (r.lt_rad r.edge_wide (norm_nonneg _)).mp (by rw [rad_edge]; exact hz.1)

lemma norm_rad (hs : s ∈ wide) :
    ‖z‖ = r.radiusAtHeight s ↔ r.height z = s := r.eq_rad hs (norm_nonneg z)

lemma disk_open : IsOpen r.disk :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl)

lemma disk_iff : z ∈ r.disk ↔ ‖z‖ < r.radius ∧ ∀ i, z ≠ r.hole i := by
  simp [PuncturedDisk.disk, hole]

lemma hole_norm (i : Bool) : ‖r.hole i‖ ≤ 1 := by
  unfold hole left; split; simp; split <;> simp

lemma disk_outer (l : 1 < ‖z‖) (h : ‖z‖ < r.radius) : z ∈ r.disk := by
  refine r.disk_iff.mpr ⟨h, ?_⟩
  rintro i rfl; exact not_lt.mpr (r.hole_norm i) l

lemma disk_rad (hs : s ∈ seamInterval) (hz : ‖z‖ = r.radiusAtHeight s) : z ∈ r.disk :=
  r.disk_outer (by rw [hz]; linarith [r.rad_hi (wide_of hs)])
    (hz.trans_lt (r.rad_in hs))

lemma out_wide (hs : s ∈ wide) : r.orientHeight s ∈ wide := by
  unfold orientHeight; split
  · obtain ⟨a, b⟩ := hs
    constructor <;> linarith
  exact hs

lemma positive_rad (hs : s ∈ wide) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation
      Manifold.Orientation.realOrientation (r.radiusAtHeight ∘ r.orientHeight) s := by
  have pos :
      Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation
        Manifold.Orientation.realOrientation (fun y : ℝ => 256/(16+ -y)) s := by
    have h : 0 < 16 + -s := by linarith [hs.2]
    apply Manifold.Orientation.positiveAt_real
    · filter_upwards [(continuous_const.add continuous_id.neg).continuousAt.eventually
        (eventually_gt_nhds h)] with y hy
      exact contDiffAt_const.div (by fun_prop) (ne_of_gt hy)
    erw [((hasDerivAt_const _ (256 : ℝ)).div
      ((hasDerivAt_const _ _).add (hasDerivAt_id' s).neg) h.ne').deriv]
    apply div_pos (by norm_num) (by positivity)
  cases r
  · exact (Manifold.Orientation.positive_real_add 16).pointwise s

  · exact pos
  · have sq :
        Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation
          Manifold.Orientation.realOrientation (fun t : ℝ => t^2) (rightProduct.radiusAtHeight
            (-s)) := by
      apply Manifold.Orientation.positiveAt_real (Eventually.of_forall (fun _ => by fun_prop))
      simp; exact rightProduct.rad_pos (rightProduct.out_wide hs)
    exact pos.comp sq

end PuncturedDisk

lemma unitDirection_eq_polarAngle : unitDirection = polarAngle := by
  ext z
  by_cases h : z ≠ 0
  · rw [unitDirection_val h, polarAngle, dite_eq_left h]
    simp [Complex.real_smul, div_eq_inv_mul]
  rw [unitDirection, polarAngle, dite_eq_right h, dite_eq_left (not_ne_iff.mp h)]

lemma smoothAt_unitDirection (h : z ≠ 0) : SmoothAt ComplexPlane smoothCircle unitDirection z := by
  rw [unitDirection_eq_polarAngle]; exact smoothAt_polarAngle h

lemma unitDirection_polarPoint (x : Circle) (hs : 0 < s) : unitDirection (polarPoint x s) = x := by
  rw [unitDirection_eq_polarAngle, polarAngle_polarPoint x hs]

lemma polarPoint_unitDirection (z : ℂ) : polarPoint (unitDirection z) ‖z‖ = z := by
  rw [unitDirection_eq_polarAngle, polarPoint_polarAngle]

namespace PuncturedDisk
variable (r : PuncturedDisk)

def outer (x : Circle) (s : ℝ) := polarPoint x (r.radiusAtHeight s)

lemma unitDirection_outer (x) (hs : s ∈ wide) : unitDirection (r.outer x s) = x :=
  unitDirection_polarPoint _ (r.rad_pos hs)

lemma outer_reach (hs : s ∈ wide) (hz : r.height z = s) :
    r.outer (unitDirection z) s = z := by
  rw [outer, ← (r.norm_rad hs).mpr hz, polarPoint_unitDirection]

lemma norm_outer (x) (hs : s ∈ wide) : ‖r.outer x s‖ = r.radiusAtHeight s :=
  polarPoint_norm _ (r.rad_pos hs).le

lemma h_outer (x) (hs : s ∈ wide) : r.height (r.outer x s) = s :=
  (r.norm_rad hs).mp (r.norm_outer _ hs)

lemma outer_mem (x) (hs : s ∈ seamInterval) : r.outer x s ∈ r.disk :=
  r.disk_rad hs (r.norm_outer _ (wide_of hs))

lemma outer_pos (x) (hs : s ∈ wide) :
    Manifold.Orientation.PreservesOrientationAt (Manifold.Orientation.rightFirst
        Manifold.Orientation.circleOrientation Manifold.Orientation.realOrientation)
      Manifold.Orientation.complexOrientation
      (fun p : Circle × ℝ => r.outer p.1 (r.orientHeight p.2)) (x, s) :=
  (((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.circleOrientation).pointwise x).prod (r.positive_rad hs)).comp
    (Manifold.Orientation.positiveAt_polar x (r.rad_pos (r.out_wide hs)))

end PuncturedDisk
open PuncturedDisk

lemma tip_h (b : Bool) (y) (hs : s ∈ seamInterval) :
    heightOfRadius b ‖annulusCoords b (y, s)‖ = s := by
  cases b
  · exact leftProduct.h_outer y⁻¹ (wide_of hs)
  · exact rightProduct.h_outer y (wide_of hs)

lemma tip_mem (b : Bool) (y) (hs : s ∈ seamInterval) :
    annulusCoords b (y, s) ∈ twicePuncturedDisk := by
  cases b
  · exact leftProduct.outer_mem y⁻¹ hs
  · exact rightProduct.outer_mem y hs

lemma tip_reach (b : Bool) (hs : s ∈ seamInterval) (hz : heightOfRadius b ‖z‖ = s) :
    ∃ y, annulusCoords b (y, s) = z := by
  cases b
  · refine ⟨(unitDirection z)⁻¹, ?_⟩
    change leftProduct.outer ((unitDirection z)⁻¹)⁻¹ s = z
    rw [inv_inv]; exact leftProduct.outer_reach (wide_of hs) hz
  exact ⟨_, rightProduct.outer_reach (wide_of hs) hz⟩

lemma tips_mul (y) (hs : s ∈ seamInterval) :
    annulusCoords false (y, s) * annulusCoords true (y, s) = 256 := by
  have p : (16 : ℂ) + s ≠ 0 := by
    exact_mod_cast (show 0 < 16 + s from leftProduct.rad_pos (wide_of hs)).ne'
  have u : (y : ℂ) ≠ 0 := by simp
  simp [annulusCoords, PageCharts.radiusAtHeight, Complex.real_smul]
  field_simp

lemma tips_of_mul {w} (hz : z ∈ twicePuncturedDisk) (hw : w ∈ twicePuncturedDisk)
    (e : z * w = 256) :
    ∃ s ∈ seamInterval, ∃ y, annulusCoords false (y, s) = z ∧ annulusCoords true (y, s) = w := by
  have n : z ≠ 0 := left_ne_zero_of_mul (e.trans_ne (by norm_num))
  have l : ‖z‖ * ‖w‖ = 256 := by rw [← norm_mul, e]; norm_num
  have g : heightOfRadius false ‖z‖ ∈ seamInterval :=
    ⟨by unfold lo; change _ < _ - 16; nlinarith [norm_pos_iff.mpr n, hw.1],
     leftProduct.h_edge hz⟩
  obtain ⟨y, f⟩ := tip_reach false g rfl
  exact ⟨_, g, y, f, mul_left_cancel₀ n ((f ▸ tips_mul y g).trans e.symm)⟩

/-! The squared coordinate of B. -/

lemma square_pos (hz : z ≠ 0) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
      Manifold.Orientation.complexOrientation (fun z : ℂ => z^2) z :=
  Manifold.Orientation.positiveAt_holo (analyticAt_id.pow _) (hasDerivAt_pow _ _) (by simp [hz])

lemma square_disk : z^2 ∈ rightCable.disk ↔ z ∈ twicePuncturedDisk ∧ z ≠ 0 := by
  change ‖z^2‖ < 22^2 ∧ z^2 ≠ 0 ∧ z^2 ≠ 1 ↔
    (‖z‖ < 22 ∧ z ≠ -1 ∧ z ≠ 1) ∧ z ≠ 0
  rw [norm_pow, sq_lt_sq₀ (norm_nonneg _) (by norm_num)]
  simp only [Ne, sq_eq_one_iff, not_or, sq_eq_zero_iff]
  tauto

lemma square_h (z : ℂ) : rightCable.height (z^2) = heightOfRadius true ‖z‖ := by
  change heightOfRadius true (Real.sqrt _) = _
  rw [norm_pow, Real.sqrt_sq (norm_nonneg _)]

lemma unitDirection_square (hz : z ≠ 0) : unitDirection (z^2) = (unitDirection z)^2 := by
  rw [sq, sq, unitDirection_mul hz hz]

lemma square_outer (x) (s) :
    (annulusCoords true (x, s))^2 = rightCable.outer (x^2) s := by
  change ((PageCharts.radiusAtHeight true s) • (x : ℂ))^2 = (PageCharts.radiusAtHeight true s)^2 •
    (↑(x^2) : ℂ)
  simp [Complex.real_smul, mul_pow]

end PageFibration

end

end OAI.Geometry.ExoticSphere
