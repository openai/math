module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Frame
public import OAI.Analysis.Calculus.RightDerivative.Calculus
public import OAI.Analysis.Calculus.JetBounds.Basic
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FlatCoordinates
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open scoped FastVector

namespace VorticityPreparation.VortexLayer

namespace Frame

variable (f : Frame) {t : ℝ}

/-- Anisotropy (one if using transported longitude). -/
def aspect (t : ℝ) := f.R t ^ 3 * f.k t

def up (t : ℝ) : Mat 3 3 := f.R t • vertScale (f.aspect t)⁻¹

def down (t : ℝ) : Mat 3 3 := (f.R t)⁻¹ • vertScale (f.aspect t)

lemma aspect_ne (hR : f.R t ≠ 0) (hk : f.k t ≠ 0) : f.aspect t ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hR) hk

lemma up_down (hR : f.R t ≠ 0) (hk : f.k t ≠ 0) :
    (f.up t).comp (f.down t) = 1 := by
  ext x : 1
  simp only [up, down, ContinuousLinearMap.comp_apply, smul_apply,
    map_smul, smul_smul, inv_mul_cancel₀ hR, one_smul,
    vertScale_inv_cancel (f.aspect_ne hR hk), one_apply_eq_self]

lemma down_up (hR : f.R t ≠ 0) (hk : f.k t ≠ 0) :
    (f.down t).comp (f.up t) = 1 := by
  ext x : 1
  simp only [up, down, ContinuousLinearMap.comp_apply, smul_apply,
    map_smul, smul_smul, mul_inv_cancel₀ hR, one_smul,
    vertScale_cancel_inv (f.aspect_ne hR hk), one_apply_eq_self]

lemma invertible_down (hR : f.R t ≠ 0) (hk : f.k t ≠ 0) :
    (f.down t).IsInvertible :=
  .of_inverse (f.down_up hR hk) (f.up_down hR hk)

lemma inverse_down (hR : f.R t ≠ 0) (hk : f.k t ≠ 0) :
    (f.down t).inverse = f.up t :=
  ContinuousLinearMap.inverse_eq (f.down_up hR hk) (f.up_down hR hk)

lemma ax_down (hR : f.R t ≠ 0) :
    (f.ax t).comp (f.down t) = vertScale (f.k t) := by
  ext x : 1
  simp only [Chart.ax, down, ContinuousLinearMap.comp_apply, smul_apply,
    map_smul, smul_smul, inv_mul_cancel₀ hR, one_smul,
    vertScale_comp_apply, aspect, inv_mul_cancel_left₀ (pow_ne_zero 3 hR)]

lemma col_eq (hR : f.R t ≠ 0) (x : R3) :
    f.col t x = (f.L t x).comp (f.down t) := by
  rw [col, Chart.L, ContinuousLinearMap.comp_assoc, f.ax_down hR]

lemma inverse_col (hR : f.R t ≠ 0) (hk : f.k t ≠ 0) (x : R3) :
    (f.col t x).inverse = (f.up t).comp (f.L t x).inverse := by
  rw [f.col_eq hR, (f.invertible_down hR hk).inverse_comp_of_right,
    f.inverse_down hR hk]

lemma det_col {I : Set ℝ} {x : R3} (hc : IsChart f.toChart I) (ht : t ∈ I)
    (hx : x ∈ f.dom) : (f.col t x).det = f.k t := by
  rw [col, det_comp_clm, det_vertScale, hc.vol t ht x hx, one_mul]

lemma k_ne (hg : f.fast = false) (hR : f.R t ≠ 0) : f.k t ≠ 0 := by
  simp [k, hg, hR]

lemma aspect_graph (hg : f.fast = false) (hR : f.R t ≠ 0) : f.aspect t = 1 := by
  simp only [aspect, k, hg, Bool.false_eq_true, ↓reduceIte, mul_inv_cancel₀ (pow_ne_zero _ hR)]

lemma up_graph (hg : f.fast = false) (hR : f.R t ≠ 0) : f.up t = f.R t • (1 : Mat 3 3) := by
  rw [up, f.aspect_graph hg hR, inv_one, vertScale_one]

lemma down_graph (hg : f.fast = false) (hR : f.R t ≠ 0) :
    f.down t = (f.R t)⁻¹ • (1 : Mat 3 3) := by
  rw [down, f.aspect_graph hg hR, vertScale_one]

lemma col_graph (hg : f.fast = false) (hR : f.R t ≠ 0) (x : R3) :
    f.col t x = (f.R t)⁻¹ • f.L t x := by
  rw [f.col_eq hR, f.down_graph hg hR]
  ext y : 1
  simp

lemma inverse_col_graph (hg : f.fast = false) (hR : f.R t ≠ 0) (x : R3) :
    (f.col t x).inverse = f.R t • (f.L t x).inverse := by
  rw [f.inverse_col hR (f.k_ne hg hR), f.up_graph hg hR]
  rfl

end Frame

namespace FrameScales

variable {f : Frame} {t M : ℝ} (h : FrameScales f t M)

include h

lemma aspect_pos : 0 < f.aspect t := mul_pos (pow_pos h.R_pos _) h.k_pos

lemma norm_up : ‖f.up t‖ ≤ f.unit t := by
  have hR := h.R_pos
  rw [Frame.up, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_vertScale_le _) hR.le
    _ = f.unit t := by
      rw [abs_of_pos (inv_pos.mpr h.aspect_pos), mul_max_of_nonneg _ _ hR.le, mul_one]
      have eq : f.aspect t = f.R t * (f.R t ^ 2 * f.k t) := by unfold Frame.aspect; ring
      rw [eq, mul_inv, mul_inv_cancel_left₀ hR.ne', Frame.unit]

lemma unit_eq : f.R t * f.unit t * f.k t = max (f.R t)⁻¹ (f.R t ^ 2 * f.k t) := by
  have hR := h.R_pos
  have hk := h.k_pos
  rw [Frame.unit, mul_max_of_nonneg _ _ hR.le, max_mul_of_nonneg _ _ hk.le, max_comm]
  congr 1
  · field_simp
  · rw [sq]

lemma norm_down : ‖f.down t‖ ≤ f.R t * f.unit t * f.k t := by
  have hR := h.R_pos
  rw [Frame.down, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_vertScale_le _) (by positivity)
    _ = _ := by
      rw [abs_of_pos h.aspect_pos, mul_max_of_nonneg _ _ (by positivity), mul_one, h.unit_eq]
      have eq : f.aspect t = f.R t * (f.R t ^ 2 * f.k t) := by unfold Frame.aspect; ring
      rw [eq, inv_mul_cancel_left₀ hR.ne']

lemma norm_down_one : ‖f.down t‖ ≤ 1 := by
  refine h.norm_down.trans ?_
  rw [h.unit_eq]
  exact max_le (inv_le_one_of_one_le₀ h.R_one) h.k_small

lemma unit_graph (hg : f.fast = false) : f.unit t = f.R t := by
  have hk : f.k t = (f.R t ^ 3)⁻¹ := by simp [Frame.k, hg]
  have hR := h.R_pos
  have eq : (f.R t ^ 2 * (f.R t ^ 3)⁻¹)⁻¹ = f.R t := by field_simp
  rw [Frame.unit, hk, eq, max_self]

lemma unit_mul_b_le : f.unit t * f.b t ≤ 1 := by
  rw [Frame.b]
  split
  · exact (mul_inv_le_iff₀ h.V_pos).mpr (by simpa using h.unit_le)
  · rw [h.unit_graph (by simp_all), mul_inv_cancel₀ h.R_pos.ne']

end FrameScales

/-! ### Regularity and velocity-frame readings -/

open Set

section
open scoped ContDiff

namespace Frame

lemma beta_add (f : Frame) (t x) {u v : R3 → R3}
    (hu : DifferentiableAt ℝ u (f.F t x)) (hv : DifferentiableAt ℝ v (f.F t x)) :
    f.beta t x (u + v) = f.beta t x u + f.beta t x v := by
  dsimp only [beta]
  rw [fderiv_add hu hv,
      ← (inferInstance : Module ℝ (R3 × Mat 3 3)).smul_add]
  rfl

lemma beta_sub (f : Frame) (t x) {u v : R3 → R3}
    (hu : DifferentiableAt ℝ u (f.F t x)) (hv : DifferentiableAt ℝ v (f.F t x)) :
    f.beta t x (u - v) = f.beta t x u - f.beta t x v := by
  rw [eq_sub_iff_add_eq, ← f.beta_add _ _ (hu.sub hv) hv, sub_add_cancel]

lemma beta_smul (f : Frame) (t x) (s : ℝ) {u : R3 → R3}
    (hu : DifferentiableAt ℝ u (f.F t x)) :
    f.beta t x (s • u) = s • f.beta t x u := by
  dsimp only [beta]
  rw [fderiv_const_smul hu, smul_comm s]; rfl

end Frame

namespace IsChart
open VortexLayer.Frame

variable {f : Frame} {I : Set ℝ} (hc : IsChart f.toChart I)
include hc

omit hc in
lemma span_cont {p : Chart} (h : IsChart p I) : ContinuousOn (fun t => (p.R t ^ 3)⁻¹) I :=
  (h.R_cont.pow 3).inv₀ fun _ ht => pow_ne_zero _ (h.R_pos ht).ne'

lemma c_cont : ContinuousOn f.c I := by
  unfold c
  cases f.fast
  · exact hc.R_cont.rpow_const fun _ ht => .inl (hc.R_pos ht).ne'
  · exact continuousOn_const

lemma m_cont : ContinuousOn f.m I := by
  unfold m
  split
  · exact continuousOn_const
  · exact hc.span_cont

lemma b_cont : ContinuousOn f.b I := by
  unfold b
  split
  · exact continuousOn_const
  · exact hc.R_cont.inv₀ fun _ ht => (hc.R_pos ht).ne'

lemma k_cont : ContinuousOn f.k I := by
  unfold k
  split
  · exact continuousOn_const
  · exact hc.span_cont

lemma inv_b_cont : ContinuousOn (fun t => (f.b t)⁻¹) I := by
  unfold b
  split
  · exact continuousOn_const
  · simpa using hc.R_cont

lemma col_cx : SpatialContDiffOn ∞ f.col (I ×ˢ f.dom) := by
  have h : SpatialContDiffOn ∞ (fun t _ => vertScale (f.k t)) (I ×ˢ f.dom) :=
    cxOn_param ((continuous_vertScale.comp_continuousOn hc.k_cont).comp
      continuousOn_fst fun _ hp => hp.1)
  exact (hc.cx_fderiv.prodMk h).postcomp (fun p => p.1.comp p.2)
    (contDiff_fst.clm_comp contDiff_snd)

end IsChart

namespace Frame

/-- Continuity of the velocity reading at a flat chart point. -/
lemma beta_cont (f : Frame) {I} (hc : IsChart f.toChart I) {t x} (ht : t ∈ I) (hx : x ∈ f.dom)
    {v : ℝ → R3 → R3}
    (hv : ContinuousWithinAt (fun p => v p.1 p.2) (I ×ˢ univ) (t, f.F t x))
    (hd : ContinuousWithinAt (fun p => fderiv ℝ (v p.1) p.2) (I ×ˢ univ) (t, f.F t x)) :
    ContinuousWithinAt (fun p => f.beta p.1 p.2 (v p.1)) (I ×ˢ f.dom) (t, x) := by
  have hp : (t, x) ∈ I ×ˢ f.dom := ⟨ht, hx⟩
  have hq := continuousWithinAt_fst.prodMk (hc.smooth.continuousOn _ hp)
  have hmap : MapsTo (fun p => (p.1, f.F p.1 p.2)) (I ×ˢ f.dom) (I ×ˢ univ) :=
    fun _ h => ⟨h.1, trivial⟩
  have hb := (hc.inv_b_cont.comp continuousOn_fst
      (show MapsTo Prod.fst (I ×ˢ f.dom) I from fun _ h => h.1)) _ hp
  let q := fun p : ℝ × R3 => (p.1, f.F p.1 p.2)
  change ContinuousWithinAt _ _ (q (t, x)) at hv hd
  exact hb.smul ((hv.comp hq hmap).prodMk
    ((hd.comp hq hmap).clm_comp (hc.col_cx.continuousOn _ hp)))

private lemma right {E : Type*} [TopologicalSpace E] {g : ℝ → R3 → E}
    {I : Set ℝ} {t : ℝ} {x : R3} (ht : t ∈ I)
    (hg : ContinuousOn (fun w => g (TimeR.time w.1) w.2) ((TimeR.time ⁻¹' I) ×ˢ univ)) :
    ContinuousWithinAt (fun w => g w.1 w.2) ((I ∩ Ici t) ×ˢ univ) (t, x) := by
  have ht' : ContinuousWithinAt TimeR.mk (I ∩ Ici t) (t, x).1 :=
    (TimeR.continuousWithinAt_iff id (TimeR.mk t)).mp continuousWithinAt_id
  have hp : ContinuousWithinAt (fun w => (TimeR.mk w.1, w.2)) ((I ∩ Ici t) ×ˢ univ) (t, x) :=
    (ht'.comp continuousWithinAt_fst (fun _ h => h.1)).prodMk continuousWithinAt_snd
  refine (hg (TimeR.mk t, x) ⟨ht, trivial⟩).comp (f := fun w => (TimeR.mk w.1, w.2)) (x := (t, x))
    hp ?_
  exact fun _ h => ⟨h.1.1, trivial⟩

lemma beta_cont_right (f : Frame) {I : Set ℝ} (hc : IsChart f.toChart I)
    {v : ℝ → R3 → R3}
    (h : SpatialContDiffOn 1 (fun u => v u.time) ((TimeR.time ⁻¹' I) ×ˢ univ))
    {t x} (ht : t ∈ I) (hx : x ∈ f.dom) :
    ContinuousWithinAt (fun p => f.beta p.1 p.2 (v p.1)) ((I ∩ Ici t) ×ˢ f.dom) (t, x) :=
  f.beta_cont (hc.of_subset inter_subset_left) ⟨ht, self_mem_Ici⟩ hx
    (right (g := v) ht h.continuousOn)
    (right (g := fun u => fderiv ℝ (v u)) ht
      (h.fderiv (l := 0) (by simp)).continuousOn)

end Frame

/-!
## Sampling geometric and far fields on graph proxies

We need inputs at the flat label as a function of the graph state
value. On arbitrary fields we must keep measurements within the
patch, preserving horizontal periodicity. We do this explicitly
(`arg`) and also use the segment (`path`) to a vertically clamped
pole, the evaluation point of the leading diffusion. Horizontal
differences are smoothly clipped.

Here we give geometry and joint jets; gauge applications are elsewhere.
-/

open Filter
open scoped Topology

/-! ### Soft clamp -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : ℝ} {w x : E}

/-- Soft displacement clamp for reading the geometry on an enlarged
window: width `B`, should not change the core through radius 3. -/
def excursion (w : E) (B : ℝ) (x : E) :=
  cutBall w (B * 3) (B * 3.5) x • (x - w)

lemma contDiff_excursion : ContDiff ℝ ∞ (excursion w B) :=
  contDiff_cutBall.smul (contDiff_id.sub contDiff_const)

variable (hB : 0 < B)
include hB

private lemma gap : B * 3 < B * 3.5 := by gcongr; norm_num

lemma excursion_eq (h : ‖x - w‖ ≤ B * 3) : excursion w B x = x - w := by
  rw [excursion, cutBall_one (gap hB) ((dist_eq_norm x w).trans_le h), one_smul]

lemma excursion_zero (h : B * 3.5 ≤ ‖x - w‖) : excursion w B x = 0 := by
  rw [excursion, cutBall_zero (by positivity) (gap hB) (h.trans_eq (dist_eq_norm x w).symm),
    zero_smul]

lemma excursion_le : ‖excursion w B x‖ ≤ B * 3.5 := by
  rcases le_total ‖x - w‖ (B * 3.5) with h | h
  · rw [excursion, norm_smul, Real.norm_of_nonneg cutBall_nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) cutBall_le_one).trans h
  rw [excursion_zero hB h, norm_zero]
  positivity

lemma jet_excursion (k : ℕ) :
    JetBoundAt k 2 (B / 16384) (excursion w B) x (256 * B) := by
  have hj : JetBoundAt k 2 (B / 16384) (fun y => y - w) x (dist x w + B / 16384) := by
    simpa only [max_eq_right (by positivity : 0 ≤ B / 16384), dist_eq_norm,
      neg_add_eq_sub] using JetBoundAt.id.shift (k := k) (σ := 2) (r := B / 16384)
        (x := x) (a := -w)
  rcases le_or_gt (dist x w) (B * 3.5) with hx | hx
  · exact (((jetAt_cutBall (by positivity) (gap hB)).shrink
        (by linarith only)).smul hj).weaken (by linarith only [hx, hB])
  exact ((JetBoundAt.zero_of_notMem (fun h =>
    hx.not_ge (tsupport_cutBall (by positivity) (gap hB) h))).smul hj).weaken
      (by rw [zero_mul]; positivity)

end

namespace Window
variable (p : Window)

/-- Vertical displacement of the clamped pole. -/
def offset := excursion (p.w 2) p.B

/-- Evaluation point on the vertical line through the center, softly
clamped to stay within the chart at all longitudes. -/
def pole (z : ℝ) := p.w + p.offset z • ez

theorem pole_contDiff : ContDiff ℝ ∞ p.pole :=
  have h : ContDiff ℝ ∞ p.offset := contDiff_excursion
  contDiff_const.add (h.smul contDiff_const)

theorem pole_mem (hB : 0 < p.B) (z : ℝ) : p.pole z ∈ box p.w p.B 3.5 := by
  rw [mem_box, pole, add_sub_cancel_left, map_smul, vertScale_ez, norm_smul,
    norm_smul, norm_ez, mul_one, norm_inv, Real.norm_eq_abs p.B, abs_of_pos hB,
    mul_comm, inv_mul_le_iff₀ hB]
  exact excursion_le hB

theorem pole_eq (hB : 0 < p.B) {z : ℝ} (hz : |z - p.w 2| ≤ p.B * 3) :
    p.pole z = put (hor p.w) z := by
  rw [pole, offset, excursion_eq hB hz]
  apply coord_ext <;> simp

theorem offset_jet_center {d : ℝ} (hd : 0 < d) (hle : d ≤ p.B) (z : ℝ) (k : ℕ) :
    JetBoundAt k 2 (d / 16384) (fun y => p.offset y - p.offset z) z (256 * d) := by
  have hB := hd.trans_le hle
  have hj : JetBoundAt k 2 _ p.offset z _ := jet_excursion hB k
  refine ⟨hj.smooth.sub contDiffAt_const, ?_⟩
  rw [jetNorm_center hj.smooth]
  exact (hj.taper (by positivity) (by gcongr)).trans_eq (by field_simp)

end Window

/-! ### Geometry paths

Sample flat geometry (and far field) using points with suitably controlled dependence
on graph position and height. We want horizontal periodicity, and that we can estimate
the gain from comparison to a pole which depends only on longitude.
-/

namespace Window

variable (p : Window)

/-- Patch scale for vertical offsets. -/
def span (t : ℝ) := (p.R t ^ 3)⁻¹

/-- Clipped horizontal difference, before making periodic. -/
def horizRaw (y : R3) : R3 :=
  excursion (vertScale 0 p.w) 1 (vertScale 0 y)

/-- Clipped, horizontally periodic horizontal difference. -/
def horiz (x : R3) := p.horizRaw (represent p.w x)

/-- Longitude factor c⁻¹ (zero if fast). -/
def factor (t : ℝ) : ℝ := if p.fast then 0 else (p.c t)⁻¹

/-- Height correction towards flat labels, in span units. -/
def shift (t : ℝ) (u : GS) := -p.factor t * GS.s u

/-- Displacement from pole. -/
def delta (x : R3) (z : ℝ) := p.horiz x + z • ez

/-- Move fraction θ of the way from pole to sample. Use with z = shift. -/
def path (t θ : ℝ) (x : R3) (z : ℝ) :=
  p.pole (x 2) + θ • vertScale (p.span t) (p.delta x z)

/-- Flat label argument for observation. -/
def arg (t : ℝ) (x : R3) (u : GS) := p.path t 1 x (p.shift t u)

lemma path_zero (t : ℝ) (x : R3) (z : ℝ) :
    p.path t 0 x z = p.pole (x 2) := by
  rw [path, zero_smul, add_zero]

lemma horiz_per : HPer 16 p.horiz :=
  (hPer_represent p.w).post p.horizRaw

lemma path_per (t θ z : ℝ) : HPer 16 (fun x => p.path t θ x z) := by
  intro a i X
  simp only [path, put_2, delta]
  have h := p.horiz_per a i X
  dsimp only at h
  rw [h]

variable {p}

-- Radius independent of longitude (B = 0 gives infinite cylinder).
lemma horizRaw_zero {y : R3} (hy : y ∉ box p.w 0 3.5) : p.horizRaw y = 0 := by
  apply excursion_zero zero_lt_one
  rw [mem_box, inv_zero] at hy
  rw [one_mul, ← map_sub]
  exact le_of_not_ge hy

lemma horiz_eq {x : R3} (hx : x ∈ box p.w p.B 3) :
    p.horiz x = vertScale 0 (x - p.w) := by
  rw [horiz, represent_eq hx (by norm_num), horizRaw, excursion_eq zero_lt_one, map_sub]
  rw [← map_sub, one_mul]
  exact (norm_vertScale_mono (by simp) _).trans (mem_box.mp hx)

lemma horiz_le (p : Window) (x : R3) : ‖p.horiz x‖ ≤ 3.5 := by
  exact (excursion_le zero_lt_one).trans_eq (one_mul _)

lemma arg_eq (hB : 0 < p.B) (t : ℝ) {x : R3} (hx : x ∈ box p.w p.B 3) (u : GS) :
    p.arg t x u = p.flat t x u := by
  rw [arg, path, delta, horiz_eq hx, one_smul, map_add, vertScale_comp_apply, mul_zero]
  have he : p.pole (x 2) + vertScale 0 (x - p.w) = x := by
    rw [p.pole_eq hB (vert_le_of_mem_box hB hx)]
    apply coord_ext <;> simp
  rw [← add_assoc, he, map_smul, vertScale_ez, smul_comm, smul_smul]
  cases hf : p.fast <;> simp [Frame.flat, hf, factor, shift, Frame.k, span, div_eq_mul_inv,
    sub_eq_add_neg, mul_assoc]

end Window

namespace WinBounds
open Window

variable {p : Window} {I} {G M} (hp : WinBounds p I G M) {t} (ht : t ∈ I)
include hp ht

lemma span_pos : 0 < p.span t := inv_pos.mpr (pow_pos (hp.R_pos ht) _)

lemma B_pos_of_mem : 0 < p.B := (hp.span_pos ht).trans_le (hp.B_large _ ht)

lemma path_bound {θ : ℝ} (hθ : θ ∈ Icc 0 1) (x : R3) (z : ℝ) :
    p.path t θ x z ∈ box p.w p.B (7 + |z|) := by
  rw [path, ← map_smul]
  have hz' : ‖z • ez‖ ≤ |z| := by simp [norm_smul]
  have hθ' : ‖θ • p.delta x z‖ ≤ ‖p.delta x z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
  have hd : ‖θ • p.delta x z‖ ≤ 3.5 + |z| :=
    hθ'.trans ((norm_add_le ..).trans (add_le_add (p.horiz_le x) hz'))
  exact box_mono (by linarith) (box_add (hp.span_pos ht) (hp.B_large _ ht)
    (p.pole_mem (hp.B_pos_of_mem ht) _) hd)

lemma path_mem {θ : ℝ} (hθ : θ ∈ Icc 0 1) (x : R3) {z : ℝ} (hz : |z| ≤ 1) :
    p.path t θ x z ∈ box p.w p.B 8 :=
  box_mono (by linarith) (hp.path_bound ht hθ x z)

end WinBounds

namespace Window

variable {p : Window}

/-! ### Joint jets of position and shift -/

lemma horiz_jet (p : Window) (d : ℝ) (k : ℕ) (x : R3) :
    JetBoundAt k 2 16384⁻¹ (fun h => p.horiz (x + vertScale d h)) 0 256 := by
  apply jet_represent (by norm_num : (3.5 : ℝ) < 8)
    (fun _ => horizRaw_zero) (by norm_num)
  intro y _
  simp only [horizRaw, map_add, vertScale_comp_apply, zero_mul]
  refine (((jet_excursion zero_lt_one k).pull (vertScale 0) ?_).weaken (by norm_num))
  have h : ‖vertScale 0‖ ≤ 1 := by simpa using norm_vertScale_le 0
  rwa [one_div, mul_le_iff_le_one_left (by norm_num)]

/-- Displacement of the path in local units under a joint increment `h`. -/
def motion (p : Window) (t d θ : ℝ) (x : R3) (h : R3 × ℝ) :=
  let z := x 2
  (p.span t)⁻¹ •
    ((p.offset (z + d * h.1 2) - p.offset z) • ez) +
  θ • (p.horiz (x + vertScale d h.1) - p.horiz x + h.2 • ez)

lemma motion_zero (p : Window) (t d θ : ℝ) (x : R3) : p.motion t d θ x 0 = 0 := by
  simp [motion]

lemma path_add {t : ℝ} (hs : 0 < p.span t)
    (d θ : ℝ) (x : R3) (z : ℝ) (h : R3 × ℝ) :
    p.path t θ (x + vertScale d h.1) (z + h.2) =
      p.path t θ x z + vertScale (p.span t) (p.motion t d θ x h) := by
  simp only [path, delta, motion, Window.pole, PiLp.add_apply, vertScale_2]
  have he (w : ℝ) :
      vertScale (p.span t) ((p.span t)⁻¹ • (w • ez)) = w • ez := by
    rw [map_smul, map_smul, vertScale_ez, smul_comm w, inv_smul_smul₀ hs.ne']
  rw [map_add _ ((p.span t)⁻¹ • _), he]
  simp only [add_smul, map_smul, map_sub, map_add, smul_add, smul_sub, sub_smul]
  abel

private lemma motion_input (k : ℕ) :
    JetBoundAt k 2 16384⁻¹ (fun x : R3 × ℝ => x) 0 16384⁻¹ := by
  exact JetBoundAt.id.weaken (by rw [norm_zero, zero_add]; exact max_le (by norm_num) le_rfl)

lemma motion_jet {t d θ : ℝ} (hd : 0 < d) (hb : d ≤ p.B)
    (hs : d ≤ p.span t) (hθ : θ ∈ Icc 0 1) (k : ℕ) (x : R3) :
    JetBoundAt k 2 16384⁻¹ (p.motion t d θ x) 0 10000 := by
  have hz : JetBoundAt k 2 16384⁻¹ (fun h : R3 × ℝ => d * h.1 2) 0 (d / 16384) := by
    have he : ‖(EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
        rw [one_mul]; exact PiLp.norm_apply_le _ _
    refine (((motion_input k).fst.map (EuclideanSpace.proj 2)).const_smul d).weaken ?_
    pay [he, hd]
  have ho : JetBoundAt k 2 (d / 16384) (fun y => p.offset y - p.offset (x 2))
      (x 2 + d * (0 : R3 × ℝ).1 2) (256 * d) := by
    simpa using p.offset_jet_center hd hb (x 2) k
  have hv := (ho.shift.comp
    (f := fun h : R3 × ℝ => d * h.1 2) (x := 0) hz).smul (JetBoundAt.const ez)
  have hh := (p.horiz_jet d k x).comp
    (f := fun h : R3 × ℝ => h.1) (x := 0) (motion_input k).fst
  have hj := (hv.const_smul (p.span t)⁻¹).add
    (((hh.sub (JetBoundAt.const (p.horiz x))).add
      ((motion_input k).snd.smul (JetBoundAt.const ez))).const_smul θ)
  exact hj.weaken (by pay [norm_ez, hd, hs, hθ.1, hθ.2, p.horiz_le x])

/-! ### Continuity -/

lemma horiz_continuous : Continuous p.horiz := by
  have h : ContDiff ℝ ∞ p.horizRaw :=
    contDiff_excursion.comp (vertScale 0).contDiff
  exact (contDiff_represent (by norm_num) (fun _ => horizRaw_zero) h).continuous

end Window

namespace WinBounds
open Window

variable {p : Window} {I} {G M} (hp : WinBounds p I G M)
include hp

lemma span_cont : ContinuousOn p.span I := hp.toIsChart.span_cont

lemma factor_cont : ContinuousOn p.factor I := by
  unfold factor
  split
  · exact continuousOn_const
  · exact hp.c_cont.inv₀ (fun _ ht => (hp.scales _ ht).c_pos.ne')

variable {Y : Type*} [TopologicalSpace Y] {S : Set Y} {t : Y → ℝ} {x : Y → R3}

lemma path_cont (θ : ℝ) (ht : ContinuousOn t S) (hm : MapsTo t S I)
    (hx : ContinuousOn x S) {z : Y → ℝ} (hz : ContinuousOn z S) :
    ContinuousOn (fun a => p.path (t a) θ (x a) (z a)) S := by
  unfold path delta
  apply ContinuousOn.add (p.pole_contDiff.continuous.comp_continuousOn
    ((EuclideanSpace.proj 2).continuous.comp_continuousOn hx))
  exact (continuousOn_const (c := θ)).smul ((continuous_vertScale.comp_continuousOn
    (hp.span_cont.comp ht hm)).clm_apply
      (((horiz_continuous (p := p)).comp_continuousOn hx).add
        (hz.smul (continuousOn_const (c := ez)))))

lemma arg_cont (x : R3) :
    ContinuousOn (fun a : ℝ × GS => p.arg a.1 x a.2) (I ×ˢ univ) :=
  hp.path_cont 1 continuousOn_fst (fun _ h => h.1) (continuousOn_const (c := x))
    ((hp.factor_cont.comp continuousOn_fst (fun _ h => h.1)).neg.mul
      (GS.s.continuous.comp_continuousOn continuousOn_snd))

end WinBounds

end


open _root_.MeasureTheory Metric

/-! ### Near velocity -/
namespace Near

abbrev Output := R3 × Mat 3 3

/-- Inner regularization radius, if `r = ρ/R`. -/
def delta (E r : ℝ) : ℝ := r * Real.exp (-(10 * E ^ 2))

/-- Impulse kernel, regularized. -/
def kernel (E r : ℝ) (y : R3) : Mat 3 3 :=
  lerayKernel r y - lerayKernel (delta E r) y

variable (p : Window)

/-- Graph location at offset. -/
def point (t : ℝ) (x h : R3) : R3 :=
  x + vertScale (p.span t) h

/-- Clipped shift for global continuity. -/
def height (t : ℝ) (u : GS) : ℝ :=
  max (-1 / 4) (min (1 / 4) (p.shift t u))

/-- Bounded continuous truncation of the last row of J⁻¹ - 1
for use on arbitrary inputs. Agrees on small inputs. -/
def rowMap (v : R3) : R3 := (-(max 1 (4 * ‖v‖) + v 2)⁻¹) • v

def row (t : ℝ) (u : GS) : R3 :=
  rowMap (p.factor t • GS.j u)

/-- Average row correction along the graph segment. -/
def avg (t : ℝ) (g : R3 → GS) (x h : R3) : R3 :=
  ∫ θ : ℝ in Icc (0 : ℝ) 1, row p t (g (point p t x (θ • h)))

/-- From flat observer at x₀, use row average v to move to flat source. -/
def finish (t : ℝ) (x₀ h : R3) (v : R3) : R3 :=
  point p t x₀ (h + dot v h • ez)

/-- Physical impulse reconstructed from state. -/
def impulse (t : ℝ) (x₁ : R3) (u : GS) : R3 :=
  p.m t • transp (p.col t x₁).inverse (GS.m u)

/-- Likewise vorticity. -/
def vort (t : ℝ) (x₁ : R3) (u : GS) : R3 :=
  (p.m t / p.k t) • p.col t x₁ (GS.w u)

/-- Kernel action in impulse and Cartan formulas, yielding contributions
to physical velocity and to its derivative along the observer frame A. -/
def action (K A : Mat 3 3) (m ω : R3) : Output :=
  (K m, K.comp ((crossCLM ℝ ω).comp A))

/-- Integrand at offset. Includes graph Jacobian. -/
def integrand (ρ E t : ℝ) (g : R3 → GS) (x h : R3) : Output :=
  let u := g (point p t x h)
  let x₀ := p.path t 1 x (height p t (g x))
  let x₁ := finish p t x₀ h (avg p t g x h)
  let K := kernel E (ρ / p.R t) (p.F t x₀ - p.F t x₁)
  (p.b t)⁻¹ • (p.span t * (1 + row p t u 2)) •
    action K (p.col t x₀) (impulse p t x₁ u) (vort p t x₁ u)

end Near

def Window.near (p : Window) (ρ E t : ℝ) (g : R3 → GS) (x : R3) : R3 × Mat 3 3 :=
  ∫ h in closedBall (0 : R3) (Real.sqrt ρ), Near.integrand p ρ E t g x h

/-! ### Estimates -/

namespace Near

/-- Outer radius parameter `ρ` is small compared with geometry and offset budget.
The physical kernel radius is `ρ/R`. -/
structure Small (G E ρ : ℝ) : Prop where
  two : 2 ≤ E
  pos : 0 < ρ
  le : ρ ≤ ((100 * G * E) ^ 100)⁻¹

/-- The graph relations needed to transfer to the Eulerian velocity by change of variables. -/
structure TrueOn (p : Frame) (t : ℝ) (m ω : R3 → R3) (g : R3 → GS) (S : Set R3) : Prop where
  cont : ContinuousOn g S
  s_le : p.fast = false → ∀ x ∈ S, |GS.s (g x)| ≤ p.c t / 4
  j_le : p.fast = false → ∀ x ∈ S, ‖GS.j (g x)‖ ≤ p.c t / 4
  deriv : ∀ x ∈ S, ∃ A : Mat 3 3, HasFDerivAt (fun y => p.flat t y (g y)) A x ∧
    ∀ h, A (vertScale (p.k t) h) = vertScale (p.k t) ((p.J t (g x)).inverse h)
  m_eq : ∀ x ∈ S, let y := p.flat t x (g x); GS.m (g x) = p.pullM t y (m (p.F t y))
  w_eq : ∀ x ∈ S, let y := p.flat t x (g x); GS.w (g x) = p.pullW t y (ω (p.F t y))

end Near

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
