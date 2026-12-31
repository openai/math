module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismGaugeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PufferOK
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# A global pump metric for optics

`preface` clips to the empty metric outside the active time range,
also clipping a little beyond the wall (in preparation for gauge
adjustment). We get a global smooth disk tensor and a C² metric on
the double. Thus we may use the ray and cut constructions. We keep
the unit-normal condition at the wall. And we keep the near-period
estimate through the time cutoff, for convenience in also running
parts of the alignment construction globally.

Compare ADS Y setup (ray estimates) and cut alignment. The orientation here is lab time, as in the pump itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter Matrix Ultra Wave
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace Preface

private def bump : ContDiffBump (0:ℝ) :=
  ⟨14.5, 15, by norm_num, by norm_num⟩

variable [Request] [Design] [Moment]

private def time (x : V 4) : ℝ := bump (m * x 0)

private def depth (x : V 4) : ℝ :=
  Real.smoothTransition (2 + (3 * (d ^ c 158)⁻¹) * defZ x)

private def cut (x : V 4) : ℝ := time x * depth x

def clip (g : Rep) : Rep :=
  fun x => bg x + cut x • (g x - bg x)

end Preface

/-- The laboratory metric clipped for optical use. -/
@[expose] def preface [Request] [Design] [Scene] [Puffer] [UIdx] : Rep :=
  Preface.clip Puffer.g

namespace DiskChart
open scoped RealArith

variable {k : ℕ∞ω} {x : V 4}

lemma cd_z : ContDiff ℝ k defZ :=
  ((sph.contDiff_factor _).comp contDiff_sp).sub contDiff_const

lemma cd_bg : ContDiff ℝ k bg := by
  refine contDiff_matrix.mpr fun i j => ?_
  simp only [bg, diagonal_apply]
  split_ifs
  · exact contDiff_const
  · exact ((sph.contDiff_factor _).comp contDiff_sp).pow 2
  · exact contDiff_const

lemma bg_symm (x : V 4) : (bg x).IsSymm := isSymm_diagonal _

lemma flip_factor (x : V 4) : sph.factor (sp (Yard.flip x)) = sph.factor (sp x) := by
  rw [Yard.flip, sp_tx, sph.factor, neg_dotProduct, dotProduct_neg, neg_neg]
  rfl

lemma flip_z (x : V 4) : defZ (Yard.flip x) = defZ x := by rw [defZ, flip_factor]; rfl

lemma flip_bg (x : V 4) : pull (bg (Yard.flip x)) (-eta 4) = bg x := by
  simp only [bg, pull, eta, flip_factor, transpose_neg, diagonal_transpose, neg_mul,
    mul_neg, neg_neg, diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> ring

lemma factor_wall (hz : defZ x = 0) : sph.factor (sp x) = 1 :=
  sub_eq_zero.mp hz

lemma grad_z (x : V 4) (v : V 4) :
    fderiv ℝ defZ x v = -(sph.factor (sp x) ^ 2 * (sp x ⬝ᵥ sp v)) := by
  have h := ((sph.differentiableAt_factor (sp x)).hasFDerivAt.comp x
    (spCLM 3).hasFDerivAt).sub_const 1
  rw [show fderiv ℝ defZ x = _ from h.fderiv]
  exact sph.fderiv_factor _ _

lemma wall_dz (hz : defZ x = 0) : Yard.dz x = -(tx 0 (sp x)) := by
  funext i
  rw [Yard.dz, pd, grad_z, factor_wall hz, one_pow, one_mul, Pi.neg_apply]
  cases i using Fin.cases
  · rw [sp_single_zero, dotProduct_zero, tx_zero]
  · rw [sp_single_succ, dotProduct_single, mul_one, tx_succ]

lemma wall_radial (hz : defZ x = 0) : (bg x) *ᵥ Yard.dz x = Yard.dz x := by
  funext i
  rw [bg, mulVec_diagonal, factor_wall hz, one_pow]
  split_ifs with h
  · rw [wall_dz hz, h, Pi.neg_apply, tx_zero, neg_zero, mul_zero]
  · exact one_mul _

lemma wall_length (hz : defZ x = 0) : Yard.dz x ⬝ᵥ Yard.dz x = 1 := by
  rw [wall_dz hz, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct, Fin.sum_univ_succ]
  simp only [tx_zero, tx_succ, mul_zero, zero_add]
  change sp x ⬝ᵥ sp x = 1
  have h := sph.factor_mul (sp x)
  rw [factor_wall hz] at h
  rarith [h]

lemma det_sliced {A : Mat 4 4} (h : Sliced A) : A.det ≠ 0 := by
  intro hz
  have hn := h.inv_neg
  rw [Matrix.inv_def, hz, Ring.inverse_zero, zero_smul, Matrix.zero_apply] at hn
  exact lt_irrefl _ hn

lemma unit_normal (hz : defZ x = 0) {A : Mat 4 4}
    (hd : A.det ≠ 0) (he : A *ᵥ Yard.dz x = Yard.dz x) :
    bil A⁻¹ (Yard.dz x) (Yard.dz x) = 1 := by
  have hi : A⁻¹ *ᵥ Yard.dz x = Yard.dz x := by
    conv_lhs => rw [← he]
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]
  rw [bil, hi, wall_length hz]

end DiskChart

/-! ## Cutoff identity and mirror -/

namespace Preface

open DiskChart

variable [Request] [Design] [Moment] {x : V 4}

private lemma cd_time : ContDiff ℝ ∞ time :=
  bump.contDiff.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 0))

private lemma cd_depth : ContDiff ℝ ∞ depth :=
  Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul cd_z))

private lemma cd_cut : ContDiff ℝ ∞ cut := cd_time.mul cd_depth

private lemma flip_cut (x : V 4) : cut (Yard.flip x) = cut x := by
  rw [cut, depth, flip_z]
  rfl

private lemma time_eq (h : m * |x 0| ≤ 14.5) : time x = 1 :=
  bump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
      abs_of_pos m_pos]; exact h)

private lemma time_zero (h : 15 ≤ m * |x 0|) : time x = 0 :=
  bump.zero_of_le_dist (by rw [Real.dist_0_eq_abs, abs_mul, abs_of_pos m_pos]; exact h)

private lemma width_pos : 0 < d ^ c 158 := pow_pos d_pos _

private lemma depth_eq (h : -(d ^ c 158) / 3 ≤ defZ x) : depth x = 1 := by
  have hp := width_pos
  apply Real.smoothTransition.one_of_one_le
  rw [← sub_le_iff_le_add', mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc, le_div_iff₀ hp]
  linarith only [h]

private lemma depth_zero (h : defZ x ≤ -(d ^ c 158)) : depth x = 0 := by
  have hp := width_pos
  apply Real.smoothTransition.zero_of_nonpos
  rw [← le_sub_iff_add_le', mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc, div_le_iff₀ hp]
  linarith only [h,hp]

private lemma tube_depth (hx : x ∈ tube) : depth x = 1 :=
  depth_eq (le_trans (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr width_pos.le) (by norm_num)) (tube_iff.mp hx))

private lemma cut_zero (h : ¬ Puffer.active x) : cut x = 0 := by
  rw [Puffer.active, le_div_iff₀ m_pos, mul_comm] at h
  rcases not_and_or.mp h with h|h
  · rw [cut, time_zero ((show (15:ℝ) ≤ 20 by norm_num).trans (not_le.mp h).le),
      zero_mul]
  · rw [cut, depth_zero (not_le.mp h).le, mul_zero]

lemma clip_south (g : Rep) (hx : defZ x ≤ -(d ^ c 158)) : clip g x = bg x := by
  rw [clip, cut, depth_zero hx, mul_zero, zero_smul, add_zero]

lemma clip_eq (g : Rep) (ht : |x 0| ≤ 14 / m) (hz : -(d ^ c 158) / 4 ≤ defZ x) :
    clip g =ᶠ[𝓝 x] g := by
  have ht' : m * |x 0| < 14.5 := by
    rw [le_div_iff₀ m_pos, mul_comm] at ht
    exact ht.trans_lt (by norm_num)
  have hz' : -(d ^ c 158) / 3 < defZ x := by linarith only [hz,width_pos]
  have hc : Continuous (fun y : V 4 => m * |y 0|) :=
    continuous_const.mul (continuous_apply _).abs
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ht'),
    (cd_z (k := ∞)).continuous.continuousAt.eventually (lt_mem_nhds hz')] with
    y (ht : _ < _) (hz : _ < _)
  rw [clip, cut, time_eq ht.le, depth_eq hz.le, one_mul, one_smul, add_sub_cancel]

variable {D : ℝ} {v : V 3} {g : Rep} (hg : Puffer.Gloss D v g)
include hg

lemma smooth : ContDiff ℝ ∞ (clip g) := cd_bg.add (cd_cut.smul (hg.smooth.sub cd_bg))

lemma symm (x : V 4) : (clip g x).IsSymm :=
  (bg_symm x).add (((hg.symm x).sub (bg_symm x)).smul _)

lemma flip (x : V 4) : pull (clip g (Yard.flip x)) (-eta 4) = clip g x := by
  rw [clip, pull, flip_cut, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.sub_mul, ← pull, ← pull, flip_bg]
  rw [Yard.flip, hg.flip]
  rfl

lemma normal (hz : defZ x = 0) : clip g x *ᵥ Yard.dz x = Yard.dz x := by
  rw [clip, add_mulVec, wall_radial hz]
  by_cases h : Puffer.active x
  · rw [smul_mulVec, wall_dz hz, mulVec_neg, hg.radial x h (hz.trans_le width_pos.le),
      neg_zero, smul_zero, add_zero]
  · rw [cut_zero h, zero_smul, zero_mulVec, add_zero]

omit hg

private lemma cm_cut : Cm ESU 2 (castFactor cut) := by
  -- On the tube this is only a time cutoff.
  have he : castFactor cut = fun p => bump (m * p.1) := by
    funext p
    rw [castFactor, Function.comp_apply, cut, tube_depth (foldDisk_mem p), mul_one,
      time, foldDisk_time]
  rw [he]
  exact fun p => (ESU.cm_fst p).postcomp
    (bump.contDiff.comp (contDiff_const.mul contDiff_id)).contDiffAt

end Preface

lemma DiskChart.cube_flat {f : Rep} {x : V 4} (hz : defZ x = 0)
    (hf : ContDiffAt ℝ 2 f x) :
    jnorm 2 (fun y => defZ y ^ 3 • f y) x = 0 := by
  have h : jnorm 2 (fun y : ℝ => y^3) (defZ x) = 0 := by
    refine le_antisymm (jnorm_le_iff.mpr fun i hi => ?_) (jnorm_nonneg ..)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_pow, hz,
      zero_pow (show 3 - i ≠ 0 by omega), mul_zero, norm_zero]
  have h' : jnorm 2 (fun y => defZ y ^ 3) x = 0 := by
    refine le_antisymm ((jnorm_comp (contDiff_id.pow 3).contDiffAt cd_z.contDiffAt).trans ?_)
      (jnorm_nonneg ..)
    dsimp only [id]
    rw [h, mul_zero, zero_mul]
  refine le_antisymm ((jnorm_smul (cd_z.pow 3).contDiffAt hf).trans ?_)
    (jnorm_nonneg ..)
  rw [h', mul_zero, zero_mul]

namespace Preface

open DiskChart

variable [Request] [Design] [Moment] {D : ℝ} {v : V 3} {g : Rep}

lemma even [DoubleTheory] (hg : Puffer.Gloss D v g) : EvenDisk (clip g) := by
  -- First subtract the clipped tilted-background part.
  let tilt := Collar.shift D v
  let lead : Rep := bg + (fun x => cut x • (tilt - bg) x)
  have hl : EvenDisk lead := even_bg.add (((even_tilt D v).sub even_bg).scale
    (fun _ _ => Cal.nice_real.mpr (Eventually.of_forall fun _ => cd_cut.contDiffAt)) cm_cut)
  rw [← sub_add_cancel (clip g) lead]
  refine EvenDisk.add ?_ hl
  have hs : HalfDisk (clip g) := .of_contDiff (smooth hg) (fun _ _ => symm hg _)
  apply (hs.sub hl.toHalfDisk).of_flat
  obtain ⟨f,hf,he⟩ := hg.factor
  have heq : clip g - lead = fun y => defZ y ^ 3 • (cut y • f y) := by
    funext y
    dsimp only [lead, tilt, clip, Pi.sub_apply, Pi.add_apply]
    rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
    by_cases hy : Puffer.active y
    · rw [he y hy, add_sub_cancel_left, smul_comm]
    · rw [cut_zero hy, zero_smul, zero_smul, smul_zero]
  intro x hx
  rw [heq]
  exact cube_flat hx (cd_cut.smul hf |>.of_le (by decide) |>.contDiffAt)

end Preface

/-! ## Cutoff estimates -/

section
open SmoothBranching.Extensions

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma lt_inf (j : ℕ) : (j : ℕ∞ω) < ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)

lemma DiskChart.jnorm_difference {f : E → F} (hf : ContDiff ℝ ∞ f)
    {k : ℕ} {C : ℝ} (h : ∀ x, jnorm (k+1) f x ≤ C) (a x : E) :
    jnorm k (fun y => f (y+a) - f y) x ≤ C * ‖a‖ := by
  refine jnorm_le_iff.mpr fun i hi => ?_
  have hd := hf.of_le (lt_inf i).le
  erw [iteratedFDeriv_sub_apply
    (hd.comp (contDiff_id.add contDiff_const) |>.contDiffAt) hd.contDiffAt]
  erw [iteratedFDeriv_comp_add_right]
  rw [show ‖a‖ = ‖x+a - x‖ from by rw [add_sub_cancel_left]]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hf.differentiable_iteratedFDeriv (lt_inf i) y)
    (fun y _ => by rw [norm_fderiv_iteratedFDeriv]
                   exact (iteratedFDeriv_le_jnorm (Nat.succ_le_succ hi)).trans (h y))
    trivial trivial

private lemma jnorm_compact {f : E → F} (hf : ContDiff ℝ ∞ f) (k : ℕ)
    {s : Set E} (hs : IsCompact s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, jnorm k f x ≤ C := by
  obtain ⟨C,hC⟩ := hs.bddAbove_image
    ((hf.of_le (lt_inf k).le).continuous_jnorm.continuousOn)
  exact ⟨max 0 C, le_max_left .., fun x hx => le_max_of_le_right (hC ⟨x,hx,rfl⟩)⟩

private lemma jnorm_proj {L : E →L[ℝ] F} (hL : ∀ x, ‖L x‖ ≤ ‖x‖)
    {k : ℕ} {f : F → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) :
    jnorm k (f ∘ L) x ≤ jnorm k f (L x) := by
  refine (jnorm_comp_clm L ((hf.of_le (lt_inf k).le).contDiffAt)).trans ?_
  have h : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one fun y => by rw [one_mul]; exact hL y
  rw [max_eq_left h, one_pow, one_mul]

end

lemma DiskChart.z_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, -0.4 ≤ defZ x → jnorm k defZ x ≤ C := by
  have hf : ContDiff ℝ ∞ (fun y : V 3 => sph.factor y - 1) :=
    (sph.contDiff_factor _).sub contDiff_const
  obtain ⟨C,hC,hl⟩ := jnorm_compact hf k (isCompact_closedBall 0 2)
  refine ⟨C,hC, fun x hx => (jnorm_proj (L := spCLM 3) norm_sp_le hf x).trans (hl _ ?_)⟩
  rw [Metric.mem_closedBall, dist_zero_right, spCLM_apply]
  apply (norm_le_rad _).trans
  rw [rad, Real.sqrt_le_iff]
  unfold defZ sph.factor at hx
  rw [le_sub_iff_add_le, le_div_iff₀ (by rw [← rad_sq]; positivity)] at hx
  exact ⟨by norm_num, by linarith only [hx]⟩

namespace Preface

open DiskChart

private lemma step_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, jnorm k Real.smoothTransition x ≤ C := by
  obtain ⟨C,hC,h⟩ := jnorm_compact Real.smoothTransition.contDiff k
    (isCompact_Icc (a := 0) (b := 1))
  refine ⟨max C 1, le_max_of_le_left hC, fun x => ?_⟩
  rcases lt_or_ge x 0 with hx|hx
  · have he : Real.smoothTransition =ᶠ[𝓝 x] 0 :=
      (gt_mem_nhds hx).mono fun _ (hy : _ < _) => Real.smoothTransition.zero_of_nonpos hy.le
    rw [jnorm_congr he, jnorm_zero_fun]
    exact le_max_of_le_left hC
  rcases le_or_gt x 1 with hx'|hx'
  · exact le_max_of_le_left (h x ⟨hx,hx'⟩)
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (lt_mem_nhds hx').mono fun _ (hy : _ < _) => Real.smoothTransition.one_of_one_le hy.le
    rw [jnorm_congr he, jnorm_const, norm_one]
    exact le_max_right ..

private lemma bump_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, jnorm k bump x ≤ C := by
  obtain ⟨C,hC,h⟩ := jnorm_compact bump.contDiff k (isCompact_closedBall 0 15)
  refine ⟨C,hC, fun x => ?_⟩
  rcases le_or_gt (dist x 0) 15 with hx|hx
  · exact h x hx
  · have he : ⇑bump =ᶠ[𝓝 x] 0 :=
      ((continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hx)).mono
        fun _ (hy : _ < _) => bump.zero_of_le_dist hy.le
    rwa [jnorm_congr he, jnorm_zero_fun]

variable [Request] [Design]

private abbrev toll [Moment] := (d ^ c 158)⁻¹

private lemma toll_ge [Moment] : 1 ≤ toll :=
  (one_le_inv₀ width_pos).mpr (pow_le_one₀ d_pos.le d_lt_one.le)

private lemma depth_inner [Moment] {x : V 4} {k : ℕ} {B : ℝ}
    (h : jnorm k defZ x ≤ B) :
    max 1 (jnorm k (fun y => 2 + (3*toll) * defZ y) x) ≤ (2 + 3*B) * toll := by
  have hw : 1 ≤ toll := toll_ge
  have hw' := zero_le_one.trans hw
  have hb := (jnorm_nonneg ..).trans h
  refine max_le (one_le_mul_of_one_le_of_one_le (by linarith only [hb]) hw) ?_
  refine (jnorm_add (contDiffAt_const (c := (2 : ℝ)))
    ((contDiffAt_const (c := 3*toll)).smul cd_z.contDiffAt)).trans ?_
  erw [jnorm_const, jnorm_const_smul (3*toll) cd_z.contDiffAt]
  rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    Real.norm_of_nonneg (show 0 ≤ 3*toll by positivity)]
  rw [add_mul, mul_right_comm _ B]
  exact add_le_add (le_mul_of_one_le_right (by norm_num) hw)
    (mul_le_mul_of_nonneg_left h (by positivity))

private lemma depth_bound (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ [Moment] (x : V 4), -0.4 ≤ defZ x →
      jnorm k depth x ≤ A * toll^k := by
  obtain ⟨B,hB,hb⟩ := z_bound k
  obtain ⟨C,hC,hc⟩ := step_bound k
  refine ⟨k.factorial * C * (2 + 3*B)^k, by positivity, ?_⟩
  intro _ x hx
  have hi := depth_inner (hb x hx)
  let i (y) := 2 + (3*toll) * defZ y
  have hd : ContDiffAt ℝ k i x :=
    contDiffAt_const.add (contDiffAt_const.mul cd_z.contDiffAt)
  refine (jnorm_comp
    ((Real.smoothTransition.contDiff (n := ⊤)).of_le (lt_inf k).le).contDiffAt hd).trans ?_
  rw [mul_assoc _ (_ ^ k), ← mul_pow]
  have hn : 0 ≤ max 1 (jnorm k i x) := zero_le_one.trans (le_max_left ..)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hc _) (Nat.cast_nonneg _))
    (pow_le_pow_left₀ hn hi _) (pow_nonneg hn _) (by positivity)

private lemma time_bound (k : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ [Moment] (x : V 4),
      jnorm k time x ≤ A ∧
      jnorm k (fun y => time (y + tx (2*π) 0) - time y) x ≤ B * m := by
  obtain ⟨A,hA,ha⟩ := bump_bound k
  obtain ⟨C,hC,hc⟩ := bump_bound (k+1)
  refine ⟨A, C * (2*π), hA, by positivity, ?_⟩
  intro _ x
  let L := m • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
  have hL (y : V 4) : ‖L y‖ ≤ ‖y‖ := by
    change ‖m * y 0‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg m_pos.le]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (lt_trans m_lt_M ((M_lt_h.trans h_lt_d).trans d_lt_one)).le).trans
      (norm_le_pi_norm y 0)
  let a := tx (2*π) (0:V 3)
  refine ⟨(jnorm_proj hL bump.contDiff x).trans (ha _), ?_⟩
  have he : (fun y => time (y+a) - time y) =
      (fun t => bump (t + L a) - bump t) ∘ L :=
    funext fun y => congrArg (fun z => bump z - _) (L.map_add y a)
  rw [he]
  refine (jnorm_proj hL ((bump.contDiff.comp
    (contDiff_id.add contDiff_const)).sub bump.contDiff) x).trans
    ((jnorm_difference bump.contDiff hc _ _).trans ?_)
  rw [show L a = m * (2*π) from rfl, Real.norm_of_nonneg
    (mul_nonneg m_pos.le (by positivity)), mul_comm m, ← mul_assoc]

private lemma cut_bound (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ [Moment] (x : V 4), -0.4 ≤ defZ x →
      jnorm k cut x ≤ A*toll^k ∧
      jnorm k (fun y => cut (y + tx (2*π) 0) - cut y) x ≤ A*toll^k*m := by
  obtain ⟨A,B,hA,hB,ht⟩ := time_bound k
  obtain ⟨C,hC,hc⟩ := depth_bound k
  refine ⟨2^k * max A B * C, by positivity, ?_⟩
  intro _ x hx
  have h (f : V 4 → ℝ) (hf : ContDiff ℝ ∞ f)
      (r : ℝ) (he : jnorm k f x ≤ max A B * r) :
      jnorm k (f • depth) x ≤ 2^k * max A B * C * toll^k * r := by
    have hr := (jnorm_nonneg ..).trans he
    refine (jnorm_smul ((hf.of_le (lt_inf k).le).contDiffAt)
      ((cd_depth.of_le (lt_inf k).le).contDiffAt)).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) (hc _ hx)
      (jnorm_nonneg ..) (mul_nonneg (by positivity) hr)).trans_eq (by ring)
  constructor
  · rw [← mul_one (_ * toll^k)]
    exact h time cd_time 1 (by rw [mul_one]; exact le_max_of_le_left (ht x).1)
  · have he : (fun y => cut (y + tx (2*π) 0) - cut y) =
        (fun y => time (y + tx (2*π) 0) - time y) • depth := by
      funext y
      simp only [cut, depth, defZ, sp_add, sp_tx, add_zero, Pi.mul_apply, smul_eq_mul, sub_mul]
    rw [he]
    exact h _ ((cd_time.comp (contDiff_id.add contDiff_const)).sub cd_time) m
      ((ht x).2.trans (mul_le_mul_of_nonneg_right (le_max_right ..) m_pos.le))

section

variable [Moment]

private lemma clip_sub (g : Rep) : clip g - bg = cut • (g - bg) :=
  funext fun _ => add_sub_cancel_left _ _

private lemma diff_clip (s : ℝ) (g : Rep) :
    Puffer.diff s (clip g) =
      (fun y => cut (y + tx s 0) - cut y) • (g - bg) +
      (fun y => cut (y + tx s 0)) • Puffer.diff s g := by
  funext y
  change clip g (y + tx s 0) - clip g y =
    (cut (y + tx s 0) - cut y) • (g y - bg y) +
    cut (y + tx s 0) • (g (y + tx s 0) - g y)
  have he : bg (y + tx s 0) = bg y := by rw [bg, sp_add, sp_tx, add_zero]; rfl
  rw [clip, clip, he, add_sub_add_left_eq_sub, sub_smul]
  rw [sub_add_eq_add_sub, ← smul_add, add_comm (_ - bg y), sub_add_sub_cancel]

private lemma off (ht : m * (2*π) ≤ 5) (x : V 4) (hx : ¬ Puffer.active x) (g : Rep) :
    clip g - bg =ᶠ[𝓝 x] 0 ∧ Puffer.diff (2*π) (clip g) =ᶠ[𝓝 x] 0 := by
  have hc : IsClosed {y | Puffer.active y} :=
    (isClosed_le (continuous_apply 0).abs continuous_const).inter
      (isClosed_le continuous_const (cd_z (k := ∞)).continuous)
  have h : ∀ᶠ y in 𝓝 x, ¬ Puffer.active y := hc.isOpen_compl.eventually_mem hx
  rw [clip_sub, diff_clip]
  constructor
  · exact h.mono fun y hy => by
      change cut y • (g - bg) y = 0
      rw [cut_zero hy, zero_smul]
  · refine h.mono fun y hy => ?_
    have hy' : cut (y + tx (2*π) 0) = 0 := by
      rw [Puffer.active, le_div_iff₀ m_pos, mul_comm] at hy
      rcases not_and_or.mp hy with ht'|hz
      · rw [cut, time_zero, zero_mul]
        rw [Pi.add_apply, tx_zero]
        have he : |y 0| ≤ |y 0 + 2*π| + 2*π := by
          simpa only [add_sub_cancel_right, abs_of_pos (show 0 < 2*π by positivity)] using
            (abs_sub (y 0 + 2*π) (2*π))
        linarith only [ht,ht', mul_le_mul_of_nonneg_left he m_pos.le]
      · rw [cut, depth_zero, mul_zero]
        rw [defZ, sp_add, sp_tx, add_zero]
        exact (not_le.mp hz).le
    change (cut _ - cut _) • (g - bg) y + cut _ • Puffer.diff (2*π) g y = 0
    rw [hy', cut_zero hy, sub_self, zero_smul, zero_smul, zero_add]

end

/-- Polynomial loss for prefacing, mildly order-dependent. -/
@[expose] def loss [Moment] (k : ℕ) : ℝ :=
  d ^ (-(c 159 : ℝ) * (k+1))

lemma loss_pos [Moment] (k : ℕ) : 0 < loss k :=
  Real.rpow_pos_of_pos d_pos _

private abbrev pl [Moment] (k : ℕ) : ℝ :=
  d ^ (-(c 158 : ℝ) * (k+1))

omit [Request] [Design] in
private lemma product {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V 4 → ℝ} {g : V 4 → F} {k : ℕ} {x : V 4}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    {a b : ℝ} (h : jnorm k f x ≤ a) (h' : jnorm k g x ≤ b) :
    jnorm k (f • g) x ≤ 2^k * a * b :=
  (jnorm_smul hf.contDiffAt hg.contDiffAt).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity)) h' (jnorm_nonneg ..)
      (mul_nonneg (by positivity) ((jnorm_nonneg ..).trans h)))

variable [Scene]

private lemma dominates (k : ℕ) (A : ℝ) :
    Ev (2^k * (A * toll^k) * (√M * pl k) ≤ √M * loss k ∧
      2^k * (A * toll^k * m) * (√M * pl k) + 2^k * (A * toll^k) * (M * √M * pl k) ≤
        M * √M * loss k) := by
  unfold loss
  price []

private lemma thin : Ev (d ^ c 158 ≤ 0.4) := by price []

variable [Puffer] [PufferOK]

/-- Global estimates, including through the cutoff region. -/
lemma bounds (k : ℕ) :
    Ev (∀ x, jnorm k (preface - bg) x ≤ √M * loss k ∧
      jnorm k (Puffer.diff (2*π) preface) x ≤ M * √M * loss k) := by
  obtain ⟨A,_,hc⟩ := cut_bound k
  have hm : Ev (m * (2*π) ≤ 5) := by price []
  filter_upwards [PufferOK.gloss, PufferOK.small k, PufferOK.periodic k, thin, hm,
    dominates k A] with i hg hb hp hw ht ha
  intro x
  by_cases hx : Puffer.active x
  swap
  · obtain ⟨h₁,h₂⟩ := off ht x hx Puffer.g
    rw [preface, jnorm_congr h₁, jnorm_congr h₂, jnorm_zero_fun]
    exact ⟨mul_nonneg (Real.sqrt_nonneg _) (loss_pos _).le,
      mul_nonneg (mul_nonneg M_pos.le (Real.sqrt_nonneg _)) (loss_pos _).le⟩
  have hz := (neg_le_neg hw).trans hx.2
  have cg := hg.smooth.of_le (lt_inf k).le
  have cb := cg.sub cd_bg
  have cc := cd_cut.of_le (lt_inf k).le
  rw [preface, diff_clip, clip_sub]
  refine ⟨(product cc cb (hc x hz).1 (hb x hx)).trans ha.1, ?_⟩
  let a := tx (2*π) (0:V 3)
  have cT : ContDiff ℝ k (fun y : V 4 => y + a) :=
    contDiff_id.add contDiff_const
  have ct : ContDiff ℝ k (fun y => cut (y+a)) := cc.comp cT
  have cd := ct.sub cc
  have cp : ContDiff ℝ k (Puffer.diff (2*π) Puffer.g) := (cg.comp cT).sub cg
  have hv : jnorm k (fun y => cut (y + tx (2*π) 0)) x ≤ A*toll^k := by
    rw [jnorm_comp_add_right]
    exact (hc _ (by rwa [defZ, sp_add, sp_tx, add_zero])).1
  exact (jnorm_add (cd.smul cb).contDiffAt (ct.smul cp).contDiffAt).trans
    ((add_le_add (product cd cb (hc x hz).2 (hb x hx))
      (product ct cp hv (hp x hx))).trans ha.2)

end Preface

/-! ## Conclusions -/

namespace Preface

open DiskChart

variable [Request] [Design] [Scene] [Puffer]

lemma agrees [UIdx] {x : V 4}
    (ht : |x 0| ≤ 14 / m) (hz : -(d ^ c 158) / 4 ≤ defZ x) :
    preface =ᶠ[𝓝 x] Puffer.g := clip_eq _ ht hz

lemma agrees_disk [UIdx] {x : V 4} (ht : |x 0| ≤ 14 / m) (hz : 0 ≤ defZ x) :
    preface =ᶠ[𝓝 x] Puffer.g :=
  agrees ht ((div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr width_pos.le) (by norm_num)).trans hz)

lemma south [UIdx] {x : V 4} (hz : defZ x ≤ -(d ^ c 158)) : preface x = bg x :=
  clip_south _ hz

variable [PufferOK]

lemma tiny (ε : ℝ) (hε : 0 < ε) :
    Ev (∀ x, ‖preface x - bg x‖ ≤ ε) := by
  have h : Ev (√M * loss 0 ≤ ε) := by unfold loss; price [hε]
  exact ((bounds 0).and h).mono fun hb x =>
    (norm_le_jnorm 0 (preface - bg) x).trans ((hb.1 x).1.trans hb.2)

variable [DoubleTheory]

lemma nice : Ev (Yard.Nice preface) := by
  obtain ⟨δ,hδ,h⟩ := yard_nice
  filter_upwards [PufferOK.gloss, thin, tiny δ hδ] with i hg hw hb
  exact h _ (smooth hg) (symm hg) (flip hg)
    (fun _ hx => south (hx.trans (neg_le_neg hw))) hb

lemma wall :
    Ev (∀ x, defZ x = 0 → bil (preface x)⁻¹ (Yard.dz x) (Yard.dz x) = 1) :=
  (nice.and PufferOK.gloss).mono fun h x hz =>
    unit_normal hz (det_sliced (h.1.sliced x)) (normal h.2 hz)

lemma disk : Ev (EvenDisk preface) := PufferOK.gloss.mono fun hg => even hg

lemma opposite : Ev (∀ p, doubled preface (ESU.opposite p) = doubled preface p) :=
  (disk.and nice).mono fun h =>
    doubled_opposite (fun x _ => h.2.flip x) h.1.cm.continuous

lemma good : Ev (Ray.Good (doubled preface)) := by
  obtain ⟨δ,hδ,h⟩ := good_disk_radius
  exact (disk.and (tiny δ hδ)).mono fun hh => h _ hh.1 fun x _ => hh.2 x

lemma mild : Ev (Ray.Mild (doubled preface) (√M * d ^ (-(c 160 : ℝ)))) := by
  obtain ⟨C,hC⟩ := DoubleTheory.bounds 2
  have h : Ev (C * (√M * loss 2) ≤ √M * d ^ (-(c 160 : ℝ))) := by unfold loss; price []
  filter_upwards [bounds 2, good, disk, h] with i hb hg he hi
  have hs := hC.small le_rfl he (fun x _ => (hb x).1)
  exact ⟨hg, fun x hx hX => (hs x hx hX).trans hi⟩

lemma mild_any (ε : ℝ) (hε : 0 < ε) : Ev (Ray.Mild (doubled preface) ε) := by
  have h : Ev (√M * d ^ (-(c 160 : ℝ)) ≤ ε) := by price [hε]
  exact (mild.and h).mono fun hi => hi.1.mono hi.2

lemma cover (k : ℕ) :
    Ev (Ray.Cover (doubled preface - Ray.empty) k
      (√M * d ^ (-(c 160 : ℝ) * (k+1)))) := by
  obtain ⟨C,hC⟩ := DoubleTheory.bounds k
  have h : Ev (C * (√M * loss k) ≤ √M * d ^ (-(c 160 : ℝ) * (k+1))) := by
    unfold loss
    price []
  filter_upwards [bounds k, disk, h] with i hb he hi
  rw [← doubled_sub_bg]
  exact (hC.cover (he.sub even_bg) (fun x _ => (hb x).1)).mono hi

lemma close [Sparse] : Ray.Close (doubled preface) := by
  apply close_doubled disk
  intro k ε hε
  have h : Ev (√M * loss k ≤ ε) := by unfold loss; price [hε]
  exact ((bounds k).and h).mono fun hb x _ => (hb.1 x).1.trans hb.2

end Preface

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
