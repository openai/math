module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineTwoCut
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Stability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.Prod
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Two-cut comparison

Proof of `TwoCutAPI`.

* For stable inversion, pull into a stereographic chart. Divergence on
  STF tensors becomes the Cauchy–Riemann operator up to a scalar. We can
  use circular averaging to estimate at a point in that hemisphere: compare
  with a circle average at large coordinate radius. The average itself
  is small compared to the global maximum.
* For the comparison use the cylinder Ward law locally, integrating the
  resulting first-order identity along each generator.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TwoCut

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise

/-! ## Stereographic calculation -/

def scale (y : V 2) : ℝ := sph.factor y ^ 2

def H (y : V 2) : Mat 2 2 := scale y • 1

theorem scale_pos (y : V 2) : 0 < scale y := pow_pos (sph.factor_pos y) _

theorem scale_cd : ContDiff ℝ 1 scale := (sph.contDiff_factor _).pow _

theorem H_cd : ContDiff ℝ 1 H := scale_cd.smul contDiff_const

theorem H_eq (b : Bool) :
    (sph 2).inChart sph.round (sph.stereo b) = H :=
  funext (sph.round_in_stereo b)

theorem H_inv (y : V 2) : (H y)⁻¹ = (scale y)⁻¹ • 1 := by
  apply Matrix.inv_eq_right_inv
  simp [H, smul_smul, (scale_pos y).ne']

theorem H_pd (i : Fin 2) (y : V 2) :
    pd i H y = pd i scale y • 1 := by
  change pd i (scale • fun _ => (1: Mat 2 2)) y = _
  rw [pd_smul (scale_cd.differentiable (by simp) y) (differentiableAt_const _)]
  simp [pd]

theorem roundMetric (θ : sph 2) : (sph 2).IsMetricAt 1 sph.round θ := by
  constructor
  · intro p _
    rw [sph.chart, H_eq]
    exact H_cd.contDiffAt
  · refine .of_forall fun x => ?_
    simp [sph.round, Matrix.IsSymm]
  · rw [sph.round_eq, Matrix.det_smul, Matrix.det_one]
    have := sph.denom_side θ
    positivity

def E (b : Bool) (y : V 2) : Mat 3 2 :=
  sph.frame ((sph.stereo b).symm y) * jac (flat 2) (sph 2) (sph.stereo b).symm y

theorem E_cd (b : Bool) (k : ℕ∞ω) : ContDiff ℝ k (E b) := by
  refine contDiff_matrix.mpr fun i j => ?_
  have h (y : V 2) : E b y i j = pd j (sph.param b) y i := by
    change (E b y).col j i = _
    rw [← Matrix.mulVec_single_one, E, sph.frame_jac_stereo_symm]
    rfl
  simp_rw [h]
  exact contDiff_pi.mp ((sph.contDiff_param b _).pd j le_rfl) _

def patched (f : V 3 → Mat 3 3) (b : Bool) (y : V 2) : Mat 2 2 :=
  pull (f (sph.param b y)) (E b y)

theorem patch (f : V 3 → Mat 3 3) (b : Bool) :
    (sph 2).inChart ((sph 2).pullback (flat 3) sph.incl f) (sph.stereo b) = patched f b := by
  funext y
  simp only [Mfd.inChart, Mfd.pullback, (sph.hasJacAt_incl _).jac, patched, E,
    pull, Matrix.transpose_mul, Matrix.mul_assoc]
  rfl

variable {f g : V 3 → Mat 3 3}

theorem patched_cd {b : Bool} {y : V 2} (h : ContDiffAt ℝ 1 f (sph.param b y)) :
    ContDiffAt ℝ 1 (patched f b) y :=
  ((E_cd b 1).contDiffAt.matrix_transpose.matrix_mul
    (h.comp y (sph.contDiff_param b _).contDiffAt)).matrix_mul (E_cd b 1).contDiffAt

theorem STF.patched_diff (hf : STF f) (b : Bool) (y : V 2) :
    DifferentiableAt ℝ (patched f b) y :=
  (patched_cd (hf.cd ((sph.stereo b).symm y))).differentiableAt (by simp)

theorem E_gram (b : Bool) (y : V 2) :
    (E b y)ᵀ * E b y = scale y • 1 := by
  have h := sph.round_in_stereo b y
  simpa only [sph.round, E, scale, Matrix.transpose_mul, Matrix.mul_assoc] using h

theorem stereo_target (b : Bool) (y : V 2) : y ∈ (sph.stereo b).target := by
  simp [sph.stereo_target]

theorem E_range (b : Bool) (y : V 2) (v : V 3) (h : sph.param b y ⬝ᵥ v = 0) :
    ∃ w, E b y *ᵥ w = v := by
  let θ := (sph.stereo b).symm y
  obtain ⟨u, hu⟩ := (sph.mem_range_frame θ v).mpr h
  have j := (sph.isChart b 1).jac_left_inv ((sph.stereo b).map_target (stereo_target b y))
  rw [(sph.stereo b).right_inv (stereo_target b y)] at j
  refine ⟨jac (sph 2) (flat 2) (sph.stereo b) ((sph.stereo b).symm y) *ᵥ u, ?_⟩
  rw [E, Matrix.mulVec_mulVec, Matrix.mul_assoc, j, Matrix.mul_one]
  exact hu

theorem STF.project (hf : STF f) (b : Bool) (y : V 2) :
    E b y * ((E b y)ᵀ * f (sph.param b y)) = scale y • f (sph.param b y) := by
  let θ := (sph.stereo b).symm y
  refine Matrix.ext_of_mulVec_single fun j => ?_
  have h : θ.val ⬝ᵥ f θ.val *ᵥ Pi.single j 1 = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hf.symm θ).eq,
      hf.tangent θ, zero_dotProduct]
  obtain ⟨w, hw⟩ := E_range b y (f (sph.param b y) *ᵥ Pi.single j 1) h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
    ← hw, Matrix.mulVec_mulVec w, E_gram]
  simp [Matrix.smul_mulVec, Matrix.mulVec_smul]

def traceSq {n : ℕ} (A : Mat n n) : ℝ := (A * A).trace

theorem STF.patch_symm (hf : STF f) (b : Bool) (y : V 2) :
    (patched f b y).IsSymm := by
  have e : (f (sph.param b y)).IsSymm := hf.symm ((sph.stereo b).symm y)
  simp [patched, pull, Matrix.IsSymm, e.eq, Matrix.mul_assoc]

theorem STF.patch_trace (hf : STF f) (b : Bool) (y : V 2) :
    (patched f b y).trace = 0 := by
  have h : (f (sph.param b y)).trace = 0 := hf.trace ((sph.stereo b).symm y)
  rw [patched, pull, Matrix.trace_mul_comm, hf.project, Matrix.trace_smul, h, smul_zero]

theorem STF.patch_sq (hf : STF f) (b : Bool) (y : V 2) :
    traceSq (patched f b y) = scale y ^ 2 * traceSq (f (sph.param b y)) := by
  unfold traceSq patched pull
  set M := (E b y)ᵀ * f (sph.param b y)
  rw [Matrix.mul_assoc M, Matrix.trace_mul_comm M, Matrix.mul_assoc _ _ M]
  rw [Matrix.mul_assoc M, ← Matrix.mul_assoc]
  rw [show E b y * M = _ from hf.project b y, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, sq]

abbrev Jet := Mat 2 2 × (Fin 2 → Mat 2 2)

def jet (y : V 2) (h : V 2 → Mat 2 2) : Jet := (h y, fun i => pd i h y)

/-- Spatial divergence, acting on the spatial one-jet. -/
def D (y : V 2) : Jet →ₗ[ℝ] V 2 where
  toFun z j := ∑ a, ∑ b, (H y)⁻¹ a b * (z.2 a b j -
    ∑ l, (Coord.christ H y l a b * z.1 l j + Coord.christ H y l a j * z.1 b l))
  map_add' z w := by
    funext j
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, Matrix.add_apply,
      mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub]
    abel
  map_smul' r z := by
    funext j
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, Matrix.smul_apply,
      RingHom.id_apply, smul_eq_mul]
    simp only [mul_left_comm _ r, ← mul_add r, ← Finset.mul_sum, ← mul_sub r]

theorem divergence_at (θ : sph 2) (f : V 3 → Mat 3 3) :
    divergence f θ =
      D ((sph 2).chart θ θ) (jet ((sph 2).chart θ θ) (patched f (sph.side θ))) := by
  change (sph 2).div sph.round ((sph 2).pullback (flat 3) sph.incl f) θ = _
  rw [Mfd.div, sph.chart, H_eq, patch]
  rfl

theorem divergence_sub (θ : sph 2) (hf : ContDiffAt ℝ 1 f θ.1)
    (hg : ContDiffAt ℝ 1 g θ.1) :
    divergence (f - g) θ = divergence f θ - divergence g θ := by
  set b := sph.side θ
  set y := (sph 2).chart θ θ
  have e : sph.param b y = θ.1 :=
    congrArg sph.incl (((sph 2).chart θ).left_inv ((sph 2).mem θ))
  rw [← e] at hf hg
  have sub : patched (f - g) b = patched f b - patched g b := by
    funext z
    simp [patched, pull, Matrix.mul_sub, Matrix.sub_mul]
  rw [divergence_at, divergence_at, divergence_at, ← map_sub, sub]
  apply congrArg (D y)
  refine Prod.ext rfl (funext fun i => ?_)
  exact pd_sub ((patched_cd hf).differentiableAt (by simp))
    ((patched_cd hg).differentiableAt (by simp))

theorem STF.sub (hf : STF f) (hg : STF g) : STF (f - g) where
  cd θ := (hf.cd θ).sub (hg.cd θ)
  tangent θ := by rw [Pi.sub_apply, Matrix.sub_mulVec, hf.tangent, hg.tangent, sub_self]
  symm θ := (hf.symm θ).sub (hg.symm θ)
  trace θ := by rw [Pi.sub_apply, Matrix.trace_sub, hf.trace, hg.trace, sub_self]

theorem STF.div_pull [CurvatureAPI] (hf : STF f) (b : Bool) (y : V 2) :
    Coord.div H (patched f b) y =
      (jac (flat 2) (sph 2) (sph.stereo b).symm y)ᵀ *ᵥ
        divergence f ((sph.stereo b).symm y) := by
  let θ := (sph.stereo b).symm y
  have t : (sph 2).TensorAt 1 ((sph 2).pullback (flat 3) sph.incl f) θ := by
    intro x _
    rw [sph.chart, patch]
    apply patched_cd
    exact hf.cd ((sph.stereo (sph.side x)).symm _)
  have e := (roundMetric θ).div_inChart t (sph.isChart b 1)
    ((sph.stereo b).map_target (stereo_target b y)) (sph.cd_stereo_symm b 2 _)
  rw [H_eq, patch, show _ = y from (sph.stereo b).right_inv (stereo_target b y)] at e
  exact e

theorem christ_H (y : V 2) (l i j : Fin 2) :
    Coord.christ H y l i j =
    (2 : ℝ)⁻¹ * ((scale y)⁻¹ *
      (pd i scale y * (1 : Mat 2 2) j l + pd j scale y * (1 : Mat 2 2) i l -
        pd l scale y * (1 : Mat 2 2) i j)) := by
  unfold Coord.christ
  rw [H_inv, Finset.sum_eq_single l]
  · simp [H_pd]
  · intro k _ h
    simp [Ne.symm h]
  · simp

theorem diag {A : Mat 2 2} (t : A.trace = 0) : A 1 1 = -A 0 0 := by
  simp [Matrix.trace, Fin.sum_univ_two] at t
  linarith

theorem trace_nabla (A : V 2 → Mat 2 2) (y : V 2)
    (s : (A y).IsSymm) (t : (A y).trace = 0) (j : Fin 2) :
    Coord.nabla H A y 0 0 j + Coord.nabla H A y 1 1 j =
      pd 0 A y 0 j + pd 1 A y 1 j := by
  fin_cases j <;>
    simp [Coord.nabla, Fin.sum_univ_two, christ_H, s.apply 1 0, diag t] <;> ring

def encode : Mat 2 2 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => ⟨A 0 0, -A 1 0⟩
    map_add' := by intros; apply Complex.ext <;> simp [add_comm]
    map_smul' := by intros; apply Complex.ext <;> simp }

def xy : ℂ →L[ℝ] V 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => ![z.re, z.im]
    map_add' := by intros; funext i; fin_cases i <;> simp
    map_smul' := by intros; funext i; fin_cases i <;> simp }

theorem encode_eq (A : Mat 2 2) : encode A = ⟨A 0 0, -A 1 0⟩ := rfl
theorem xy_eq (z : ℂ) : xy z = ![z.re, z.im] := rfl

theorem encode_norm {A : Mat 2 2} (s : A.IsSymm) (t : A.trace = 0) :
    ‖encode A‖ ^ 2 = traceSq A / 2 := by
  simp [encode_eq, Complex.sq_norm, Complex.normSq_apply, traceSq, Matrix.trace,
    Matrix.mul_apply, Fin.sum_univ_two, diag t, s.apply 1 0]
  ring

/-! ## Circle estimate

Compare with the mean over a circle when the Cauchy–Riemann error
is only bounded rather than zero.
-/

namespace Mean

open MeasureTheory _root_.Set Complex
open scoped ComplexConjugate Real

theorem swap {G : ℝ → ℝ → ℂ} (h : Continuous (Function.uncurry G))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ t in (0 : ℝ)..a, ∫ r in (0 : ℝ)..b, G t r) =
      ∫ r in (0 : ℝ)..b, ∫ t in (0 : ℝ)..a, G t r := by
  simp only [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hb]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (h.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

-- `circleMap 0 1`.

def unitVec (t : ℝ) := (0 : ℂ) + ↑(1 : ℝ) * Complex.exp (t * I)

theorem spin (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z + I * L (z * I) = conj z * (L 1 + I * L I) := by
  have hz : ∃ a b : ℝ, z = a • 1 + b • I :=
    ⟨z.re, z.im, by simp [real_smul]⟩
  obtain ⟨a, b, rfl⟩ := hz
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, I_mul_I]
  simp only [map_add, map_smul, map_neg]
  simp [real_smul]
  linear_combination (b : ℂ) * L I * I_mul_I

variable {F : ℂ → ℂ} {R B M : ℝ} (h : ContDiff ℝ 1 F) (z : ℂ)

/-- Radial derivative. -/
def spoke (F : ℂ → ℂ) (z : ℂ) (t r : ℝ) : ℂ :=
  fderiv ℝ F (z + r • unitVec t) (unitVec t)

/-- Zero-integral correction. -/
def tangent (F : ℂ → ℂ) (z : ℂ) (r t : ℝ) : ℂ :=
  fderiv ℝ F (z + r • unitVec t) (unitVec t * I)

include h

theorem spoke_continuous : Continuous (Function.uncurry (spoke F z)) := by
  have hc : Continuous unitVec := continuous_circleMap _ _
  unfold Function.uncurry spoke
  exact ((h.continuous_fderiv (by simp)).comp
    (continuous_const.add (continuous_snd.smul (hc.comp continuous_fst)))).clm_apply
      (hc.comp continuous_fst)

theorem along (R t : ℝ) :
    (∫ r in (0 : ℝ)..R, spoke F z t r) = F (z + R • unitVec t) - F z := by
  have c : Continuous (spoke F z t) :=
    (spoke_continuous h z).comp (continuous_const.prodMk continuous_id')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => F (z + r • unitVec t))
    ?_ (c.intervalIntegrable _ _), zero_smul, add_zero]
  intro r _
  exact (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (by
    simpa using ((hasDerivAt_id' r).smul_const (unitVec t)).const_add z)

omit h in theorem unit_norm (t) : ‖unitVec t‖ = 1 :=
  (norm_circleMap_zero 1 t).trans abs_one

omit h in theorem unit_end : unitVec (2 * π) = unitVec 0 := by
  simp [unitVec, Complex.exp_two_pi_mul_I]

theorem tangent_continuous (r) : Continuous (tangent F z r) := by
  have hc : Continuous unitVec := continuous_circleMap _ _
  exact ((h.continuous_fderiv (by simp)).comp
    (continuous_const.add ((continuous_const (y := r)).smul hc))).clm_apply
      (hc.mul continuous_const)

theorem around {r : ℝ} (hr : r ≠ 0) :
    (∫ t in (0 : ℝ)..2 * π, tangent F z r t) = 0 := by
  refine smul_right_injective ℂ hr ?_
  beta_reduce
  rw [← intervalIntegral.integral_smul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => F (z + r • unitVec t)) ?_ ((show Continuous (fun t => r • tangent F z r t)
      from (continuous_const (y := r)).smul (tangent_continuous h z r)).intervalIntegrable _ _),
    unit_end, sub_self, smul_zero]
  intro t _
  rw [tangent, ← map_smul]
  exact (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_circleMap 0 1 t).const_smul r).const_add z)

theorem circle {r : ℝ} (hr : r ≠ 0)
    (hb : ∀ x, ‖fderiv ℝ F x 1 + I * fderiv ℝ F x I‖ ≤ B) :
    ‖∫ t in (0 : ℝ)..2 * π, spoke F z t r‖ ≤ B * |2 * π - 0| := by
  have c : Continuous fun t => spoke F z t r :=
    (spoke_continuous h z).comp (continuous_id'.prodMk continuous_const)
  have e := intervalIntegral.integral_add (c.intervalIntegrable 0 (2 * π) (μ := volume))
    (((tangent_continuous h z r).const_mul I).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul, around h z hr, mul_zero, add_zero] at e
  rw [← e]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  rw [spoke, tangent, spin, norm_mul, RCLike.norm_conj, unit_norm, one_mul]
  apply hb

theorem center (hr : 0 ≤ R)
    (hb : ∀ x, ‖fderiv ℝ F x 1 + I * fderiv ℝ F x I‖ ≤ B)
    (hm : ∀ v : ℂ, ‖v‖ = 1 → ‖F (z + R • v)‖ ≤ M) :
    ‖F z‖ ≤ M + B * R := by
  have hp : 0 < 2 * π := by positivity
  let S := fun t => F (z + R • unitVec t)
  have c : Continuous S :=
    h.continuous.comp (continuous_const.add
      ((continuous_const (y := R)).smul (continuous_circleMap 0 1)))
  let J := ∫ t in (0 : ℝ)..2 * π, S t
  have a : ‖J‖ ≤ M * |2 * π - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hm _ (unit_norm t))
  have d : ‖J - (2 * π - 0) • F z‖ ≤ B * |2 * π - 0| * |R - 0| := by
    unfold J
    rw [← intervalIntegral.integral_const,
      ← intervalIntegral.integral_sub (c.intervalIntegrable ..) intervalIntegrable_const]
    unfold S
    simp_rw [← along h z]
    rw [swap (spoke_continuous h z) hp.le hr]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r h' => ?_
    rw [uIoc_of_le hr] at h'
    exact circle h z h'.1.ne' hb
  apply (mul_le_mul_iff_left₀ hp).mp
  have e := norm_le_norm_sub_add ((2 * π - 0) • F z) J
  rw [norm_sub_rev, norm_smul, Real.norm_eq_abs] at e
  simp only [sub_zero, abs_of_nonneg hp.le, abs_of_nonneg hr] at e a d
  linarith only [e, a, d]

end Mean

/-! ## Uniform stable inversion -/

theorem defect {A : V 2 → Mat 2 2} (d : Differentiable ℝ A)
    (s : ∀ y, (A y).IsSymm) (t : ∀ y, (A y).trace = 0) (z : ℂ) :
    let y := xy z
    let L := fderiv ℝ (encode ∘ A ∘ xy) z
    let v := Coord.div H A y
    L 1 + Complex.I * L Complex.I = scale y • (⟨v 0, -v 1⟩ : ℂ) := by
  intro y
  have cr (j) :
      scale y * Coord.div H A y j = pd 0 A y 0 j + pd 1 A y 1 j := by
    simp [Coord.div, Fin.sum_univ_two, H_inv, ← mul_add, (scale_pos y).ne',
      trace_nabla A y (s y) (t y)]
  have e : pd 0 A y 0 1 = pd 0 A y 1 0 := by
    rw [← pd_matrix_elem (d y),
      show (fun y => A y 0 1) = fun y => A y 1 0 from funext fun y => (s y).apply _ _,
      pd_matrix_elem (d y)]
  have q : pd 1 A y 1 1 = -pd 1 A y 0 0 := by
    rw [← pd_matrix_elem (d y),
      show (fun y => A y 1 1) = -(fun y => A y 0 0) from funext fun y => diag (t y),
      pd_neg, pd_matrix_elem (d y)]
  dsimp only
  rw [(encode.hasFDerivAt.comp z ((d (xy z)).hasFDerivAt.comp z xy.hasFDerivAt)).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [show xy Complex.I = Pi.single 1 1 by funext i; fin_cases i <;> simp [xy_eq],
    show xy 1 = Pi.single 0 1 by funext i; fin_cases i <;> simp [xy_eq]]
  change encode (pd 0 A y) + Complex.I * encode (pd 1 A y) = _
  apply Complex.ext <;> simp [encode_eq, mul_neg, cr, e, q]
  ring

theorem scale_le (y : V 2) : scale y ≤ 4 := by
  have z : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  have h : sph.factor y ≤ 2 :=
    (div_le_iff₀ (by positivity : 0 < 1 + y ⬝ᵥ y)).mpr (by linarith)
  exact (pow_le_pow_left₀ (sph.factor_pos y).le h 2).trans (by norm_num)

theorem gram_le {J : Mat 2 2} {d a : ℝ} (h : d • (Jᵀ * J) = a • 1)
    (hd : 1 ≤ d) (ha : a ≤ 4) (i j : Fin 2) : |J i j| ≤ 2 := by
  have e := congrArg (fun A => A j j) h
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
  have z : J i j * J i j ≤ ∑ k, J k j * J k j :=
    Finset.single_le_sum (fun k _ => mul_self_nonneg (J k j)) (Finset.mem_univ i)
  have le := (le_mul_of_one_le_left ((mul_self_nonneg _).trans z) hd)
  rw [e] at le
  exact abs_le_of_sq_le_sq (by linarith) (by norm_num)

theorem jac_le (b : Bool) (y : V 2) (i j : Fin 2) :
    |jac (flat 2) (sph 2) (sph.stereo b).symm y i j| ≤ 2 := by
  have h := sph.round_in_stereo b y
  dsimp only at h
  rw [sph.round_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h
  exact gram_le h (one_le_pow₀ (sph.denom_side _)) (scale_le y) i j

theorem STF.div_coord_le [CurvatureAPI] (hf : STF f) {ε : ℝ}
    (hd : ∀ θ, ‖divergence f θ‖ ≤ ε) (b : Bool) (y : V 2) (j : Fin 2) :
    |Coord.div H (patched f b) y j| ≤ 4 * ε := by
  rw [hf.div_pull]
  unfold Matrix.mulVec dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply (Finset.sum_le_sum (g := fun _ => 2 * ε) ?_).trans
  · simp; linarith
  intro k _
  rw [abs_mul]
  exact mul_le_mul (jac_le b y k j) ((norm_le_pi_norm _ _).trans (hd _))
    (abs_nonneg _) (by norm_num)

theorem STF.defect_le [CurvatureAPI] (hf : STF f) {ε : ℝ}
    (hd : ∀ θ, ‖divergence f θ‖ ≤ ε) (b : Bool) (z : ℂ) :
    let L := fderiv ℝ (encode ∘ patched f b ∘ xy) z
    ‖L 1 + Complex.I * L Complex.I‖ ≤ 32 * ε := by
  dsimp only
  rw [defect (hf.patched_diff b) (hf.patch_symm b) (hf.patch_trace b),
    norm_smul, Real.norm_of_nonneg (scale_pos _).le]
  rw [show 32 * ε = 4 * (4 * ε + 4 * ε) by ring]
  refine mul_le_mul (scale_le _) ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    (norm_nonneg _) (by norm_num)
  simp only [abs_neg]
  exact add_le_add (hf.div_coord_le hd ..) (hf.div_coord_le hd ..)

def size (A : Mat 3 3) : ℝ := Real.sqrt (traceSq A / 2)

theorem norm_le_twice {A : Mat 3 3} (h : A.IsSymm) :
    ‖A‖ ≤ 2 * size A := by
  have e : traceSq A = ∑ i, ∑ j, (A i j) ^ 2 := by
    unfold traceSq
    nth_rw 2 [← h.eq]
    simp [Matrix.trace, Matrix.mul_apply, sq]
  have n : 0 ≤ size A := Real.sqrt_nonneg _
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have hs : 0 ≤ traceSq A := by rw [e]; positivity
  rw [mul_pow, size, Real.sq_sqrt (by positivity)]
  refine le_trans ?_ (by linarith : traceSq A ≤ _)
  rw [e]
  exact (Finset.single_le_sum (f := fun j => (A i j) ^ 2) (by intros; positivity)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, (A i j) ^ 2)
      (by intros; positivity) (Finset.mem_univ i))

theorem STF.max_size (hf : STF f) (θ : sph 2) :
    ∃ φ : sph 2, ∀ ψ : sph 2, size (f ψ.1) ≤ size (f φ.1) := by
  have c : Continuous (fun φ : sph 2 => f φ.1) :=
    continuous_iff_continuousAt.mpr (fun φ => (hf.cd φ).continuousAt.comp
      continuous_subtype_val.continuousAt)
  have h : Continuous (fun φ : sph 2 => size (f φ.1)) :=
    ((c.matrix_mul c).matrix_trace.div_const 2).sqrt
  obtain ⟨φ, _, hp⟩ := isCompact_univ.exists_isMaxOn ⟨θ, trivial⟩ h.continuousOn
  exact ⟨φ, fun ψ => hp (Set.mem_univ ψ)⟩

theorem STF.encode_size (hf : STF f) (b : Bool) (y : V 2) :
    ‖encode (patched f b y)‖ = scale y * size (f (sph.param b y)) := by
  rw [← Real.sqrt_sq (norm_nonneg _),
    encode_norm (hf.patch_symm ..) (hf.patch_trace ..), hf.patch_sq, mul_div_assoc,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (scale_pos y).le]
  rfl

theorem factor_complex (z : ℂ) : sph.factor (xy z) = 2 / (1 + ‖z‖ ^ 2) := by
  simp [sph.factor, xy_eq, dotProduct, Complex.sq_norm, Complex.normSq_apply]

theorem hemisphere (φ : sph 2) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧
    xy z = (sph 2).chart φ φ ∧ sph.param (sph.side φ) (xy z) = φ.1 ∧ 1 ≤ scale (xy z) := by
  let y := (sph 2).chart φ φ
  let z : ℂ := ⟨y 0, y 1⟩
  have h : xy z = y := by funext i; fin_cases i <;> simp [xy_eq, z]
  have e : sph.param (sph.side φ) (xy z) = φ.1 := by
    rw [h]
    exact congrArg sph.incl (((sph 2).chart φ).left_inv ((sph 2).mem φ))
  have hl : 1 ≤ sph.factor (xy z) := by
    rw [← sph.denom_param (sph.side φ), e]
    exact sph.denom_side φ
  refine ⟨z, ?_, h, e, one_le_pow₀ hl⟩
  rw [factor_complex, le_div_iff₀ (by positivity)] at hl
  linarith [sq_nonneg (‖z‖ - 1)]

theorem far {z : ℂ} (hz : ‖z‖ ≤ 1) (v : ℂ) (hv : ‖v‖ = 1) :
    scale (xy (z + (3 : ℝ) • v)) ≤ 1 / 2 := by
  let w := z + (3 : ℝ) • v
  have s := norm_sub_le w z
  rw [show w - z = (3 : ℝ) • v by unfold w; abel, norm_smul, hv,
    Real.norm_of_nonneg (by norm_num)] at s
  have h : sph.factor (xy w) ≤ 1 / 2 := by
    rw [factor_complex, div_le_iff₀ (by positivity)]
    linarith [sq_nonneg (‖w‖ - 2)]
  exact (pow_le_pow_left₀ (sph.factor_pos _).le h 2).trans (by norm_num)

theorem STF.bound [CurvatureAPI] (hf : STF f) {ε : ℝ}
    (hd : ∀ θ, ‖divergence f θ‖ ≤ ε) (θ : sph 2) :
    ‖f θ.1‖ ≤ 384 * ε := by
  obtain ⟨φ, hmax⟩ := hf.max_size θ
  let b := sph.side φ
  obtain ⟨z, hz, _, he, hl⟩ := hemisphere φ
  have c : ContDiff ℝ 1 (patched f b) :=
    contDiff_iff_contDiffAt.mpr fun y => patched_cd (hf.cd ((sph.stereo b).symm y))
  have far' (v) (hv : ‖v‖ = 1) :
      ‖encode (patched f b (xy (z + (3 : ℝ) • v)))‖ ≤ (1 / 2) * size (f φ.1) := by
    rw [hf.encode_size]
    exact mul_le_mul (far hz v hv) (hmax ((sph.stereo b).symm _)) (Real.sqrt_nonneg _)
      (by norm_num)
  have upper := Mean.center (encode.contDiff.comp (c.comp xy.contDiff)) z (R := 3)
    (by norm_num) (hf.defect_le hd b) far'
  rw [Function.comp_apply, Function.comp_apply, hf.encode_size, he] at upper
  have lower : size (f φ.1) ≤ _ := le_mul_of_one_le_left (Real.sqrt_nonneg _) hl
  linarith only [norm_le_twice (hf.symm θ), hmax θ, upper, lower]

theorem stable [CurvatureAPI] (hf : STF f) (hg : STF g) {ε : ℝ}
    (h : ∀ θ, ‖coded f θ - coded g θ‖ ≤ ε) (θ : sph 2) :
    ‖f θ.1 - g θ.1‖ ≤ 576 * ε := by
  rw [show 576 * ε = 384 * (3 / 2 * ε) by ring]
  refine (hf.sub hg).bound (fun φ => ?_) θ
  rw [divergence_sub φ (hf.cd _) (hg.cd _)]
  specialize h φ
  rw [coded, coded, Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by norm_num)] at h
  linarith only [h]

theorem unique [CurvatureAPI] (hf : STF f) (hg : STF g) (h : divergence f = divergence g)
    (θ : sph 2) : f θ.1 = g θ.1 := by
  have he : coded f = coded g := by rw [coded, coded, h]
  simpa [sub_eq_zero] using stable hf hg (ε := 0) (fun _ => by rw [he, sub_self, norm_zero]) θ

/-! ## Projection -/

open ADS.Tangent

def FitsImage (F : sph 2 → V 2) (f : V 3 → Mat 3 3) (ε : ℝ) :=
  ∀ θ, ‖F θ - coded f θ‖ ≤ ε

theorem STF.zero : STF 0 where
  cd _ := contDiffAt_const
  tangent _ := Matrix.zero_mulVec _
  symm _ := Matrix.isSymm_zero
  trace _ := Matrix.trace_zero _ _

theorem nearest (n) (F : sph 2 → V 2) :
    ∃ g, STF g ∧ (∀ f, STF f → F = coded f → F = coded g) ∧
      ∀ f ε, STF f → FitsImage F f ε → FitsImage F g (ε + tol n) := by
  by_cases h : ∃ f, STF f ∧ F = coded f
  · obtain ⟨g, hg, rfl⟩ := h
    refine ⟨_, hg, fun _ _ _ => rfl, fun f ε _ hf θ => ?_⟩
    rw [sub_self, norm_zero]
    exact add_nonneg ((norm_nonneg _).trans (hf θ)) (tol_pos n).le
  let E := {ε | ∃ f, STF f ∧ FitsImage F f ε}
  have low : BddBelow E := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, hf⟩
    exact (norm_nonneg _).trans (hf Classical.ofNonempty)
  by_cases ne : E.Nonempty
  · obtain ⟨_, ⟨g, hg, hfit⟩, hle⟩ :=
      exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf E) (tol_pos n))
    exact ⟨g, hg, fun f hf e => (h ⟨f, hf, e⟩).elim, fun f ε hf hε θ =>
      (hfit θ).trans (hle.le.trans (add_le_add (csInf_le low ⟨f, hf, hε⟩) le_rfl))⟩
  · exact ⟨0, STF.zero, fun f hf e => (h ⟨f, hf, e⟩).elim,
      fun f ε hf hε => (ne ⟨ε, f, hf, hε⟩).elim⟩

theorem project : ∃ P, Projection P := by
  choose P stf hex near using nearest
  exact ⟨P, stf, fun n _ hf => (hex n _ _ hf rfl).symm,
    fun n F _ _ hf h => near n F _ _ hf h⟩

theorem recover [CurvatureAPI] (hf : STF f) {F : ℕ → sph 2 → V 2}
    (h : TendstoUniformly F (coded f) atTop) (P) (hp : Projection P) :
    TendstoUniformly (fun n (θ : sph 2) => P n (F n) θ.1) (fun θ => f θ.1) atTop := by
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  have he : 0 < ε / 2000 := by positivity
  filter_upwards [h _ he, tendsto_tol.eventually (gt_mem_nhds he)] with n hn hs θ
  have ha := hp.near n (F n) (ε := ε / 2000) hf (fun φ => by
    rw [← dist_eq_norm_sub, dist_comm]; exact (hn φ).le)
  rw [dist_eq_norm_sub]
  refine lt_of_le_of_lt (stable hf (hp.stf ..) (ε := 3 * (ε / 2000)) ?_ θ) (by linarith)
  intro φ
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F n φ) _).trans ?_
  have hh := hn φ
  rw [dist_eq_norm_sub] at hh
  linarith only [hh, ha φ, hs]

/-! ## Uniformity for spatial divergence coefficients -/

/-! ## Cylinder chart -/

variable (θ : sph 2)

abbrev stereo := (sph 2).chart θ
abbrev chart := cyl.chart (0, θ)
abbrev foot := stereo θ θ

theorem chart_at (t : ℝ) : cyl.chart (t, θ) = chart θ := rfl

theorem chart_pair (q : cyl) : chart θ q = tx q.1 (stereo θ q.2) := by
  funext i; fin_cases i <;> rfl

theorem sym_pair (x : V 3) :
    (chart θ).symm x = (x 0, (stereo θ).symm (sp x)) := by
  rw [chart, chart_prod_symm_apply]
  rw [show ((vprod 1 2).symm x).2 = sp x by funext i; fin_cases i <;> rfl]
  rfl

theorem chart_cd (x : V 3) : CdAt (flat 3) cyl 1 (chart θ).symm x := by
  have ht : x ∈ (chart θ).target := by
    exact ⟨trivial, trivial, stereo_target _ _⟩
  have := cdAt_chart_symm (cyl.reg_one _) ((chart θ).map_target ht)
  rwa [(chart θ).right_inv ht] at this

abbrev earth (q : cyl) := q.2.val

theorem earth_chart :
    earth ∘ (chart θ).symm = sph.param (sph.side θ) ∘ sp := by
  funext x
  rw [Function.comp_apply, sym_pair]
  rfl

theorem jac_cyl_chart (x : V 3) (i : Fin 3) :
    jac (flat 3) (flat 4) (cylMap ∘ (chart θ).symm) x *ᵥ Pi.single i 1 =
      tx (if 0 = i then 1 else 0)
        (fderiv ℝ (sph.param (sph.side θ)) (sp x) (sp (Pi.single i 1))) := by
  let F := sph.param (sph.side θ) (n := 2)
  have e : cylMap ∘ (chart θ).symm = fun x => tx (x 0) ((F ∘ sp) x) := by
    funext x
    rw [Function.comp_apply, sym_pair]
    rfl
  have h := (sph.contDiff_param (sph.side θ) 1).differentiable (by simp) (sp x)
  rw [jac_flat_mulVec, e]
  change pd _ _ _ = _
  rw [pd_tx (differentiableAt_apply ..) (h.comp x (differentiable_sp x)), pd_proj,
    pd_comp h (differentiable_sp x), pd_sp]

def cylinder (x : V 3) : Mat 3 3 :=
  Matrix.diagonal fun i => if i = 0 then -1 else scale (sp x)

theorem cyl_eq : cyl.inChart cylMetric (chart θ) = cylinder := by
  funext x
  ext i j
  have f (q : cyl) : sph.factor (sp (cylMap q)) = 1 := by
    simp [cylMap, sph.factor, q.2.property]
    norm_num
  rw [← bil_single (cyl.inChart _ _ _), Mfd.inChart, Mfd.pullback, cylMetric, Mfd.pullback,
    ← pull_mul, ← jac_comp (M := flat 3) (f := (chart θ).symm) x (cd_cylMap _) (chart_cd θ x),
    bil_pull, bil_bg, f, jac_cyl_chart, jac_cyl_chart]
  simp only [tx_zero, sp_tx, sph.dot_fderiv_param]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [sp_single_zero, sp_single_succ, cylinder, scale, Matrix.diagonal_apply,
      Pi.single_apply, eq_comm]

theorem cyl_inv (x : V 3) :
    (cylinder x)⁻¹ =
    Matrix.diagonal fun i => if i = 0 then -1 else (scale (sp x))⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [cylinder, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split <;> simp [(scale_pos _).ne']

theorem cyl_pd (k : Fin 3) (x : V 3) (i j : Fin 3) :
    pd k cylinder x i j =
    if i = j ∧ i ≠ 0 then fderiv ℝ scale (sp x) (sp (Pi.single k 1)) else 0 := by
  have d := scale_cd.differentiable (by simp) (sp x)
  have d' : DifferentiableAt ℝ cylinder x := by
    refine differentiableAt_matrix.mpr fun i j => ?_
    simp_rw [cylinder, Matrix.diagonal_apply]
    split
    · split
      · exact differentiableAt_const _
      · exact d.comp x (differentiable_sp x)
    · exact differentiableAt_const _
  rw [← pd_matrix_elem d']
  simp_rw [cylinder, Matrix.diagonal_apply]
  split
  · split
    · simp_all [pd]
    · rename_i h g
      rw [ite_eq_left ⟨h, g⟩]
      change pd _ (scale ∘ sp) _ = _
      rw [pd_comp d (differentiable_sp x), pd_sp]
  · rename_i h
    simp [pd, h]

theorem christ_time (x : V 3) (l j : Fin 3) :
    Coord.christ cylinder x l 0 j = 0 := by
  simp [Coord.christ, cyl_pd, sp_single_zero]

theorem christ_vertical (x : V 3) (i j : Fin 3) :
    Coord.christ cylinder x 0 i j = 0 := by
  rw [Coord.christ, cyl_inv, Finset.sum_eq_single 0]
  · simp [cyl_pd, sp_single_zero]
  · intros; simp [eq_comm, *]
  · simp

theorem christ_horizontal (x : V 3) (l i j : Fin 2) :
    Coord.christ cylinder x l.succ i.succ j.succ = Coord.christ H (sp x) l i j := by
  rw [christ_H, Coord.christ]
  simp only [cyl_inv, cyl_pd]
  simp [Matrix.diagonal_apply, Matrix.one_apply, sp_single_succ, pd]

def ang : Mat 3 3 →L[ℝ] Mat 2 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => A.submatrix Fin.succ Fin.succ
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem ang_apply (A : Mat 3 3) (i j : Fin 2) : ang A i j = A i.succ j.succ := rfl

def sliceJet (A : V 3 → Mat 3 3) (x : V 3) : Jet :=
  (ang (A x), fun i => ang (pd i.succ A x))

theorem D_sum (y : V 2) (z : Jet) (j : Fin 2) :
    D y z j = ∑ a, (scale y)⁻¹ * (z.2 a a j - ∑ l,
      (Coord.christ H y l a a * z.1 l j + Coord.christ H y l a j * z.1 a l)) := by
  simp [D, H_inv, Matrix.one_apply]

theorem div_split (A : V 3 → Mat 3 3) (x : V 3) (j : Fin 2) :
    Coord.div cylinder A x j.succ =
      -pd 0 A x 0 j.succ + D (sp x) (sliceJet A x) j := by
  unfold Coord.div
  rw [cyl_inv, D_sum]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  rw [Fin.sum_univ_succ]
  apply congrArg₂ (· + ·)
  · simp [Coord.nabla, christ_time]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Coord.nabla, Fin.sum_univ_succ]
    simp [christ_vertical, christ_horizontal, sliceJet, ang_apply]

/-! ## Moving-cut Ward identity -/

variable {U : Set cyl} {τ : cyl → Mat 3 3} {p : Pol} {m u : ℝ} {o : sph 2 → ℝ}

def raster (p : Pol) (m : ℝ) (O : V 2 → ℝ) (x : V 3) :=
  tx (O (sp x) + p.sign * m * x 0) (sp x)

theorem sample :
    cyl.inChart (m • τ ∘ Tangent.stamp m p o) (chart θ) =
      m • (cyl.inChart τ (chart θ) ∘ raster p m (o ∘ (stereo θ).symm)) := by
  rw [Mfd.inChart_smul, chart, inChart_sample τ (Tangent.stamp m p o) (fun _ => rfl)]
  congr 2
  funext x
  change chart θ (Tangent.stamp m p o ((chart θ).symm x)) = _
  rw [sym_pair, chart_pair]
  unfold Tangent.stamp raster
  dsimp only [Function.comp_apply]
  rw [(stereo θ).right_inv (stereo_target _ _)]

theorem pd_scan {O : V 2 → ℝ} {A : V 3 → Mat 3 3} {x : V 3}
    (d : DifferentiableAt ℝ O (sp x))
    (h : DifferentiableAt ℝ A (raster p m O x))
    (i : Fin 2) :
    pd i.succ (A ∘ raster p m O) x =
      pd i.succ A (raster p m O x) + pd i O (sp x) • pd 0 A (raster p m O x) := by
  have dsp := differentiable_sp x
  have dt : DifferentiableAt ℝ (fun x : V 3 => p.sign * m * x 0) x := by fun_prop
  have du := (d.comp x dsp).fun_add dt
  have hr : DifferentiableAt ℝ (raster p m O) x := du.tx dsp
  have pr : pd i.succ (raster p m O) x =
      Pi.single i.succ 1 + pd i O (sp x) • Pi.single 0 1 := by
    rw [show raster p m O = fun x => tx ((O ∘ sp) x + p.sign * m * x 0) (sp x) from rfl,
      pd_tx du dsp, pd_fun_add _ dt, pd_const_mul, pd_proj, pd_comp d dsp, pd_sp, sp_single_succ]
    · simp [Ne.symm (Fin.succ_ne_zero i)]
      rw [← tx_single_succ, ← tx_single_zero, ← tx_smul, ← tx_add]
      simp [pd]
    · exact d.comp x dsp
  rw [pd_comp h hr, pr, map_add, map_smul]
  rfl

def readL (v : V 2) : Mat 3 3 →L[ℝ] V 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A j => A 0 j.succ + ∑ i : Fin 2, v i * A i.succ j.succ
    map_add' := by
      intro A B; funext j
      simp [mul_add, Finset.sum_add_distrib]
      abel
    map_smul' := by
      intro c A; funext j
      simp [mul_left_comm _ c, mul_add] }

theorem D_scan {O : V 2 → ℝ} {A : V 3 → Mat 3 3} {x : V 3}
    (d : DifferentiableAt ℝ O (sp x))
    (h : DifferentiableAt ℝ A (raster p m O x))
    (hdiv : Coord.div cylinder A (raster p m O x) = 0) :
    D (sp x) (sliceJet (A ∘ raster p m O) x) =
      readL (Coord.gradUp H O (sp x)) (pd 0 A (raster p m O x)) := by
  set y := raster p m O x
  have e : sliceJet (A ∘ raster p m O) x =
      sliceJet A y + (0, fun i => pd i O (sp x) • ang (pd 0 A y)) := by
    simp only [sliceJet, pd_scan d h, map_add, map_smul, Prod.mk_add_mk, add_zero]
    rfl
  funext j
  have z := (div_split A y j).symm.trans (congrFun hdiv j.succ)
  rw [show sp y = sp x by simp [y, raster]] at z
  rw [e, map_add, Pi.add_apply,
    show D (sp x) (sliceJet A y) j = pd 0 A y 0 j.succ from neg_add_eq_zero.mp z |>.symm,
    D_sum]
  change _ = pd 0 A y 0 j.succ + ∑ i : Fin 2, Coord.gradUp H O (sp x) i * _
  simp [Coord.gradUp, H_inv, Matrix.smul_mulVec, ang_apply, mul_assoc]

theorem sliceJet_smul (c : ℝ) (A : V 3 → Mat 3 3) (x : V 3) :
    sliceJet (c • A) x = c • sliceJet A x := by
  simp only [sliceJet, Pi.smul_apply, pd_const_smul, map_smul]
  rfl

theorem ward
    (h : IsStress 1 U τ) (ho : Cd (sph 2) line 1 o)
    (mem : Tangent.stamp m p o (u, θ) ∈ U) :
    HasDerivAt (fun w => reading p m τ o w θ)
      (D (foot θ) (sliceJet (cyl.inChart (m • τ ∘ Tangent.stamp m p o) (chart θ)) (tx u (foot θ)))) u := by
  let A := cyl.inChart τ (chart θ)
  let O := o ∘ (stereo θ).symm
  let y := foot θ
  let t := fun w => o θ + p.sign * m * w
  change (t u, θ) ∈ U at mem
  have e : raster p m O (tx u y) = tx (t u) y := by
    simp [raster, O, y, foot, (stereo θ).left_inv ((sph 2).mem θ), t]
  have d : DifferentiableAt ℝ O y :=
    ((ho θ).linear_target θ ((sph 2).mem θ)).differentiableAt (by simp)
  have da : DifferentiableAt ℝ A (tx (t u) y) := by
    have g := (h.tensorAt _ mem _ (cyl.mem _)).differentiableAt (by simp)
    rw [chart_at, chart_pair] at g
    exact g
  have hdiv := h.div _ mem
  rw [Mfd.div, chart_at, chart_pair, cyl_eq] at hdiv
  have eq := D_scan (O := O) (A := A) (p := p) (m := m) (x := tx u y)
    (by simpa) (e.symm ▸ da) (by rw [e]; exact hdiv)
  rw [e, sp_tx] at eq
  let v := Coord.gradUp H O y
  have read : (fun w => reading p m τ o w θ) =
      fun w => p.sign • readL v (A (tx (t w) y)) := by
    funext w
    have c := cyl.inChart_center τ (t w, θ)
    rw [chart_at, chart_pair] at c
    rw [show A (tx (t w) y) = _ from c, reading, Mfd.gradUp, sph.chart, H_eq]
    rfl
  have dt : HasDerivAt t (p.sign * m) u := by
    simpa only [t, mul_one] using ((hasDerivAt_id' u).const_mul (p.sign * m)).const_add (o θ)
  rw [read, sample, sliceJet_smul, map_smul]
  rw [eq]
  have g := ((readL v).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_tx_left da).scomp u dt)).const_smul p.sign
  rw [map_smul, smul_smul, ← mul_assoc,
    show p.sign * p.sign = 1 by cases p <;> norm_num [Pol.sign], one_mul] at g
  exact g

/-! ## Signal potential -/

abbrev locus (x : V 3) := tx (x 0) (sph.param (sph.side θ) (sp x))

theorem locus_cd : ContDiff ℝ 2 (locus θ) :=
  (contDiff_apply ℝ ℝ 0).tx ((sph.contDiff_param _ _).comp contDiff_sp)

theorem locus_center (u : ℝ) : locus θ (tx u (foot θ)) = tx u θ.1 := by
  rw [locus, tx_zero, sp_tx]
  exact congrArg (fun q : sph 2 => tx u q.1) ((stereo θ).left_inv ((sph 2).mem θ))

def sheet (N : V 4 → Mat 3 3) (x : V 3) : Mat 2 2 :=
  (2 / 3 : ℝ) • pull (N (locus θ x)) (E (sph.side θ) (sp x))

variable {N : V 4 → Mat 3 3}

theorem sheet_cd {x : V 3} (h : ContDiffAt ℝ 2 N (locus θ x)) :
    ContDiffAt ℝ 2 (sheet θ N) x := by
  have e := ((E_cd (sph.side θ) 2).comp contDiff_sp).contDiffAt (x := x)
  exact (contDiffAt_const (c := (2 / 3 : ℝ))).smul ((e.matrix_transpose.matrix_mul
    (h.comp x (locus_cd θ).contDiffAt)).matrix_mul e)

theorem sheet_slice (w : ℝ) (y : V 2) :
    sheet θ N (tx w y) = (2 / 3 : ℝ) • patched (N ∘ tx w) (sph.side θ) y := by
  rw [sheet, locus, sp_tx, tx_zero]
  rfl

theorem signal_sheet (x : V 3) :
    ang (cyl.inChart (radiation N) (chart θ) x) = sheet θ (pd 0 N) x := by
  have d : Cd cyl (flat 3) 1 earth :=
    (sph.cd_incl _).comp (cd_snd (sph 2).reg_one)
  let J := jac (flat 3) (flat 3) (earth ∘ (chart θ).symm) x
  have e (i : Fin 2) :
      J *ᵥ Pi.single i.succ 1 = E (sph.side θ) (sp x) *ᵥ Pi.single i 1 := by
    rw [E, sph.frame_jac_stereo_symm]
    unfold J
    rw [earth_chart, jac_flat_mulVec]
    change pd _ _ _ = _
    rw [pd_comp ((sph.contDiff_param _ 1).differentiable (by simp) _) (differentiable_sp x),
      pd_sp, sp_single_succ]
  rw [Mfd.inChart, Mfd.pullback, radiation]
  change ang (pull (_ • pull _ (jac cyl (flat 3) earth _)) _) = _
  rw [smul_pull, ← pull_mul,
    ← jac_comp (M := flat 3) (f := (chart θ).symm) x (d _) (chart_cd θ x), map_smul, sheet]
  congr 1
  ext i j
  have c : cylMap ((chart θ).symm x) = locus θ x := by rw [sym_pair]; rfl
  rw [ang_apply, c, ← bil_single (pull _ J), bil_pull, e, e,
    ← bil_pull, bil_single]

theorem sheet_time {x : V 3} (h : ContDiffAt ℝ 2 N (locus θ x)) :
    pd 0 (sheet θ N) x = ang (cyl.inChart (radiation N) (chart θ) x) := by
  obtain ⟨w, y, rfl⟩ : ∃ w y, x = tx w y := ⟨_, _, (tx_sp x).symm⟩
  have h₁ := hasDerivAt_tx_left ((sheet_cd θ h).differentiableAt (by norm_num))
  rw [locus, tx_zero, sp_tx] at h
  let L : Mat 3 3 →L[ℝ] Mat 2 2 :=
    LinearMap.toContinuousLinearMap {
      toFun := fun A => pull A (E (sph.side θ) y)
      map_add' := fun _ _ => add_pull ..
      map_smul' := fun _ _ => smul_pull .. }
  simp_rw [sheet_slice] at h₁
  rw [signal_sheet, sheet_slice]
  exact h₁.unique ((L.hasFDerivAt.comp_hasDerivAt w
    (hasDerivAt_tx_left (h.differentiableAt (by norm_num)))).const_smul (2 / 3 : ℝ))

def potential (N : V 4 → Mat 3 3) (u : ℝ) : V 2 :=
  let x := tx u (foot θ)
  D (foot θ) (sheet θ N x, fun i => pd i.succ (sheet θ N) x)

theorem potential_d (h : ContDiffAt ℝ 2 N (tx u θ.1)) :
    HasDerivAt (potential θ N)
      (D (foot θ) (sliceJet (cyl.inChart (radiation N) (chart θ)) (tx u (foot θ)))) u := by
  have s : DifferentiableAt ℝ (cyl.inChart (radiation N) (chart θ)) (tx u (foot θ)) := by
    have e := tensorAt_radiation (q := (u, θ)) (k := 1) h _ (cyl.mem _)
    rw [chart_at, chart_pair] at e
    exact e.differentiableAt (by simp)
  rw [← locus_center θ] at h
  have g := sheet_cd θ h
  have e : pd 0 (sheet θ N) =ᶠ[𝓝 (tx u (foot θ))]
      fun x => ang (cyl.inChart (radiation N) (chart θ) x) :=
    (((locus_cd θ).continuous.continuousAt.eventually
      (h.eventually (by decide))).mono fun _ => sheet_time θ)
  refine (D (foot θ)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
    (HasDerivAt.prodMk ?_ (hasDerivAt_pi.mpr (fun i => ?_)))
  · have a := hasDerivAt_tx_left (g.differentiableAt (by norm_num))
    rw [sheet_time θ h] at a
    exact a
  · have a := hasDerivAt_tx_left ((g.pd (m := 1) i.succ (by norm_num)).differentiableAt (by simp))
    rw [pd_comm g, e.pd_eq, pd_clm_comp ang s] at a
    exact a

theorem potential_eq (h : ContDiffAt ℝ 2 N (tx u θ.1)) :
    potential θ N u = (2 / 3 : ℝ) • divergence (N ∘ tx u) θ := by
  rw [divergence_at, ← map_smul, potential]
  apply congrArg (D (foot θ))
  refine Prod.ext (sheet_slice θ ..) (funext fun i => ?_)
  rw [← locus_center θ] at h
  change pd i.succ (sheet θ N) (tx u (foot θ)) = _
  rw [← pd_tx_right ((sheet_cd θ h).differentiableAt (by norm_num)),
    show (fun y => sheet θ N (tx u y)) =
      (2 / 3 : ℝ) • patched (N ∘ tx u) (sph.side θ) from funext (sheet_slice θ u),
    pd_const_smul]
  rfl

/-! ## Source estimates -/

def dOp (y : V 2) := (D y).toContinuousLinearMap

theorem dOp_cd (k : ℕ∞ω) : ContDiff ℝ k dOp := by
  have s (k : ℕ∞ω) : ContDiff ℝ k scale := (sph.contDiff_factor k).pow _
  have c := (s k).inv fun y => (scale_pos y).ne'
  have pd_cd (i) := (s _).pd i (le_refl (k+1))
  have ch (l i j : Fin 2) : ContDiff ℝ k (fun y => Coord.christ H y l i j) := by
    simp_rw [christ_H]
    exact contDiff_const.mul (c.mul
      ((((pd_cd i).mul contDiff_const).add ((pd_cd j).mul contDiff_const)).sub
        ((pd_cd l).mul contDiff_const)))
  refine contDiff_clm_apply_iff.mpr fun z => contDiff_pi.mpr fun j => ?_
  change ContDiff ℝ k (fun y => D y z j)
  simp_rw [D_sum]
  exact ContDiff.sum fun _ _ => c.mul
    (contDiff_const.sub (ContDiff.sum fun _ _ =>
      ((ch ..).mul contDiff_const).add ((ch ..).mul contDiff_const)))

variable {k : ℕ}

abbrev Raster := V 3 → Mat 3 3

theorem jet_test {A : Raster} {x : V 3} (h : ContDiffAt ℝ (k+1) A x) :
    ContDiffAt ℝ k (sliceJet A) x ∧
      jnorm k (sliceJet A) x ≤ ‖ang‖ * jnorm (k+1) A x := by
  have h₀ := h.of_le (self_le_add_right _ _)
  have ha := ang.contDiff.contDiffAt.comp x h₀
  have hb : ContDiffAt ℝ k (fun z (i : Fin 2) => ang (pd i.succ A z)) x :=
    contDiffAt_pi.mpr fun i => ang.contDiff.contDiffAt.comp x (h.pd _ le_rfl)
  refine ⟨ha.prodMk hb, le_of_eq_of_le (jnorm_prodMk ha hb) (max_le ?_ ?_)⟩
  · exact (jnorm_clm_comp ang h₀).trans
      (mul_le_mul_of_nonneg_left (jnorm_mono (by omega)) (norm_nonneg _))
  · exact (jnorm_pi_le_iff hb (mul_nonneg (norm_nonneg _) (jnorm_nonneg ..))).mpr
      fun i => (jnorm_clm_comp ang (h.pd i.succ le_rfl)).trans
        (mul_le_mul_of_nonneg_left (jnorm_pd h _) (norm_nonneg _))

theorem jnorm_slice {F : V 3 → Jet} {y : V 2} (h : ContDiffAt ℝ k F (tx u y)) :
    jnorm k (F ∘ tx u) y ≤ jnorm k F (tx u y) := by
  let L : (V 2 × ℝ) →L[ℝ] V 3 :=
    ((ContinuousLinearEquiv.prodComm ℝ _ _).trans (txCLE 2)).toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z => by
    change ‖tx z.2 z.1‖ ≤ _
    rw [norm_tx, max_comm, one_mul]; exact le_rfl
  change ContDiffAt ℝ k F (L (y, u)) at h
  have hj := jnorm_comp_clm L h
  rw [max_eq_left hL, one_pow, one_mul] at hj
  exact (jnorm_partial_left (h.comp _ L.contDiff.contDiffAt)).trans hj

def source (A : Raster) (y : V 2) (t : ℝ) : V 2 :=
  dOp y (sliceJet A (tx t y))

theorem source_cd {A : Raster} {y : V 2} (h : ContDiffAt ℝ (k+1) A (tx u y)) :
    ContDiffAt ℝ k (Function.uncurry (source A)) (y, u) :=
  ((dOp_cd _).contDiffAt.comp _ contDiffAt_fst).clm_apply
    ((jet_test h).1.comp (f := fun x : V 2 × ℝ => tx x.2 x.1) (y, u) (contDiffAt_snd.tx contDiffAt_fst))

def cost (k : ℕ) (y : V 2) := 2 ^ k * jnorm k dOp y * ‖ang‖
def loss (k : ℕ) := ⨆ φ, cost k (foot φ)

theorem le_loss : cost k (foot θ) ≤ loss k := by
  have c : Continuous (cost k) :=
    (continuous_const.mul (dOp_cd _).continuous_jnorm).mul continuous_const
  refine le_ciSup (f := fun φ => cost k (foot φ)) ?_ θ
  refine ((isCompact_closedBall (0 : ℂ) 1).image (c.comp xy.continuous)).bddAbove.mono ?_
  rintro _ ⟨φ, rfl⟩
  obtain ⟨z, hz, e, _⟩ := hemisphere φ
  exact ⟨z, by simpa using hz, congrArg (cost k) e⟩

theorem source_estimate {A B : Raster} {ε : ℝ}
    (a : ContDiffAt ℝ (k+1) A (tx u (foot θ))) (b : ContDiffAt ℝ (k+1) B (tx u (foot θ)))
    (e : JetClose (k+1) ε A B (tx u (foot θ))) :
    jnorm k (fun y => source A y u - source B y u) (foot θ) ≤ loss k * ε := by
  have he : jnorm (k+1) (A - B) (tx u (foot θ)) ≤ ε := by
    refine jnorm_le_iff.mpr fun i hi => ?_
    have l : (i : ℕ∞ω) ≤ k+1 := by exact_mod_cast hi
    rw [iteratedFDeriv_sub_apply (a.of_le l) (b.of_le l)]
    exact (e i hi).le
  have t : ContDiffAt ℝ k (tx u) (foot θ) := contDiffAt_const.tx contDiffAt_id
  have eq : (fun y => source A y u - source B y u) =ᶠ[𝓝 (foot θ)]
      (fun y => dOp y ((sliceJet (A - B) ∘ tx u) y)) := by
    filter_upwards [t.continuousAt.eventually (a.eventually (by simp)),
      t.continuousAt.eventually (b.eventually (by simp))] with y ay by'
    rw [source, source, ← map_sub]
    apply congrArg (dOp y)
    simp only [Function.comp_apply, sliceJet, Pi.sub_apply,
      pd_sub (ay.differentiableAt (by simp)) (by'.differentiableAt (by simp)), map_sub]
    rfl
  rw [jnorm_congr eq]
  obtain ⟨j, hj⟩ := jet_test (a.sub b)
  refine (jnorm_clm_apply (dOp_cd _).contDiffAt (j.comp _ t)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_loss θ) ((jnorm_nonneg ..).trans he))
  rw [cost, mul_assoc _ ‖ang‖ ε]
  exact mul_le_mul_of_nonneg_left ((jnorm_slice j).trans
    (hj.trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))))
    (mul_nonneg (by positivity) (jnorm_nonneg ..))

/-! ## The source as a covector (for stereo charts even at the seam) -/

abbrev wallSlice (t : ℝ) (φ : sph 2) : cyl := (t, φ)
abbrev onGrid (τ : cyl → Mat 3 3) := cyl.inChart τ (chart θ)

theorem wallSlice_cd (t : ℝ) (r : ℕ∞ω) : Cd (sph 2) cyl r (wallSlice t) :=
  (cd_const (N := line)).prodMk (sph.reg _ _)

theorem wall_grid :
    (sph 2).inChart ((sph 2).pullback cyl (wallSlice u) τ) (stereo θ) =
      ang ∘ onGrid θ τ ∘ tx u := by
  have e : wallSlice u ∘ (stereo θ).symm =
      (chart θ).symm ∘ tx u := by
    funext y
    rw [Function.comp_apply, Function.comp_apply, sym_pair, sp_tx, tx_zero]
  funext y
  have t : ContDiffAt ℝ 1 (tx u) y := contDiffAt_const.tx contDiffAt_id
  rw [Mfd.inChart, ← Mfd.pullback_comp (wallSlice_cd _ _ _) (sph.cd_stereo_symm _ _ _), e,
    Mfd.pullback_comp (chart_cd θ _) (cdAt_flat_iff.mpr t)]
  have d (i : Fin 2) : jac (flat 2) (flat 3) (tx u) y *ᵥ Pi.single i 1 = Pi.single i.succ 1 := by
    rw [jac_flat_mulVec]
    change pd _ (fun y => id (tx u y)) _ = _
    rw [pd_tx_right differentiableAt_id, pd_id]
  ext i j
  rw [← bil_single ((flat 2).pullback (flat 3) (tx u) _ y), Mfd.pullback, bil_pull, d, d, bil_single]
  rfl

theorem grid_cd {φ : sph 2} (hφ : φ ∈ (stereo θ).source)
    {r : ℕ∞ω} (h : cyl.TensorAt r τ (u, φ)) :
    ContDiffAt ℝ r (onGrid θ τ) (tx u (stereo θ φ)) := by
  have g := h (0, θ) ⟨⟨trivial, hφ⟩, trivial⟩
  rwa [chart_at, chart_pair] at g

def current (τ : cyl → Mat 3 3) (u : ℝ) :=
  (sph 2).div sph.round ((sph 2).pullback cyl (wallSlice u) τ)

theorem current_grid [CurvatureAPI] {φ : sph 2} (hφ : φ ∈ (stereo θ).source)
    (h : cyl.TensorAt 1 τ (u, φ)) :
    (jac (flat 2) (sph 2) (stereo θ).symm (stereo θ φ))ᵀ *ᵥ current τ u φ =
      source (onGrid θ τ) (stereo θ φ) u := by
  rw [current, ← (roundMetric φ).div_inChart
    (h.pullback (wallSlice_cd u _ φ)) (sph.isChart _ _) hφ (sph.cd_stereo_symm _ _ _),
    H_eq, wall_grid]
  set y := stereo θ φ
  change D y (jet y _) = D y _
  apply congrArg (D y)
  refine Prod.ext rfl (funext fun i => ?_)
  have d := (grid_cd θ hφ h).differentiableAt (by simp)
  change pd i (_ ∘ _) y = _
  exact (pd_clm_comp ang (d.comp y ((differentiableAt_const _).tx differentiableAt_id))).trans
    (congrArg ang (pd_tx_right d i))

theorem current_eq [CurvatureAPI] (h : cyl.TensorAt 1 τ (u, θ)) :
    current τ u θ = source (onGrid θ τ) (foot θ) u := by
  rw [foot, ← current_grid θ ((sph 2).mem θ) h, jac_chart_symm, Matrix.transpose_one,
    Matrix.one_mulVec]

/-! ## Integrating on one generator and estimating angular jets -/

open _root_.Set MeasureTheory
variable {v ε : ℝ}

structure Increment (k : ℕ) (x : V 2) (u v : ℝ) (d : V 2 → ℝ → V 2)
    (f : V 2 → V 2) : Prop where
  cd : ∀ t ∈ uIcc u v, ContDiffAt ℝ k (Function.uncurry d) (x, t)
  fromPrimitive : ∀ᶠ y in 𝓝 x, ∃ F : ℝ → V 2, f y = F u - F v ∧
    ∀ t ∈ uIcc u v, HasDerivAt F (d y t) t

namespace Increment

variable {x : V 2} {d d' : V 2 → ℝ → V 2} {F G : V 2 → V 2}

theorem sub (hf : Increment k x u v d F) (hg : Increment k x u v d' G) :
    Increment k x u v (d - d') (F - G) := by
  refine ⟨fun t ht => (hf.cd t ht).sub (hg.cd t ht), ?_⟩
  filter_upwards [hf.fromPrimitive, hg.fromPrimitive]
  rintro y ⟨f, fe, fd⟩ ⟨g, ge, gd⟩
  exact ⟨f-g, by rw [Pi.sub_apply, fe, ge, sub_sub_sub_comm]; rfl,
    fun t ht => (fd t ht).sub (gd t ht)⟩

theorem control (h : Increment k x u v d F) :
    ContDiffAt ℝ k F x ∧ ∀ C, (∀ t ∈ uIcc u v, jnorm k (fun y => d y t) x ≤ C) →
      jnorm k F x ≤ C * |u - v| := by
  have ev : ∀ᶠ y in 𝓝 x, ∀ t ∈ uIcc u v, ContDiffAt ℝ k (Function.uncurry d) (y, t) :=
    isCompact_uIcc.eventually_all fun t ht => by
      rw [← nhds_prod_eq]
      exact (h.cd t ht).eventually (by simp)
  have eq : F =ᶠ[𝓝 x] (fun y => ∫ t in v..u, d y t) := by
    filter_upwards [h.fromPrimitive, ev]
    rintro y ⟨f, hf, fd⟩ hc
    rw [uIcc_comm] at hc fd
    exact hf.trans (intervalIntegral.integral_eq_sub_of_hasDerivAt fd
      (ContinuousOn.intervalIntegrable (fun t ht => ((hc t ht).continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt))).symm
  let I (y) := ∫ t in uIcc u v, d y t
  have cases' : F =ᶠ[𝓝 x] I ∨ F =ᶠ[𝓝 x] (-I) := by
    rcases le_total v u with g|g
    · exact .inl (eq.trans (.of_forall fun y => by
        dsimp [I]
        rw [intervalIntegral.integral_of_le g, uIcc_of_ge g, integral_Icc_eq_integral_Ioc]))
    · exact .inr (eq.trans (.of_forall fun y => by
        dsimp [I]
        rw [intervalIntegral.integral_of_ge g, uIcc_of_le g, integral_Icc_eq_integral_Ioc]))
  have c : ContDiffAt ℝ k I x := contDiffAt_setIntegral_compact isCompact_uIcc h.cd (by simp)
  refine ⟨cases'.elim c.congr_of_eventuallyEq c.neg.congr_of_eventuallyEq, fun C hc => ?_⟩
  have n : jnorm k F x = jnorm k I x :=
    cases'.elim jnorm_congr fun e => (jnorm_congr e).trans jnorm_neg
  have m : volume.real (uIcc u v) = |u-v| := by simp [measureReal_def, abs_sub_comm]
  rw [n, ← m]
  exact jnorm_setIntegral_compact isCompact_uIcc h.cd hc

end Increment

abbrev Covector := sph 2 → V 2

def Issued (k : ℕ) (A : cyl → Mat 3 3) (u v : ℝ) (f : Covector) : Prop :=
  ∀ᶠ φ in 𝓝 θ, ∃ F : ℝ → V 2, f φ = F u - F v ∧ ∀ t ∈ uIcc u v,
    cyl.TensorAt (k+1) A (t, φ) ∧
    HasDerivAt F (source (onGrid φ A) (foot φ) t) t

section

variable {θ} {A B : cyl → Mat 3 3} {F G : Covector}

theorem Issued.cd (h : Issued θ k A u v F) (t) (ht : t ∈ uIcc u v) :
    ContDiffAt ℝ (k+1) (onGrid θ A) (tx t (foot θ)) := by
  obtain ⟨_, _, hg⟩ := h.self_of_nhds
  exact grid_cd θ ((sph 2).mem θ) (hg t ht).1

theorem Issued.increment [CurvatureAPI] (h : Issued θ k A u v F) :
    Increment k (foot θ) u v (source (onGrid θ A)) (components θ F) := by
  refine ⟨fun t ht => source_cd (h.cd t ht), ?_⟩
  have c := (stereo θ).continuousAt_symm (stereo_target _ (foot θ))
  rw [ContinuousAt, foot, (stereo θ).left_inv ((sph 2).mem θ)] at c
  filter_upwards [c.eventually h]
  rintro y ⟨f, hf, fd⟩
  let L := (Matrix.mulVecLin
    (jac (flat 2) (sph 2) (stereo θ).symm y)ᵀ).toContinuousLinearMap
  refine ⟨L ∘ f, (congrArg L hf).trans (map_sub ..), fun t ht => ?_⟩
  obtain ⟨ts, d⟩ := fd t ht
  have ts' := ts.of_le (self_le_add_left _ _)
  have e := current_grid θ ((stereo θ).map_target (stereo_target _ y)) ts'
  rw [(stereo θ).right_inv (stereo_target _ y), current_eq _ ts'] at e
  rw [← e]
  exact L.hasFDerivAt.comp_hasDerivAt t d

theorem component_center : components θ F (foot θ) = F θ := by
  rw [components, foot, jac_chart_symm, (stereo θ).left_inv ((sph 2).mem θ),
    Matrix.transpose_one, Matrix.one_mulVec]

theorem Issued.compare [CurvatureAPI]
    (a : Issued θ k A u v F) (b : Issued θ k B u v G)
    (h : ∀ t ∈ uIcc u v, TraceClose (k+1) ε A B (t, θ)) :
    AngularClose k (loss k * ε * |u-v|) F G θ := by
  have j := (a.increment.sub b.increment).control.2 (loss k * ε) fun t ht =>
    source_estimate θ (a.cd t ht) (b.cd t ht)
      (by
        have g := h t ht
        rw [TraceClose, chart_at, chart_pair] at g
        exact g)
  refine ⟨a.increment.control.1, b.increment.control.1, j, ?_⟩
  simpa only [Pi.sub_apply, component_center] using (norm_le_jnorm ..).trans j

end

theorem sample_tensor {k : ℕ∞ω} {q : cyl}
    (h : IsStress k U τ) (ho : Cd (sph 2) line k o) (hq : Tangent.stamp m p o q ∈ U) :
    cyl.TensorAt k (m • τ ∘ Tangent.stamp m p o) q := by
  let s := Tangent.stamp m p o
  have d : Cd cyl cyl k s := cd_stamp ho
  intro i hi
  have hs : s q ∈ (cyl.chart i).source := ⟨⟨trivial, hi.1.2⟩, trivial⟩
  rw [Mfd.inChart_smul, inChart_sample τ s (fun _ => rfl)]
  refine ContDiffAt.const_smul (f := _ ∘ _) m ?_
  refine ContDiffAt.comp _ ?_ ((d _).contDiffAt hi hs)
  rw [inCharts, Function.comp_apply, Function.comp_apply, (cyl.chart i).left_inv hi]
  exact h.tensorAt _ hq i hs

theorem reading_issued
    (h : IsStress (k+1) U τ) (ho : Cd (sph 2) line (k+1) o)
    (hm : ∀ t ∈ uIcc u v, Tangent.stamp m p o (t, θ) ∈ U) :
    Issued θ k (m • τ ∘ Tangent.stamp m p o) u v (reading p m τ o u - reading p m τ o v) := by
  let s := Tangent.stamp m p o
  have d : Cd cyl cyl (k+1) s := cd_stamp ho
  have ev : ∀ᶠ φ in 𝓝 θ, ∀ t ∈ uIcc u v, s (t, φ) ∈ U :=
    isCompact_uIcc.eventually_all fun t ht =>
      ((d (t, θ)).continuousAt.tendsto.comp (tendsto_snd.prodMk_nhds tendsto_fst)).eventually
        (h.isOpen.mem_nhds (hm t ht))
  have hk : (1 : ℕ∞ω) ≤ k+1 := self_le_add_left ..
  have h₁ : IsStress 1 U τ := { h with tensorAt := fun q hq => (h.tensorAt q hq).of_le hk }
  filter_upwards [ev] with φ hf
  exact ⟨fun t => reading p m τ o t φ, rfl, fun t ht =>
    ⟨sample_tensor h ho (hf t ht), ward _ h₁ (ho.of_le hk) (hf t ht)⟩⟩

theorem slice_cd (h : ContDiffAt ℝ 2 N (tx u θ.1)) :
    ContDiffAt ℝ 1 (N ∘ tx u) θ.1 :=
  (h.of_le (by norm_num)).comp _ (contDiffAt_const.tx contDiffAt_id)

theorem coded_issued (hn : ∀ t ∈ uIcc u v, ContDiffAt ℝ (k+2) N (tx t θ.1)) :
    Issued θ k (radiation N) u v (coded (newsChange N u v)) := by
  have ev : ∀ᶠ φ : sph 2 in 𝓝 θ, ∀ t ∈ uIcc u v, ContDiffAt ℝ (k+2) N (tx t φ.1) :=
    isCompact_uIcc.eventually_all fun t ht =>
      ((cd_cylMap (k := 1) (t, θ)).continuousAt.tendsto.comp
        (tendsto_snd.prodMk_nhds tendsto_fst)).eventually ((hn t ht).eventually (by
          exact_mod_cast ENat.natCast_ne_coe_top (k+2)))
  filter_upwards [ev] with φ h
  have c₂ (t) (ht : t ∈ uIcc u v) := (h t ht).of_le (self_le_add_left ..)
  refine ⟨potential φ N, ?_, fun t ht => ⟨tensorAt_radiation ?_, potential_d φ (c₂ t ht)⟩⟩
  · have hu := c₂ u left_mem_uIcc
    have hv := c₂ v right_mem_uIcc
    rw [coded, Pi.smul_apply, show newsChange N u v = N ∘ tx u - N ∘ tx v from rfl,
      divergence_sub φ (slice_cd φ hu) (slice_cd φ hv), smul_sub,
      potential_eq φ hu, potential_eq φ hv]
  · rw [add_assoc]; exact h t ht

theorem estimate [CurvatureAPI] (h : IsStress (k+1) U τ) (ho : Cd (sph 2) line (k+1) o)
    (hn : ∀ t ∈ uIcc u v, ContDiffAt ℝ (k+2) N (tx t θ.1))
    (hc : ∀ t ∈ uIcc u v, Pulse U τ m p o (radiation N) (k+1) ε (t, θ)) :
    AngularClose k (loss k * ε * |u - v|) (reading p m τ o u - reading p m τ o v)
      (coded (newsChange N u v)) θ :=
  (reading_issued θ h ho (fun t ht => (hc t ht).1)).compare (coded_issued θ hn)
    (fun t ht => (hc t ht).2)

/-! ## At occurrences -/

variable {seed : AFSeed} {b : Box}

theorem news_core {k} (c : b.Calibration k) (hk : 2 ≤ k)
    (r : ∀ θ : sph 2, u < b.early ∨ b.Runs u θ.1) :
    STF (b.news ∘ tx u) ∧ ∀ θ : sph 2, ContDiffAt ℝ k b.news (tx u θ.1) := by
  have n (θ : sph 2) : θ.1 ≠ 0 := sph.incl_ne_zero θ
  have d (θ : sph 2) : ContDiffAt ℝ k b.news (tx u θ.1) :=
    (c.regularity (n θ) (r θ)).2
  have s (θ : sph 2) := c.news_stf (n θ) (r θ)
  exact ⟨⟨fun θ => slice_cd θ ((d θ).of_le hk), fun θ => (s θ).2.2, fun θ => (s θ).1,
    fun θ => (s θ).2.1⟩, d⟩

theorem news_window {k} (c : b.WindowCalibration k) (hk : 2 ≤ k) (hu : Full .future b u) :
    STF (b.news ∘ tx u) ∧ ∀ θ : sph 2, ContDiffAt ℝ k b.news (tx u θ.1) := by
  refine news_core c.toCalibration hk fun θ => (lt_or_ge u b.early).imp_right fun g => ?_
  exact (c.runs_iff (sph.incl_ne_zero θ)).mpr ⟨g, le_of_lt (hu θ)⟩

theorem news (h : Results) (hb : Valid seed p b) (hu : Full p b u) :
    STF (b.news ∘ tx u) ∧ ∀ θ : sph 2, ContDiffAt ℝ ∞ b.news (tx u θ.1) := by
  let := h.calibration
  cases p with
  | past =>
    have e := Box.NewsAPI.past_calibration hb.1
    exact news_core e.toCalibration (by decide) fun θ =>
      (lt_or_ge u b.early).imp_right (e.runs (sph.incl_ne_zero θ))
  | future =>
    exact news_window (Box.NewsAPI.window_calibration hb.1) (by decide) hu

theorem provide [CurvatureAPI] : TwoCutAPI where
  unique := unique
  stable := ⟨576, by norm_num, fun hf hg => stable hf hg⟩
  project := project
  ward {U τ p m o u θ} h ho hp := by
    change HasDerivAt _ (current (m • τ ∘ Tangent.stamp m p o) u θ) u
    rw [current_eq θ (sample_tensor h ho hp)]
    exact TwoCut.ward θ h ho hp
  estimate j := ⟨loss j, fun θ => estimate θ⟩
  formula h {seed p b} hb {R O X o} hd hx {u v} hu hv := by
    intro S F
    have stf : STF S := (news h hb hu).1.sub (news h hb hv).1
    suffices sm : ∀ j ε, 0 < ε → ∀ᶠ n in atTop, ∀ θ, AngularClose j ε (F n) (coded S) θ by
      have ok : TendstoUniformly F (coded S) atTop := by
        refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
        filter_upwards [sm 0 (ε/2) (by positivity)] with n hn θ
        rw [dist_comm, dist_eq_norm_sub]
        exact (hn θ).point.trans_lt (half_lt_self hε)
      exact ⟨stf, ok, sm, recover stf ok⟩
    have seg (w) (hw : w ∈ Set.uIcc u v) : Full p b w := by
      cases p with
      | past => exact fun _ => trivial
      | future =>
        intro φ
        exact lt_of_le_of_lt hw.2 (max_lt (hu φ) (hv φ))
    let K : Set cyl := Set.uIcc u v ×ˢ Set.univ
    have mem : b.wave p ∈ seed.experiment.waves := by
      cases p with
      | past => exact Or.inl ⟨b, hb, rfl⟩
      | future => exact Or.inr ⟨b, hb, rfl⟩
    let test : seed.experiment.Test :=
      ⟨_, mem, K, isCompact_uIcc.prod isCompact_univ, fun q hq => seg q.1 hq.1 q.2⟩
    intro j ε hε
    have t : Tendsto (fun k => loss j * tol k * |u - v|) atTop (𝓝 0) := by
      simpa using (tendsto_tol.const_mul (loss j)).mul_const |u - v|
    obtain ⟨k, small, hk⟩ := ((t.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (j+1))).exists
    filter_upwards [hd, hx.sync k, hx.radiation test k] with n hn hf hp θ
    suffices r : AngularClose j (loss j * tol k * |u-v|) (F n) (coded S) θ from
      { r with jets := r.jets.trans small.le, point := r.point.trans small.le }
    have stress : IsStress (j+1) (X n).dom (X n).stress :=
      h.marking.ward hn.toGood (by decide) _ (WithTop.coe_le_coe.mpr le_top)
    refine estimate θ stress ((hf.smooth p).of_le (WithTop.coe_le_coe.mpr le_top))
      (fun w hw => ((news h hb (seg w hw)).2 θ).of_le (WithTop.coe_le_coe.mpr le_top)) ?_
    intro w hw
    have g := (hp (w, θ) ⟨hw, trivial⟩).mono hk le_rfl
    exact ⟨g.1.1, g.2⟩
  moving_estimate h j := by
    refine ⟨loss j, ?_⟩
    intro R k X o Q l past w r u v hone hc hw ho huv S F
    have seg (t) (ht : t ∈ Set.uIcc u v) (θ) :=
      hw.2.2.2.pulse (t, θ) (huv θ ht).1 (huv θ ht).2
    have reg (t) (ht : t ∈ Set.uIcc u v) :=
      news_window hc.toWindowCalibration
        (by exact_mod_cast (show 2 ≤ Q.K + 10 by omega)) (fun θ => (seg t ht θ).1)
    refine ⟨(reg _ Set.left_mem_uIcc).1.sub (reg _ Set.right_mem_uIcc).1, fun θ => ?_⟩
    obtain ⟨n, hn, hh⟩ := hw.1
    have hi : (16 : ℕ∞ω) ≤ n := by exact_mod_cast (show 16 ≤ n by omega)
    have hs : (j : ℕ∞ω)+1+3 ≤ n := by exact_mod_cast (show j+1+3 ≤ n by omega)
    have hk : (j : ℕ∞ω)+2 ≤ ((Q.K + 10 : ℕ) : ℕ∞ω) := by
      exact_mod_cast (show j + 2 ≤ Q.K + 10 by omega)
    exact estimate θ (h.marking.ward hh.full.wall hi _ hs)
      ho (fun t ht => ((reg t ht).2 θ).of_le hk) (fun t ht => (seg t ht θ).2.mono hone le_rfl)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.TwoCut.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TwoCut
