module

import OAI.Analysis.VectorCalculus.RayIntegrals
public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Kernel
public import OAI.Analysis.VectorCalculus.Identities
public import OAI.Analysis.VectorCalculus.IntegrationByParts
import OAI.Analysis.VectorCalculus.DifferentialOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cartan algebra and both homotopy laws

We express the little bit of exterior algebra needed for our homotopy laws
by `Cartan`, a list of identities in one degree, then prove the radial law
(it boils down to FTC on a segment). We also prove the compact law,
again parametrized by `Cartan`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.DifferentialForms

@[expose] public noncomputable section

open Set Filter Metric _root_.MeasureTheory
open scoped ContDiff Topology

namespace SolenoidalCutoff.Bog
open scoped FastNormed FastVector

variable
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {A : Contraction E F} {B : Contraction G E}
  {D : Symbol F E} {W : Symbol E G}
  {k m : ℕ} {a x u : R3} {t : ℝ} {f : R3 → E}

/-- de Rham algebra identities. `k` = degree, `m` = codegree, `D`, `W` the
exterior derivatives (symbols), `A`, `B` the corresponding contractions. -/
structure Cartan (k m : ℕ)
    (D : Symbol F E) (W : Symbol E G)
    (A : Contraction E F) (B : Contraction G E) : Prop where
  total : k + m = 3
  top : m = 0 → B = 0
  anti (i u y) : D i (A u y) + B u (W i y) = u i • y
  diag (y) : ∑ i, D i (A (unitVec i) y) = (k : ℝ) • y

variable (h : Cartan k m D W A B)

include h in
theorem Cartan.dual (y : E) : ∑ i, B (unitVec i) (W i y) = (m : ℝ) • y := by
  apply add_left_cancel (a := (k : ℝ) • y)
  rw [← add_smul, ← Nat.cast_add, h.total, ← h.diag, ← Finset.sum_add_distrib]
  simp [h.anti]
  exact (Nat.cast_smul_eq_nsmul ℝ 3 y).symm

include h in
theorem Cartan.anti_sum :
    ∑ i, D i (A u (partialDeriv i f x)) =
      fderiv ℝ f x u - B u (diffOp W f x) := by
  rw [eq_sub_iff_add_eq, diffOp, map_sum, ← Finset.sum_add_distrib, fderiv_eq_sum_partialDeriv]
  simp_rw [h.anti]

/-! ### Integrated FTC -/

theorem cont_diffOp (hf : ContDiffAt ℝ 1 f x) :
    ContinuousAt (diffOp W f) x := by
  rw [show diffOp W f = _ from funext (diffOp_eq W f)]
  exact (diffCLM W).continuous.continuousAt.comp (hf.continuousAt_fderiv one_ne_zero)

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P} {g : P → R3 → F}

theorem cont_diffOp_joint (hg : JointC 1 s g x) :
    ContinuousOn (fun p => diffOp D (g p) x) s := by
  simp_rw [diffOp_eq]
  exact (diffCLM D).continuous.comp_continuousOn (hg.continuousOn_fderiv le_rfl)

theorem diffOp_integral [CompleteSpace F] [CompleteSpace E]
    [MeasurableSpace P] [OpensMeasurableSpace P] (μ : Measure P) [IsFiniteMeasureOnCompacts μ]
    (hs : IsCompact s) (hg : JointC 1 s g x) :
    diffOp D (fun y => ∫ p in s, g p y ∂μ) x = ∫ p in s, diffOp D (g p) x ∂μ := by
  simp_rw [diffOp_eq]
  rw [(hg.integral_hasFDerivAt μ hs le_rfl).fderiv]
  exact (diffCLM D).integral_comp_comm (hg.integrableOn_fderiv μ hs le_rfl) |>.symm
end

theorem viaFTC [CompleteSpace F] [CompleteSpace E] {g : ℝ → R3 → F} {r H : ℝ → E}
    (hg : JointC 1 unitInterval g x) (hr : ContinuousOn r unitInterval)
    (hH : ∀ t ∈ unitInterval, HasDerivAt H (diffOp D (g t) x + r t) t) :
    diffOp D (fun y => ∫ t in unitInterval, g t y) x + ∫ t in unitInterval, r t = H 1 - H 0 := by
  have hc := cont_diffOp_joint (D := D) hg
  rw [diffOp_integral volume isCompact_Icc hg, ← integral_add
    (hc.integrableOn_compact isCompact_Icc) (hr.integrableOn_compact isCompact_Icc),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by simpa [uIcc_of_le zero_le_one] using hH)
    ((hc.add hr).intervalIntegrable_of_Icc zero_le_one)

/-! ### Radial law -/

theorem joint_ray (hf : C 1 f (segment ℝ a x)) :
    JointC 1 unitInterval (fun t y => f (ray a t y)) x :=
  fun t ht => (hf _ (ray_mem ht)).comp (t, x) (smooth_ray.contDiffAt.of_le (by simp))

theorem joint_rayK {n} (hf : C 1 f (segment ℝ a x)) :
    JointC 1 unitInterval (rayK a (A · ·) n f) x :=
  fun t ht =>
    (contDiffAt_fst.pow n).smul <|
      (A.contDiff.contDiffAt.comp _ (contDiffAt_snd.sub contDiffAt_const)).clm_apply
        (joint_ray hf t ht)

theorem partialDeriv_ray (hf : DifferentiableAt ℝ f (ray a t x)) (i : Fin 3) :
    partialDeriv i (rayK a (A · ·) k f t) x =
      t ^ k • A (unitVec i) (f (ray a t x)) + t ^ (k + 1) • A (x - a)
        (partialDeriv i f (ray a t x)) := by
  have hd : HasFDerivAt (fun y => y - a) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id _).sub_const _
  have hr : HasFDerivAt (ray a t) (t • ContinuousLinearMap.id ℝ _) x :=
    (hd.const_smul t).const_add a
  have hf' : DifferentiableAt ℝ (fun y => f (ray a t y)) x := hf.comp _ hr.differentiableAt
  unfold rayK
  rw [partialDeriv_const_smul, partialDeriv_bil i A hd.differentiableAt hf',
    partialDeriv_eq_of_hasFDerivAt hd,
      partialDeriv_comp i hf hr.differentiableAt,
        partialDeriv_eq_of_hasFDerivAt hr, smul_add, pow_succ]
  simp only [smul_apply, ContinuousLinearMap.id_apply, map_smul]
  rw [smul_smul]
  rfl

theorem Cartan.radial_dt (h : Cartan (k + 1) m D W A B) (hf : DifferentiableAt ℝ f (ray a t x)) :
    HasDerivAt (fun s => s ^ (k + 1) • f (ray a s x))
      (diffOp D (rayK a (A · ·) k f t) x + rayK a (B · ·) (k + 1) (diffOp W f) t x) t := by
  have hr : HasDerivAt (fun s => ray a s x) (x - a) t := by
    exact hasDerivAt_add_smul t a (x - a)
  refine ((hasDerivAt_pow (k + 1) t).smul (hf.hasFDerivAt.comp_hasDerivAt t hr)).congr_deriv ?_
  symm
  rw [rayK, diffOp]
  simp only [partialDeriv_ray hf, map_smul, map_add, Finset.sum_add_distrib,
    ← Finset.smul_sum, h.diag, Function.comp_apply, Nat.add_sub_cancel]
  rw [add_assoc, ← smul_add, h.anti_sum, sub_add_cancel, smul_smul, mul_comm, add_comm]

theorem Cartan.star_law [CompleteSpace E] [CompleteSpace F]
    (h : Cartan (k + 1) m D W A B)
    (hf : C 1 f (segment ℝ a x)) :
    diffOp D (star a (A · ·) k f) x + star a (B · ·) (k + 1) (diffOp W f) x =
    f x := by
  have hc : ContinuousOn (fun t => diffOp W f (ray a t x)) unitInterval :=
    fun t ht => (cont_diffOp (hf _ (ray_mem ht))).comp_continuousWithinAt
      (f := fun t => ray a t x)
      (continuousWithinAt_const.add (continuousWithinAt_id.smul continuousWithinAt_const))
  have hr : ContinuousOn (fun t => rayK a (B · ·) (k + 1) (diffOp W f) t x) unitInterval :=
    (continuousOn_id.pow (k + 1)).smul ((B _).continuous.comp_continuousOn hc)
  rw [star_def, star_def,
    viaFTC (joint_rayK hf) hr (fun t ht =>
      h.radial_dt ((hf _ (ray_mem ht)).differentiableAt one_ne_zero))]
  simp [ray]

/-!
### Compact homotopy law

This is a proof by local calculations: differentiate kernels, integrate by parts,
and use FTC. At no point must we estimate a singular kernel (the compact integral
formula is regular as written). See `Cartan.kernel_dt` for the key identity.
-/
variable
  {R : ℝ} {n : ℕ∞ω}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem smooth_slide {T : P → ℝ} {X U : P → R3} (hn : n ≤ ∞)
    (hf : ContDiff ℝ n f) (hT : ContDiff ℝ n T)
    (hX : ContDiff ℝ n X) (hU : ContDiff ℝ n U) :
    ContDiff ℝ n (fun z => slide a R f (T z) (X z) (U z)) :=
  ((smooth_bump.of_le hn).comp (hX.sub (hT.smul hU))).smul
    (hf.comp (hX.add ((contDiff_const.sub hT).smul hU)))

theorem smooth_kernel {T : P → ℝ} {X U : P → R3} (hn : n ≤ ∞)
    (hf : ContDiff ℝ n f) (hT : ContDiff ℝ n T)
    (hX : ContDiff ℝ n X) (hU : ContDiff ℝ n U) :
    ContDiff ℝ n (fun z => kernel a R (A · ·) k f (T z) (X z) (U z)) :=
  (hT.pow k).neg.smul ((A.contDiff.comp hU).clm_apply (smooth_slide hn hf hT hX hU))

theorem diff_slide_x (hf : ContDiff ℝ 1 f) :
    DifferentiableAt ℝ (fun y => slide a R f t y u) x :=
  (smooth_slide (by simp) hf contDiff_const contDiff_id contDiff_const).differentiable
    one_ne_zero x

theorem C_slide_u (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (slide a R f t x) :=
  smooth_slide (by simp) hf contDiff_const contDiff_const contDiff_id

theorem slide_dt (hf : ContDiff ℝ 1 f) :
    HasDerivAt (fun s => slide a R f s x u)
      (-(fderiv ℝ (fun y => slide a R f t y u) x u)) t := by
  let X (s : ℝ) := x - (s - t) • u
  have he : (fun s => slide a R f s x u) = (fun y => slide a R f t y u) ∘ X := by
    ext s
    simp only [Function.comp_apply, slide, X, sub_smul]
    rw [show x - (s • u - t • u) - t • u = x - s • u by abel,
        show x - (s • u - t • u) + ((1 : ℝ) • u - t • u) = x + ((1 : ℝ) • u - s • u) by abel]
  have ht : X t = x := by simp [X]
  have hd : HasDerivAt X (-u) t := by
    simpa using (((hasDerivAt_id' t).sub_const t).smul_const u).const_sub x
  rw [he, ← map_neg]
  exact HasFDerivAt.comp_hasDerivAt t (by rw [ht]; exact (diff_slide_x hf).hasFDerivAt) hd

theorem slide_partialDeriv (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    t • partialDeriv i (fun y => slide a R f t y u) x + partialDeriv i (slide a R f t x) u =
    slide a R (partialDeriv i f) t x u := by
  have hs := (smooth_bump (a := a) (R := R)).differentiable (by simp)
  have hf' := hf.differentiable one_ne_zero
  have h₁ : DifferentiableAt ℝ (fun y => bogBump a R (y - t • u)) x :=
    (hs _).comp _ (differentiableAt_id.sub_const _)
  have h₂ : DifferentiableAt ℝ (fun y => f (y + (1 - t) • u)) x :=
    (hf' _).comp _ (differentiableAt_id.add_const _)
  have h₃ : DifferentiableAt ℝ (fun v => bogBump a R (x - t • v)) u :=
    (hs _).comp _ ((differentiableAt_id.const_smul t).const_sub _)
  have h₄ : DifferentiableAt ℝ (fun v => f (x + (1 - t) • v)) u :=
    (hf' _).comp _ ((differentiableAt_id.const_smul (1 - t)).const_add _)
  unfold slide
  rw [partialDeriv_smul i h₁ h₂, partialDeriv_smul i h₃ h₄]
  have he (z v : R3) : z - t • v = z + (-t) • v := by rw [neg_smul, sub_eq_add_neg]
  simp_rw [he]
  rw [partialDeriv_comp_add_right, partialDeriv_comp_add_right,
    partialDeriv_comp_smul i (fun y => bogBump a R (x + y)), partialDeriv_comp_add_left,
    partialDeriv_comp_smul i (fun y => f (x + y)), partialDeriv_comp_add_left]

  rw [smul_add, add_add_add_comm,
    smul_eq_mul (-t), ← smul_smul, ← add_smul, add_neg_cancel, zero_smul, zero_add,
    smul_comm _ (1 - t), ← add_smul, add_sub_cancel, one_smul]

theorem slide_op (hf : ContDiff ℝ 1 f) :
    slide a R (diffOp W f) t x u =
    t • diffOp W (fun y => slide a R f t y u) x + diffOp W (slide a R f t x) u := by
  rw [diffOp, diffOp, Finset.smul_sum, ← Finset.sum_add_distrib]
  simp_rw [← map_smul, ← map_add, slide_partialDeriv hf]
  simp_rw [slide, map_smul, diffOp, Finset.smul_sum]

include h in
theorem Cartan.kernel_x (hf : ContDiff ℝ 1 f) :
    diffOp D (fun y => kernel a R (A · ·) m f t y u) x =
    (-(t ^ m)) •
      (fderiv ℝ (fun y => slide a R f t y u) x u -
        B u (diffOp W (fun y => slide a R f t y u) x)) := by
  rw [diffOp, ← h.anti_sum, Finset.smul_sum]
  simp_rw [kernel, partialDeriv_const_smul, partialDeriv_clm _ _ (diff_slide_x hf), map_smul]

def flux (B : Contraction G E) (W : Symbol E G)
    (g : R3 → E) (i : Fin 3) (u : R3) := B u (W i (g u))

def divFlux (B : Contraction G E) (W : Symbol E G)
    (g : R3 → E) (u : R3) := ∑ i, partialDeriv i (flux B W g i) u

include h in
theorem Cartan.divFlux_eq (hf : DifferentiableAt ℝ f u) :
    divFlux B W f u = (m : ℝ) • f u + B u (diffOp W f u) := by
  rw [divFlux, diffOp, map_sum, ← h.dual, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : DifferentiableAt ℝ (fun v => W i (f v)) u :=
    (W i).differentiableAt.comp _ hf
  unfold flux
  rw [partialDeriv_bil i B differentiableAt_fun_id hd, partialDeriv_id, partialDeriv_clm i _ hf]

include h in
theorem Cartan.shift_power (y : G) :
    t ^ (m - 1) • t • B u y = t ^ m • B u y := by
  rcases m with _ | m
  · simp [h.top rfl]
  · rw [pow_succ, smul_smul]; rfl

include h in
/-- The kernel-level identity behind the compact law. With i the contraction,
the kernels are `-t^m i(u) g` with `g` the slid field, `m` the codegree.
Their homotopy sum (`Dₓ K + K W`) equals the t-derivative of `t^m g`
modulo a divergence in `u` (integrating out to zero). -/
theorem Cartan.kernel_dt (hf : ContDiff ℝ 1 f) :
    HasDerivAt (fun s => s ^ m • slide a R f s x u)
      (diffOp D (fun y => kernel a R (A · ·) m f t y u) x +
        kernel a R (B · ·) (m - 1) (diffOp W f) t x u +
        t ^ (m - 1) • divFlux B W (slide a R f t x) u) t := by
  refine ((hasDerivAt_pow m t).smul (slide_dt hf)).congr_deriv ?_
  have hd := C_slide_u (a := a) (R := R) (t := t) (x := x) hf
  rw [h.kernel_x hf, kernel, slide_op hf, map_add, map_smul,
    h.divFlux_eq (hd.differentiable one_ne_zero u)]
  simp only [neg_smul, smul_sub, smul_add, smul_neg]
  rw [h.shift_power, mul_comm, ← smul_smul]
  abel

/-! ### Integrating -/

theorem C_flux (hf : ContDiff ℝ 1 f) (i : Fin 3) :
    ContDiff ℝ 1 (flux B W f i) :=
  B.contDiff.clm_apply ((W i).contDiff.comp hf)

theorem cont_divFlux (hf : ContDiff ℝ 1 f) :
    Continuous (divFlux B W f) :=
  continuous_finsetSum _ fun i _ => (contDiff_partialDeriv
    (C_flux hf i) (m := 0) i (by simp)).continuous

theorem integral_divFlux (hf : ContDiff ℝ 1 f)
    (hs : Function.support f ⊆ domain R) :
    (∫ u in domain R, divFlux B W f u) = 0 := by
  have hc : IsCompact (domain R) := isCompact_closedBall ..
  unfold divFlux
  rw [integral_finsetSum _ (fun i _ =>
    ((contDiff_partialDeriv (C_flux (B := B) (W := W) hf i)
      (m := 0) i (by simp)).continuous.continuousOn.integrableOn_compact
      hc))]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hF : tsupport (flux B W f i) ⊆ domain R := by
    refine closure_minimal (fun u hu => hs (fun he => hu ?_)) hc.isClosed
    rw [flux, he, map_zero, map_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_partialDeriv_zero (C_flux hf i)
      (hc.of_isClosed_subset (isClosed_tsupport _) hF) i
  · intro u hu
    exact image_eq_zero_of_notMem_tsupport
      (fun h => hu (hF (tsupport_partialDeriv_subset i h)))

def pot (a : R3) (R : ℝ) (A : Contraction E F) (k : ℕ)
    (f : R3 → E) (t : ℝ) (x : R3) :=
  ∫ u in domain R, kernel a R (A · ·) k f t x u

theorem smooth_pot (hn : n ≤ ∞) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (Function.uncurry (pot a R A k f)) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    JointC.integral_contDiffAt volume
      (f := fun u (z : ℝ × R3) => kernel a R (A · ·) k f z.1 z.2 u)
      (fun _ _ => (smooth_kernel hn hf contDiff_snd.fst contDiff_snd.snd contDiff_fst).contDiffAt)
      (isCompact_closedBall ..) hn

theorem smooth_zero_op (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 0 (diffOp W f) :=
  contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun _ => cont_diffOp hf.contDiffAt)

def deposit (a : R3) (R : ℝ) (m : ℕ) (f : R3 → E) (x : R3) (t : ℝ) :=
  ∫ u in domain R, t ^ m • slide a R f t x u

include h in
theorem Cartan.deposit_dt [CompleteSpace E] [CompleteSpace F]
    (hR : 0 < R) (hf : ContDiff ℝ 1 f) (hs : Function.support f ⊆ closedBall a R) :
    HasDerivAt (deposit a R m f x)
      (diffOp D (pot a R A m f t) x + pot a R B (m - 1) (diffOp W f) t x) t := by
  have hc : IsCompact (domain R) := isCompact_closedBall ..
  have hg : JointC 1 (domain R) (fun u s => s ^ m • slide a R f s x u) t :=
    fun _ _ => ((contDiff_snd.pow m).smul
      (smooth_slide (by simp) hf contDiff_snd contDiff_const contDiff_fst)).contDiffAt
  refine (hg.integral_hasDerivAt volume hc (fun u _ => h.kernel_dt hf)).congr_deriv ?_
  have hK : JointC 1 (domain R) (fun u y => kernel a R (A · ·) m f t y u) x :=
    fun _ _ =>
      (smooth_kernel (by simp) hf contDiff_const contDiff_snd contDiff_fst).contDiffAt
  have h₁ := (cont_diffOp_joint (D := D) hK).integrableOn_compact (μ := volume) hc
  have h₂ : Continuous (kernel a R (B · ·) (m - 1) (diffOp W f) t x) :=
    (smooth_kernel (by simp) (smooth_zero_op hf) contDiff_const contDiff_const contDiff_id).continuous
  have hd : ContDiff ℝ 1 (slide a R f t x) := C_slide_u hf
  have hs' : Function.support (slide a R f t x) ⊆ domain R := fun _ hu =>
    (slide_support hR hs hu).1
  have h₂' := h₂.continuousOn.integrableOn_compact (μ := volume) hc
  rw [integral_add, integral_add h₁ h₂', integral_smul, integral_divFlux hd hs',
    smul_zero, add_zero, ← diffOp_integral volume hc hK]
  · rfl
  · exact h₁.add h₂'
  · exact (continuous_const.smul (cont_divFlux hd)).continuousOn.integrableOn_compact hc

include h in
theorem Cartan.bog_law [CompleteSpace E] [CompleteSpace F]
    (hR : 0 < R) (hf : ContDiff ℝ 1 f) (hs : Function.support f ⊆ closedBall a R) (x) :
    diffOp D (bog a R (A · ·) m f) x + bog a R (B · ·) (m - 1) (diffOp W f) x =
    f x - (0 : ℝ) ^ m • bogBump a R x • ∫ y, f y := by
  have hg : JointC 1 unitInterval (pot a R A m f) x :=
    fun _ _ => (smooth_pot (by simp) hf).contDiffAt
  have hr : JointC 0 unitInterval (pot a R B (m - 1) (diffOp W f)) x :=
    fun _ _ => (smooth_pot (by simp) (smooth_zero_op hf)).contDiffAt
  rw [bog_def, bog_def]
  refine (viaFTC hg hr.continuousOn (fun t _ => h.deposit_dt hR hf hs)).trans ?_
  rw [deposit, deposit, integral_smul, integral_smul]
  rw [one_pow, one_smul, slide_one hR hs, slide_zero hR hs]

/-! ### Instances -/

section
variable (𝕜 : Type) [RCLike 𝕜]

def dg (i : Fin 3) : 𝕜 →L[ℝ] V 3 𝕜 := (gradCoeff i).restrictScalars ℝ
def dc (i : Fin 3) : V 3 𝕜 →L[ℝ] V 3 𝕜 := (curlCoeff i).restrictScalars ℝ
def dd (i : Fin 3) : V 3 𝕜 →L[ℝ] 𝕜 := (divgCoeff i).restrictScalars ℝ

theorem dg_op : diffOp (dg 𝕜) = grad := grad_op.restrict.eq.symm
theorem dc_op : diffOp (dc 𝕜) = curl := curl_op.restrict.eq.symm
theorem dd_op : diffOp (dd 𝕜) = coordDivergence := coordDivergence_op.restrict.eq.symm

theorem bDot_apply (u y) : (bDot 𝕜).map u y = dot (ofRealVec 𝕜 u) y := rfl
theorem bCross_neg_apply (u y) : (bCross 𝕜).neg.map u y = -cross (ofRealVec 𝕜 u) y := rfl
theorem bVec_apply (u y) : (bVec 𝕜).map u y = y • ofRealVec 𝕜 u := rfl

attribute [local simp] bDot_apply bCross_neg_apply bVec_apply dg dc dd

theorem cartan1 : Cartan 1 2 (dg 𝕜) (dc 𝕜) (bDot 𝕜).map (bCross 𝕜).neg.map where
  total := rfl
  top := by simp
  anti i u y := by simp [cross_cross_right]
  diag y := by simpa using sum_unitVec y

theorem cartan2 : Cartan 2 1 (dc 𝕜) (dd 𝕜) (bCross 𝕜).neg.map (bVec 𝕜).map where
  total := rfl
  top := by simp
  anti i u y := by simp [cross_neg_right, cross_cross_right]
  diag y := by
    simp [cross_neg_right, cross_cross_right, Finset.sum_sub_distrib, sum_unitVec]
    rw [two_smul ℝ]
    abel

theorem cartan3 : Cartan (G := ℝ) 3 0 (dd 𝕜) 0 (bVec 𝕜).map 0 where
  total := rfl
  top _ := rfl
  anti i u y := by simp [RCLike.real_smul_eq_coe_mul, mul_comm]
  diag y := by
    rw [Nat.cast_smul_eq_nsmul]
    simp

end

theorem star_zero : star a ((0 : Contraction E F) · ·) k f x = (0 : F) := by simp [star_def, rayK]

variable {𝕜 : Type} [RCLike 𝕜]

theorem star_d₀ : star a ((bDot 𝕜).map · ·) 0 = starGrad a := rfl
theorem star_d₁ : star a ((bCross 𝕜).neg.map · ·) 1 = starCurl a := rfl
theorem star_d₂ : star a ((bVec 𝕜).map · ·) 2 = starDiv a := rfl

theorem grad_starGrad {f : R3 → V 3 𝕜} (hf : C 1 f (segment ℝ a x)) :
    grad (starGrad a f) x = f x - starCurl a (curl f) x := by
  rw [eq_sub_iff_add_eq]
  have h := (cartan1 𝕜).star_law hf
  rwa [dg_op, dc_op, star_d₀, star_d₁] at h

theorem curl_starCurl {f : R3 → V 3 𝕜} (hf : C 1 f (segment ℝ a x)) :
    curl (starCurl a f) x = f x - starDiv a (coordDivergence f) x := by
  rw [eq_sub_iff_add_eq]
  have h := (cartan2 𝕜).star_law hf
  rwa [dc_op, dd_op, star_d₁, star_d₂] at h

theorem coordDivergence_starDiv {f : R3 → 𝕜} (hf : C 1 f (segment ℝ a x)) :
    coordDivergence (starDiv a f) x = f x := by
  have h := (cartan3 𝕜).star_law hf
  rwa [dd_op, star_zero, add_zero, star_d₂] at h

theorem bog_zero : bog a R ((0 : Contraction E F) · ·) k f x = (0 : F) := by simp [bog_def, kernel]

theorem curl_bogCurl {f : R3 → V 3 𝕜} (hR : 0 < R) (hf : ContDiff ℝ 1 f)
    (hs : Function.support f ⊆ closedBall a R) :
    curl (bogCurl a R f) = f - bogDiv a R (coordDivergence f) := by
  funext x
  rw [Pi.sub_apply, eq_sub_iff_add_eq]
  have h := (cartan2 𝕜).bog_law hR hf hs x
  rwa [dc_op, dd_op, ← bogCurl_eq, ← bogDiv_eq, pow_one, zero_smul, sub_zero] at h

theorem coordDivergence_bogDiv {f : R3 → 𝕜} (hR : 0 < R) (hf : ContDiff ℝ 1 f)
    (hs : Function.support f ⊆ closedBall a R) (x) :
    coordDivergence (bogDiv a R f) x = f x - bogBump a R x • ∫ y, f y := by
  have h := (cartan3 𝕜).bog_law hR hf hs x
  rwa [dd_op, ← bogDiv_eq, bog_zero, add_zero, pow_zero, one_smul] at h

theorem support_bogCurl {f : R3 → V 3 𝕜} (hR : 0 < R)
    (hs : Function.support f ⊆ closedBall a R) :
    Function.support (bogCurl a R f) ⊆ closedBall a R := by
  rw [bogCurl_eq]
  exact support_bog hR hs _ _

theorem support_bogDiv {f : R3 → 𝕜} (hR : 0 < R)
    (hs : Function.support f ⊆ closedBall a R) :
    Function.support (bogDiv a R f) ⊆ closedBall a R := by
  rw [bogDiv_eq]
  exact support_bog hR hs _ _

end SolenoidalCutoff.Bog

end

end OAI.Analysis.DifferentialForms
