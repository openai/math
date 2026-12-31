module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyPeterCompactIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.S3.CommonEmptyPeterFourier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU

/-!
# Sine propagation on the three-sphere

The explicit polar integral (weighted mean over a distance sphere)
is central. On spin n/2 coefficients its factor therefore comes
from the character, giving exactly the sine multiplier. For twice
differentiable data verify the wave equation by testing on each
degree; avoid series convergence issues using compactness and the
polar formula.

Provides `S3.Peter`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.S3

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open MeasureTheory Set Filter
open Matrix hiding mul_inv_rev
open scoped Real ContDiff Topology ComplexConjugate Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local instance] topGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Polar identities -/

theorem int_rotate (f : S2 → E) (q : S3) :
    ∫ u, f (S2.rotate q u) ∂prob2 = ∫ u, f u ∂prob2 := by
  have h : Function.LeftInverse (S2.rotate q⁻¹) (S2.rotate q) :=
    fun u => by rw [← S2.rotate_mul, inv_mul_cancel, S2.rotate_one]
  exact (S2.prob_mp_rotate q).integral_comp
    ((S2.cd_rotate (k := 0) q).continuous.measurableEmbedding h.injective) _

theorem int_neg₂ (f : S2 → E) :
    ∫ u, f (-u) ∂prob2 = ∫ u, f u ∂prob2 := by
  have hm : MeasurePreserving Neg.neg area2 area2 :=
    sph.mp_orthogonal (-LinearMap.id) (fun x => by
      change rad (-x) = _
      rw [rad, neg_dotProduct, dotProduct_neg, neg_neg]; rfl) (fun _ => rfl)
  have h : Function.LeftInverse (fun u : S2 => -u) Neg.neg :=
    fun u => Subtype.ext (neg_neg u.1)
  have hc : Continuous (fun u : S2 => -u) :=
    continuous_subtype_val.neg.subtype_mk _
  exact (show MeasurePreserving Neg.neg prob2 prob2 from hm.smul_measure _).integral_comp
    (hc.measurableEmbedding h.injective) _

theorem polar_flip (t : ℝ) (u : S2) : polar (-t) (-u) = polar t u := by
  rw [polar_exp, polar_exp]
  change exp ((-t) • -u.1) = _
  rw [neg_smul_neg]

theorem polar_conjugate (q : S3) (t : ℝ) (u : S2) :
    polar t (S2.rotate q u) * q = q * polar t u := by
  rw [← eq_mul_inv_iff_mul_eq]
  apply Subtype.ext
  change _ = adj q _
  rw [val_polar, val_polar, adj_packQ, mulVec_smul]
  rfl

theorem polar_opposite (t : ℝ) (u : S2) : polar (t+π) u = -polar t u := by
  apply Subtype.ext
  change _ = -(polar t u).1
  rw [val_polar, val_polar, Real.sin_add_pi, Real.cos_add_pi, neg_smul]
  simpa using packQ_smul (Real.sin t • u.1) (-1) (Real.cos t)

theorem continuous_polar_of {X : Type*} [TopologicalSpace X] {a : X → ℝ} {u : X → S2}
    (ha : Continuous a) (hu : Continuous u) : Continuous (fun x => polar (a x) (u x)) := by
  simp_rw [polar_exp]
  exact (cd_exp (k := 0)).continuous.comp (ha.smul (continuous_subtype_val.comp hu))

theorem sine_left (f : S3 → E) (t : ℝ) (q : S3) :
    sine t f q = Real.sin t • ∫ u, f (polar t u * q) ∂prob2 := by
  rw [sine, ← int_neg₂]
  congr 1
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  rw [polar_flip]

theorem sine_right (f : S3 → E) (t : ℝ) (q : S3) :
    sine t f q = Real.sin t • ∫ u, f (q * polar t u) ∂prob2 := by
  rw [sine_left, ← int_rotate _ q]
  congr 1
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  rw [polar_conjugate]

theorem sine_zero (f : S3 → E) : sine 0 f = 0 := by
  ext; rw [sine, Real.sin_zero, zero_smul]; rfl

theorem sine_pi (f : S3 → E) (t : ℝ) (q : S3) :
    sine (t+π) f q = -sine t f (-q) := by
  rw [sine_left, sine_left, Real.sin_add_pi, neg_smul]
  congr 2
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  rw [polar_opposite, antipode_mul, mul_antipode]

variable {f : S3 → E}

theorem slopeSine_zero [CompleteSpace E] (hf : Continuous f) : slopeSine 0 f = f := by
  ext q
  suffices HasDerivAt (fun t => sine t f q) (f q) 0 from this.deriv
  let g t := ∫ u, f (polar (-t) u * q) ∂prob2
  have hc : Continuous g := by
    unfold g
    rw [← Measure.restrict_univ (μ := prob2)]
    exact continuous_parametric_integral_of_continuous (f := fun t u => f (polar (-t) u * q)) (hf.comp
      ((continuous_polar_of continuous_fst.neg continuous_snd).mul continuous_const)) isCompact_univ
  have h0 : g 0 = f q := by
    unfold g
    simp only [polar_exp, neg_zero, zero_smul, exp_zero]
    rw [integral_const, one_mul, probReal_univ, one_smul]
  have h := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)).smul
    (hc.continuousAt.continuousWithinAt (x := 0))
  rw [Real.cos_zero, one_smul, h0] at h
  refine hasDerivAt_iff_tendsto_slope.mpr (h.congr (fun t => ?_))
  rw [slope_def_module, slope_def_module, sine_zero, Pi.zero_apply, sub_zero,
    Real.sin_zero, sub_zero, smul_eq_mul, mul_smul, sub_zero]
  rfl

private theorem polar_pair {f g : S3 → ℂ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    ∫ q, (∫ u, f (polar t u * q) ∂prob2) * g q ∂prob3 =
      ∫ u, ∫ q, f (polar t u * q) * g q ∂prob3 ∂prob2 := by
  let a q u := f (polar t u * q) * g q
  have hc : Continuous (Function.uncurry a) :=
    (hf.comp ((continuous_polar_of continuous_const continuous_snd).mul continuous_fst)).mul
      (hg.comp continuous_fst)
  exact (integral_congr_ae (.of_forall fun _ => (integral_mul_const ..).symm)).trans
    (integral_integral_swap (ci hc))

theorem sine_adjoint {f g : S3 → ℂ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    ∫ q, sine t f q * g q ∂area3 = ∫ q, f q * sine t g q ∂area3 := by
  conv_rhs => enter [2, q]; rw [mul_comm, sine_left]
  rw [int_area, int_area]
  congr 1
  simp only [sine, smul_mul_assoc, integral_smul]
  rw [polar_pair hf hg, polar_pair hg hf]
  congr 1
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  rw [← int_left (polar t u)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  dsimp only
  have : polar (-t) u = (polar t u)⁻¹ := by rw [polar_exp, polar_exp, neg_smul, exp_neg]
  rw [this, inv_mul_cancel_left, mul_comm]

/-! ## Harmonic multiplier -/

theorem project_integral {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → S3 → E} (hf : Continuous (Function.uncurry f)) (n p) :
    project n (fun q => ∫ x, f x q ∂μ) p = ∫ x, project n (f x) p ∂μ := by
  let a x q := kernel n p q • f x q
  have hc : Continuous (Function.uncurry a) :=
    ((continuous_kernel n p).comp continuous_snd).smul hf
  rw [project]
  exact (integral_congr_ae (.of_forall fun _ => (integral_smul ..).symm)).trans
    (integral_integral_swap (ci hc)).symm

theorem project_sine (hf : Continuous f) (t : ℝ) (n : ℕ) :
    project n (sine t f) = sine t (project n f) := by
  let g u q := f (polar (-t) u * q)
  have hg : Continuous (Function.uncurry g) :=
    hf.comp ((continuous_polar_of continuous_const continuous_fst).mul continuous_snd)
  change project n (Real.sin t • (fun q => ∫ u, g u q ∂prob2)) = _
  rw [project_smul]
  ext p
  rw [Pi.smul_apply, project_integral hg, sine]
  exact congrArg _ (integral_congr_ae (.of_forall fun u => congrFun (project_left n _ f) p))

theorem mean_spin (n : ℕ) (t : ℝ) :
    ∫ u, spin n (polar t u) ∂prob2 =
      ((character n (axial t) : ℂ)/(n+1)) • (1 : CM (n+1)) := by
  have hc : Continuous (fun u => spin n (polar t u)) :=
    (continuous_spin n).comp (continuous_polar_of continuous_const continuous_id')
  have hi (q) :
      (∫ u, spin n (polar t u) ∂prob2) * spin n q =
        spin n q * (∫ u, spin n (polar t u) ∂prob2) := by
    rw [int_mul hc, mul_int hc, ← int_rotate _ q]
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    rw [← spin_mul, polar_conjugate, spin_mul]
  obtain h := Spin.intertwiner_scalar hi
  have he (u) : (spin n (polar t u)).trace = (character n (axial t) : ℂ) := by
    rw [← ofReal_character, character_polar]
  rw [h, trace_int hc, integral_congr_ae (.of_forall he), integral_const, probReal_univ, one_smul]

theorem sine_spin (n : ℕ) (t : ℝ) (p : S3) :
    sine t (spin n) p = (Real.sin ((n+1)*t)/(n+1)) • spin n p := by
  have hc : Continuous (fun u => spin n (polar t u)) :=
    (continuous_spin n).comp (continuous_polar_of continuous_const continuous_id')
  rw [sine_left, integral_congr_ae (.of_forall fun u => spin_mul n (polar t u) p),
    ← int_mul hc, mean_spin, smul_mul, Matrix.one_mul]
  rw [← character_sin_axial, mul_div_assoc, mul_smul, ← Complex.coe_smul
    (x := character n (axial t) / (n+1))]
  simp

theorem sine_clm [CompleteSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (hf : Continuous f) (L : E →L[ℝ] F) (t p) :
    sine t (fun q => L (f q)) p = L (sine t f p) := by
  have hc : Continuous (fun u => f (polar (-t) u * p)) :=
    hf.comp ((continuous_polar_of continuous_const continuous_id').mul continuous_const)
  rw [sine, sine, L.integral_comp_comm (ci hc), map_smul]

theorem HasDegree.sine_eq [CompleteSpace E] {n} (hf : HasDegree n f) (t) :
    sine t f = (Real.sin ((n+1)*t)/(n+1)) • f := by
  obtain ⟨L,rfl⟩ := hf.exists_clm
  ext p
  rw [sine_clm (continuous_spin n), sine_spin, map_smul]; rfl

theorem sine_project [CompleteSpace E] (hf : Continuous f) (t n) :
    project n (sine t f) = (Real.sin ((n+1)*t)/(n+1)) • project n f := by
  rw [project_sine hf, (project_deg (ci hf) n).sine_eq]

/-! ## Parameter smoothness -/

variable {n : ℕ} {M : Mfd n} {k : ℕ∞ω}

private theorem cd_binary (B : S3 → S3 → S3) (h : Cd (S3 ×ᵐ S3) S3 k (fun z => B z.1 z.2))
    {p q : M → S3} (hp : Cd M S3 k p) (hq : Cd M S3 k q) :
    Cd M S3 k (fun x => B (p x) (q x)) :=
  h.comp (hp.prodMk hq)

theorem cd_mul' {p q : M → S3} (hp : Cd M S3 k p) (hq : Cd M S3 k q) :
    Cd M S3 k (fun x => p x * q x) :=
  cd_binary (· * ·) cd_mul hp hq

theorem cm_sine_eval (hk : k ≤ ∞) (hm : Reg M k)
    {f : M × S3 → E} (hf : Cm (M ×ᵐ S3) k f)
    {s : M → ℝ} (hs : Cm M k s) {p : M → S3} (hp : Cd M S3 k p) :
    Cm M k (fun x => sine (s x) (fun q => f (x,q)) (p x)) := by
  let g x u := f (x,polar (-s x) u * p x)
  have h : Cd (M ×ᵐ S2) S3 k (fun z => polar (-s z.1) z.2) :=
    fun z => cdAt_polar ((hs.comp (cd_fst hm)).neg z) (cd_snd S2.reg z)
  have hg : Cm (M ×ᵐ S2) k (Function.uncurry g) :=
    hf.comp ((cd_fst hm).prodMk (cd_mul' h (hp.comp (cd_fst hm))))
  have hi : Cm M k (fun x => ∫ u, g x u ∂prob2) := by
    rw [← Measure.restrict_univ (μ := prob2)]
    exact fun _ => cmAt_setIntegral_compact hk isCompact_univ (fun _ _ => hg _)
  exact (hs.postcomp Real.contDiff_sin).smul hi

theorem cm_sine (hk : k ≤ ∞) (hf : Cm S3 k f) :
    Cm ESU k (fun x => sine x.1 f x.2) :=
  cm_sine_eval hk ESU.reg (hf.comp (cd_snd reg)) (cd_fst reg_line).cm (cd_snd reg)

private theorem cm_slice {a : ESU → E} (h : Cm ESU k a) (t : ℝ) :
    Cm S3 k (fun q => a (t,q)) :=
  h.comp (cd_const.prodMk reg)

theorem cm_sine_fixed (hk : k ≤ ∞) (hf : Cm S3 k f) (t) : Cm S3 k (sine t f) :=
  cm_slice (cm_sine hk hf) t

theorem cm_sine_param (hk : k ≤ ∞) (hm : Reg M k)
    {f : M × S3 → E} (hf : Cm (M ×ᵐ S3) k f) :
    Cm (M ×ᵐ ESU) k (fun x => sine x.2.1 (fun q => f (x.1,q)) x.2.2) :=
  cm_sine_eval hk (hm.prod ESU.reg)
    (hf.comp ((cd_fst (hm.prod ESU.reg)).fst.prodMk (cd_snd reg)))
    (cd_snd ESU.reg).fst.cm (cd_snd ESU.reg).snd

theorem hasDerivAt_sine_param {f f' : ℝ → S3 → E}
    (hf : ∀ t, Continuous (f t)) (h' : Continuous (Function.uncurry f'))
    (hd : ∀ t q, HasDerivAt (fun s => f s q) (f' t q) t) (s p t) :
    HasDerivAt (fun r => sine s (f r) p) (sine s (f' t) p) t := by
  have hc : Continuous (fun u => polar (-s) u * p) :=
    (continuous_polar_of continuous_const continuous_id').mul continuous_const
  unfold sine
  exact (deriv_int (g := fun r u => f r (polar (-s) u * p))
    (g' := fun r u => f' r (polar (-s) u * p)) (μ := prob2)
    (fun r => (hf r).comp hc)
    (h'.comp (continuous_fst.prodMk (hc.comp continuous_snd)))
    (fun _ _ => hd _ _) t).const_smul _

theorem sine_mul_left (f : S3 → E) (p q : S3) (s) :
    sine s (fun r => f (p*r)) q = sine s f (p*q) := by
  rw [sine_right, sine_right]
  congr 1
  exact integral_congr_ae (.of_forall fun _ => congrArg f (mul_assoc ..).symm)

theorem Qderiv_sine (hf : Cm S3 1 f) (i s) :
    Qderiv i (sine s f) = sine s (Qderiv i f) := by
  let a (t : ℝ) := exp (t • Pi.single i 1)
  have ca : Continuous a :=
    (cd_exp (k := 0)).continuous.comp (continuous_id'.smul continuous_const)
  ext q
  have h := hasDerivAt_sine_param
    (f := fun t r => f (a t*r)) (f' := fun t r => Qderiv i f (a t*r))
    (fun _ => hf.continuous.comp (continuous_const.mul continuous_id'))
    ((continuous_Qderiv hf i).comp ((ca.comp continuous_fst).mul continuous_snd))
    (fun _ _ => hasDerivAt_Qflow (hf _)) s q 0
  simp only [sine_mul_left, a, zero_smul, exp_zero, one_mul] at h
  exact (hasDerivAt_Qflow_zero (cm_sine_fixed (by simp) hf s q) i).unique h

theorem Ederiv_sine {f : ESU → E} (hf : Cm ESU 1 f) (i s t p) :
    Ederiv i (fun x => sine s (fun q => f (x.1,q)) x.2) (t,p) =
      sine s (fun q => Ederiv i f (t,q)) p := by
  have hc (r) : Cm S3 1 (fun q => f (r,q)) := hf.comp (cd_const.prodMk reg)
  have hg : Cm ESU 1 (fun x => sine s (fun q => f (x.1,q)) x.2) :=
    cm_sine_eval (by simp) ESU.reg
      (hf.comp ((cd_fst ESU.reg).fst.prodMk (cd_snd reg))) cm_const (cd_snd reg)
  refine Fin.cases ?_ (fun j => ?_) i
  · have hd : Continuous (Ederiv 0 f) :=
      (hf.frD (r := 0) ESU.isDFrame 0 (by simp)).continuous
    exact (hasDerivAt_Ederiv (hg (t,p))).unique (hasDerivAt_sine_param
      (f' := fun r q => Ederiv 0 f (r,q)) (fun r => (hc r).continuous) hd
      (fun r q => hasDerivAt_Ederiv (hf (r,q))) s p t)
  · rw [Ederiv_space (hg _)]
    dsimp only
    rw [Qderiv_sine (hc t), funext (fun q => Ederiv_space (hf (t,q)) j)]

theorem slopeSine_eq (hf : Cm S3 1 f) (t p) :
    slopeSine t f p = Ederiv 0 (fun x => sine x.1 f x.2) (t,p) :=
  (hasDerivAt_Ederiv (cm_sine (by simp) hf (t,p))).deriv

theorem cm_slopeSine {r} (hk : k ≤ ∞) (hr : r+1 ≤ k) (hf : Cm S3 k f) :
    Cm ESU r (fun x => slopeSine x.1 f x.2) := by
  have hf1 := hf.of_le ((le_add_self (b := r) (a := 1)).trans hr)
  simp_rw [slopeSine_eq hf1]
  exact (cm_sine hk hf).frD ESU.isDFrame 0 hr

theorem hasDerivAt_sine (hf : Cm S3 1 f) (t p) :
    HasDerivAt (fun s => sine s f p) (slopeSine t f p) t := by
  rw [slopeSine_eq hf]
  exact hasDerivAt_Ederiv (cm_sine (by simp) hf (t,p))

/-! ## Wave equation -/

variable [CompleteSpace E]

theorem slopeSine_project (hf : Cm S3 1 f) (t n) :
    project n (slopeSine t f) = (Real.cos ((n+1)*t)) • project n f := by
  ext p
  have h := deriv_project (fun t => (cm_sine_fixed (by simp) hf t).continuous)
    (f' := fun t => slopeSine t f)
    (cm_slopeSine (r := 0) (by simp) (by simp) hf).continuous (hasDerivAt_sine hf) n p t
  simp_rw [sine_project hf.continuous] at h
  rw [Pi.smul_apply]
  refine h.unique ?_
  have hs := (((hasDerivAt_id' t).const_mul (n+1:ℝ)).sin.div_const (n+1:ℝ)).smul_const
    (project n f p)
  rw [mul_one, mul_div_cancel_right₀ _ (by positivity)] at hs
  exact hs

omit [CompleteSpace E] in
theorem continuous_lap (hf : Cm S3 2 f) : Continuous (lap f) :=
  Finset.sum_induction _ _ (fun _ _ => Continuous.add) continuous_zero
    (fun i _ => continuous_Qderiv (hf.frD isDFrame i le_rfl) i)

theorem wave (hf : Cm S3 2 f) (t p) :
    HasDerivAt (fun s => slopeSine s f p) (lap (sine t f) p - sine t f p) t := by
  let g (x : ESU) := slopeSine x.1 f x.2
  have hg : Cm ESU 1 g := cm_slopeSine (by decide) le_rfl hf
  have hc s : Continuous (slopeSine s f) :=
    (cm_slice hg s).continuous
  have hd : Cm ESU 0 (Ederiv 0 g) := hg.frD ESU.isDFrame 0 (by simp)
  suffices e : (fun q => Ederiv 0 g (t,q)) = lap (sine t f) - sine t f from
    (hasDerivAt_Ederiv (hg (t,p))).congr_deriv (congrFun e p)
  have h := cm_sine_fixed (by decide) hf t
  refine project_ext (cm_slice hd t).continuous
    ((continuous_lap h).sub h.continuous) fun n => ?_
  rw [project_sub (ci (continuous_lap h)) (ci h.continuous),
    project_eigen h, sine_project hf.continuous]
  ext q
  have hw := deriv_project hc (f' := fun s q => Ederiv 0 g (s,q)) hd.continuous
    (fun s q => hasDerivAt_Ederiv (hg (s,q))) n q t
  simp_rw [slopeSine_project (hf.of_le (by decide))] at hw
  refine hw.unique ((((hasDerivAt_id' t).const_mul (n+1:ℝ)).cos.smul_const
    (project n f q)).congr_deriv ?_)
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_smul, ← sub_smul]
  congr 1
  field_simp
  ring

theorem providesPeterOn (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] : PeterOn G where
  project_deg := fun h => project_deg (ci h)
  project_of_deg := HasDegree.project_of_deg
  project_eigen := project_eigen
  complete := complete
  deg_iff := deg_iff
  smooth := fun h => h.cm
  Qderiv_project := Qderiv_project
  project_left := fun _ n p => project_left n p _
  project_right := fun _ n p => project_right n p _
  project_inv := fun _ n => project_inv n _
  parity := HasDegree.parity
  through_iff := through_iff
  smooth_through := Through.cm
  smul_const := Through.smul_const
  add := Through.add
  smul := Through.smul
  approx_tendsto := approx_tendsto
  smooth_approx := fun h => smooth_approx (ci h)
  rapid := rapid
  hasSum := hasSum
  sine_right := fun _ => sine_right _
  sine_left := fun _ => sine_left _
  sine_zero := sine_zero
  slopeSine_zero := slopeSine_zero
  sine_pi := sine_pi
  cm_sine := fun hk _ => cm_sine hk
  cm_sine_param := fun hk _ _ hm _ => cm_sine_param hk (hm.of_le hk)
  Qderiv_sine := Qderiv_sine
  hasDerivAt_sine := hasDerivAt_sine
  wave := wave
  Ederiv_sine := Ederiv_sine
  sine_project := sine_project

theorem providesPeter : Peter where
  forTarget := providesPeterOn
  cm_spin := cm_spin
  Qderiv_spin := Qderiv_spin
  project_eq_synth := fun h => project_eq_synth (ci h)
  spin_deg := spin_deg
  hat_synth := hat_synth
  synth_deg := synth_deg
  kernel_symm := kernel_symm
  kernel_deg := kernel_deg
  kernel_cont := kernel_cont
  kernel_bound := kernel_bound
  rotate_through x i := (rotate_deg x i).through
  z_deg := z_deg
  interpolate := interpolate
  approx_through := approx_through
  approx_pos := approx_pos
  integral_approx := integral_approx
  sine_adjoint := sine_adjoint

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.S3.providesPeter

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.S3
