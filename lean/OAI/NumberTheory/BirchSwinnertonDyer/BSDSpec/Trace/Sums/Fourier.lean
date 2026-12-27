module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Norm
import Mathlib.Analysis.Fourier.LpSpace

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

variable {f g : ℝ → ℂ}

open Complex (I)
open SchwartzMap FourierTransform

lemma phase_comm (x y : ℝ) : phase x y = phase y x := by unfold phase; ring_nf
lemma norm_phase (x y : ℝ) : ‖phase x y‖ = 1 := by simp [phase, Complex.norm_exp]
lemma phase_add (x y t : ℝ) : phase (x+y) t = phase x t * phase y t := by
  simp [phase, mul_add, add_mul, Complex.exp_add]

lemma int_phase (hf : Integrable f) (t : ℝ) : Integrable (fun x => f x * phase x t) :=
  hf.mono (hf.1.mul (by unfold phase; fun_prop)) (.of_forall fun x => by simp [norm_phase])

lemma hat_le (f : ℝ → ℂ) (t : ℝ) : ‖hat f t‖ ≤ ∫ x, ‖f x‖ := by
  simpa [hat, norm_phase] using
    norm_integral_le_integral_norm (μ := volume) (fun x => f x * phase x t)

lemma hat_sum {ι : Type*} {G : ι → ℝ → ℂ} {s : Finset ι}
    (h : ∀ i ∈ s, Integrable (G i)) :
    hat (fun x => ∑ i ∈ s, G i x) = fun ξ => ∑ i ∈ s, hat (G i) ξ := by
  ext1 ξ
  unfold hat
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i hi => int_phase (h i hi) ξ)]

lemma hat_add (hf : Integrable f) (hg : Integrable g) :
    hat (fun x => f x + g x) = fun ξ => hat f ξ + hat g ξ := by
  ext1 ξ; simp_rw [hat, add_mul]
  exact integral_add (int_phase hf ξ) (int_phase hg ξ)

lemma hat_const_mul (c : ℂ) (f : ℝ → ℂ) (ξ : ℝ) :
    hat (fun x => c * f x) ξ = c * hat f ξ := by
  simp_rw [hat, mul_assoc, integral_const_mul]

lemma hat_flip (hf : Integrable f) (hg : Integrable g) :
    (∫ x, f x * hat g x) = ∫ y, g y * hat f y := by
  simp_rw [hat, ← integral_const_mul]
  rw [integral_integral_swap]
  · refine integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun x => ?_))
    dsimp only
    rw [phase_comm, mul_left_comm]
  · have hi := hf.mul_prod hg
    refine hi.mono ((hf.1.comp_fst).mul ((hg.1.comp_snd).mul (by unfold phase; fun_prop))) ?_
    exact .of_forall fun p => by simp [Function.uncurry, norm_phase]

private lemma hat_fourier (f : ℝ → ℂ) :
    hat f = fun ξ => 𝓕 f (ξ / (2*π)) := by
  ext1 ξ
  rw [hat, fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, phase]
  congr 2
  push_cast
  field_simp

private lemma smooth_fourier (hf : Short f) : ContDiff ℝ ∞ (𝓕 f) := by
  apply contDiff_fourier
  intro n _
  have h := (hf.mul (g := fun x => (x:ℂ)^n) (by fun_prop)).integrable.norm
  simpa [mul_comm] using h

lemma Short.hat_contDiff (hf : Short f) : ContDiff ℝ ∞ (hat f) := by
  rw [hat_fourier]
  exact (smooth_fourier hf).comp (f := fun ξ : ℝ => ξ / (2*π)) (by fun_prop)

lemma Short.hasDerivAt_hat (hf : Short f) (t : ℝ) :
    HasDerivAt (hat f) (hat (fun x => f x * (-I * x)) t) t := by
  have hm : Integrable (fun x => x • f x) := by
    simpa [Complex.real_smul, mul_comm] using
      (hf.mul (g := fun x => x) (by fun_prop)).integrable
  have h := (hasDerivAt_fourier hf.integrable hm _).scomp t
    ((hasDerivAt_id' t).div_const (2*π))
  rw [hat_fourier]
  convert! h using 1
  have he (g : ℝ → ℂ) : 𝓕 g (t / (2*π)) = hat g t := by rw [hat_fourier]
  rw [he]
  rw [Complex.real_smul, ← hat_const_mul]
  congr 1
  ext1 x
  rw [smul_eq_mul]
  push_cast
  field_simp

lemma tsupport_iter (f : ℝ → ℂ) (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact tsupport_deriv_subset.trans ih

lemma iter_short (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (n : ℕ) :
    Short (iteratedDeriv n f) :=
  .of_cont (hf.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top))
    (HasCompactSupport.of_support_subset_isCompact hs
      ((subset_tsupport _).trans (tsupport_iter f n)))

lemma hat_iteratedDeriv (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (n : ℕ) (ξ : ℝ) :
    hat (iteratedDeriv n f) ξ = (I * ξ)^n * hat f ξ := by
  rw [hat_fourier, hat_fourier, fourier_iteratedDeriv hf _ (by simp)]
  · dsimp only
    rw [smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · exact fun i _ => (iter_short hf hs i).integrable

private lemma fourier_ae (hf : Short f) :
    ∀ᵐ t, 𝓕 (hf.mem.toLp f) t = 𝓕 f t := by
  have test (g : 𝓢(ℝ, ℂ)) :
      ∫ x, g x • 𝓕 (hf.mem.toLp f) x = ∫ x, g x • 𝓕 f x := by
    rw [← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq,
      TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    calc
      _ = ∫ x, 𝓕 g x • f x := by
        apply integral_congr_ae
        filter_upwards [hf.mem.coeFn_toLp] with x hx
        rw [hx]
      _ = _ := by
        simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
          continuous_fourierChar (by simp; fun_prop)
          g.integrable hf.integrable
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    (smooth_fourier hf).continuous.locallyIntegrable
  intro g hg hs
  simp_rw [Complex.real_smul]
  have hs' : HasCompactSupport (fun x => (g x:ℂ)) := hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  exact test (hs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg))

private lemma l2_Lp {u : Lp (α := ℝ) ℂ 2 volume} (h : ∀ᵐ t, u t = f t) :
    l2 f = ‖u‖ := by
  rw [Lp.norm_def, toReal_eLpNorm, ← l2_lpNorm (Lp.aestronglyMeasurable u)]
  exact l2_congr (h.mono fun _ hx => congrArg _ hx.symm)

lemma Short.hat_mem (hf : Short f) : MemLp (hat f) 2 volume := by
  have hm : MemLp (𝓕 f) 2 volume := (Lp.memLp _).ae_eq (fourier_ae hf)
  rw [memLp_two_iff_integrable_sq_norm hf.hat_contDiff.continuous.aestronglyMeasurable, hat_fourier]
  exact (l2_integrable hm).comp_div (by positivity)

lemma Short.hat_l2 (hf : Short f) : l2 (hat f) = √(2*π) * l2 f := by
  have he : l2 (𝓕 f) = l2 f := by
    rw [l2_Lp (fourier_ae hf), Lp.norm_fourier_eq, l2_Lp hf.mem.coeFn_toLp]
  rw [← he, hat_fourier]
  unfold l2
  rw [Measure.integral_comp_div (fun t => ‖𝓕 f t‖ ^ 2), abs_of_pos (by positivity),
    smul_eq_mul, sqrt_mul (by positivity)]

lemma Short.hat_l2_le (hf : Short f) : l2 (hat f) ≤ 3 * l2 f := by
  rw [hf.hat_l2]
  apply mul_le_mul_of_nonneg_right _ l2_nonneg
  exact sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_le_four]⟩

private lemma fourier_integrable (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Integrable (𝓕 f) :=
  (𝓕 (hs.toSchwartzMap hf)).integrable

lemma hat_integrable (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    Integrable (hat f) := by
  rw [hat_fourier]
  exact (fourier_integrable hf hs).comp_div (by positivity)

lemma hat_hat (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (x : ℝ) :
    hat (hat f) (-x) = ↑(2*π) * f x := by
  let g := fun t => 𝓕 f t * phase (t * (2*π)) (-x)
  have he : ∫ t, g t = f x := by
    have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hs
    refine Eq.trans ?_ (hi.fourierInv_fourier_eq (fourier_integrable hf hs)
      hf.continuous.continuousAt)
    rw [fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with t
    dsimp only [g]
    rw [smul_eq_mul, mul_comm, phase]
    congr 2
    push_cast
    ring
  calc
    _ = ∫ t, g (t/(2*π)) := by
      rw [hat, hat_fourier]
      simp [g, div_mul_cancel₀ _ (by positivity : 2*π ≠ 0)]
    _ = _ := by
      rw [Measure.integral_comp_div, abs_of_pos (by positivity), he, Complex.real_smul]

lemma l2_add_right (f : ℝ → ℂ) (a : ℝ) :
    l2 (fun x => f (x+a)) = l2 f :=
  congrArg _ (integral_add_right_eq_self (fun x => ‖f x‖^2) a)

lemma Short.add_right (hf : Short f) (a : ℝ) : Short (fun x => f (x+a)) :=
  ⟨hf.compact.comp_homeomorph (Homeomorph.addRight a),
   hf.mem.comp_measurePreserving (measurePreserving_add_right volume a)⟩

lemma hat_add_right (f : ℝ → ℂ) (a ξ : ℝ) :
    hat (fun x => f (x+a)) ξ = phase (-a) ξ * hat f ξ := by
  unfold hat
  rw [← integral_const_mul,
    ← integral_add_right_eq_self (fun x => phase (-a) ξ * (f x * phase x ξ)) a]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_left_comm (phase ..), ← phase_add, show -a + (x+a) = x by abel]

lemma hat_neg (f : ℝ → ℂ) (ξ : ℝ) :
    hat (fun x => f (-x)) ξ = hat f (-ξ) := by
  unfold hat
  rw [← integral_neg_eq_self (fun x => f x * phase x (-ξ))]
  simp [phase]

lemma hat_inverse (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (x : ℝ) :
    hat (fun t => hat f (-t)) x = ↑(2*π) * f x := by
  rw [hat_neg, hat_hat hf hs]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums
