module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevDefs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Scalar Fourier analysis for periodic functions

We transfer the Fourier theory on `UnitAddTorus (Fin 3)` to continuous
periodic functions on `ℝ³` and our volume convention (integrate on the
closed unit cube). We also give the interaction with translation and
differentiation.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

noncomputable section
open MeasureTheory

local notation "X" => Fin 3 → ℝ
open Filter
open scoped Topology ContDiff ComplexConjugate

/-! ## Modes -/

theorem norm_mode (n : Freq) (x : X) : ‖mode n x‖ = 1 := by
  simp [mode, Complex.norm_exp]

open UnitAddTorus
local notation "Torus" => UnitAddTorus (Fin 3)

/-- Quotient projection. -/
private def proj (x : X) : Torus := fun i => ↑(x i)

private theorem proj_add (x y : X) : proj (x + y) = proj x + proj y :=
  funext fun _ => AddCircle.coe_add _ _ _

private theorem proj_int (k : Freq) : proj (fun i => k i) = 0 := by
  funext i
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨k i, by simp⟩

private theorem mFourier_proj (n : Freq) (x : X) :
    mFourier n (proj x) = mode n x := by
  change ∏ i, fourier (n i) (x i : UnitAddCircle) = _
  rw [mode, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_coe_apply]
  congr 1
  push_cast [freqVal]
  ring

theorem mode_add (n k : Freq) (x : X) : mode (n + k) x = mode n x * mode k x := by
  simp only [← mFourier_proj, mFourier_add]

theorem mode_neg (n : Freq) (x : X) : mode (-n) x = conj (mode n x) := by
  simp only [← mFourier_proj, mFourier_neg]

theorem mode_zero (x : X) : mode 0 x = 1 := by
  rw [← mFourier_proj, mFourier_zero]
  rfl

theorem mode_add_right (n : Freq) (x y : X) : mode n (x + y) = mode n x * mode n y := by
  simp only [mode, Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.ofReal_add,
    Complex.exp_add]

theorem isPeriodic_mode (n : Freq) : IsPeriodic (mode n) := by
  intro x k
  rw [← mFourier_proj, proj_add, proj_int, add_zero, mFourier_proj]

private def phase (n : Freq) : X →L[ℝ] ℂ :=
  Complex.I • Complex.ofRealCLM.comp (∑ i, freqVal n i • ContinuousLinearMap.proj i)

private theorem phase_apply (n : Freq) (x : X) :
    phase n x = Complex.I * ↑(∑ i, freqVal n i * x i : ℝ) := by
  simp only [phase, smul_apply, ContinuousLinearMap.comp_apply, sum_apply]
  rfl

private theorem mode_eq (n : Freq) : mode n = fun x => Complex.exp (phase n x) := by
  funext x
  rw [phase_apply]
  rfl

theorem contDiff_mode (n : Freq) : ContDiff ℝ ∞ (mode n) := by
  rw [mode_eq]
  exact (phase n).contDiff.cexp

theorem continuous_mode (n : Freq) : Continuous (mode n) :=
  (contDiff_mode n).continuous

theorem fderiv_mode (n : Freq) (x : X) (i : Fin 3) :
    fderiv ℝ (mode n) x (Pi.single i 1) =
      (Complex.I * freqVal n i) * mode n x := by
  rw [mode_eq, (phase n).hasFDerivAt.cexp.fderiv, smul_apply,
    smul_eq_mul, mul_comm]
  congr 1
  rw [phase_apply]
  simp [Pi.single_apply]

/-! ## Linearity -/

private theorem integrable_mode_mul {f : X → ℝ} (hf : Continuous f) (n : Freq) :
    Integrable (fun x => mode n x * (f x : ℂ)) vol :=
  integrable_vol ((continuous_mode n).mul (Complex.continuous_ofReal.comp hf))

theorem coeff_zero (n : Freq) : coeff (fun _ => 0) n = 0 := by
  simp [coeff]

theorem coeff_add {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (n : Freq) :
    coeff (fun x => f x + g x) n = coeff f n + coeff g n := by
  simp only [coeff, Complex.ofReal_add, mul_add]
  exact integral_add (integrable_mode_mul hf _) (integrable_mode_mul hg _)

theorem coeff_sub {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (n : Freq) :
    coeff (fun x => f x - g x) n = coeff f n - coeff g n := by
  simp only [coeff, Complex.ofReal_sub, mul_sub]
  exact integral_sub (integrable_mode_mul hf _) (integrable_mode_mul hg _)

theorem coeff_mul (r : ℝ) (f : X → ℝ) (n : Freq) :
    coeff (fun x => r * f x) n = r * coeff f n := by
  simp_rw [coeff, Complex.ofReal_mul, mul_left_comm _ (r : ℂ)]
  rw [integral_const_mul]

theorem coeff_neg_freq (f : X → ℝ) (n : Freq) :
    coeff f (-n) = conj (coeff f n) := by
  simp only [coeff, ← integral_conj, map_mul, ← mode_neg, Complex.conj_ofReal]

/-! ## Transfer from the quotient torus -/

section Transfer

private theorem quotient_proj : Topology.IsQuotientMap proj := by
  let p : Fin 3 → ℝ → UnitAddCircle := fun _ x => ↑x
  have h : ∀ i, Function.Surjective (p i) := fun _ => QuotientAddGroup.mk_surjective
  change Topology.IsQuotientMap (Pi.map p)
  refine IsOpenMap.isQuotientMap ?_ ?_ (Function.Surjective.piMap h)
  · exact IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe) (Eventually.of_forall h)
  · exact continuous_pi fun i => (AddCircle.continuous_mk' _).comp (continuous_apply i)

private theorem exists_lift {E : Type*} {f : X → E} (hp : IsPeriodic f) :
    ∃ g : Torus → E, ∀ x, g (proj x) = f x := by
  choose y hy using quotient_proj.surjective
  refine ⟨fun t => f (y t), fun x => ?_⟩
  have hh (i) : ∃ n : ℤ, (n : ℝ) = y (proj x) i - x i := by
    have h : (↑(y (proj x) i - x i) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact congrFun (hy (proj x)) i
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff _).mp h
  choose n hn using hh
  have h : y (proj x) = x + fun i => (n i : ℝ) := by
    funext i
    simp only [Pi.add_apply, hn, add_sub_cancel]
  exact (congrArg f h).trans (hp x n)

-- Use the measure in `UnitAddTorus.integral_preimage`.

private local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

private local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem integral_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus → E) :
    ∫ t, f t = ∫ x, f (proj x) ∂vol := by
  have hs : {x : X | ∀ i, x i ∈ Set.Ioc 0 1} =
      Set.univ.pi fun i : Fin 3 => Set.Ioc 0 1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  have hm : volume.restrict (Set.univ.pi fun _ => Set.Ioc 0 1) = vol :=
    Measure.restrict_congr_set (Measure.univ_pi_Ioc_ae_eq_Icc
      (μ := fun _ => volume) (f := (0 : X)) (g := 1))
  rw [integral_preimage f 0]
  simp only [Pi.zero_apply, zero_add, hs, hm]
  rfl

theorem IsPeriodic.integral_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} (hp : IsPeriodic f) (v : X) :
    ∫ x, f (x + v) ∂vol = ∫ x, f x ∂vol := by
  obtain ⟨g, hg⟩ := exists_lift hp
  have h := integral_add_right_eq_self (μ := volume) g (proj v)
  rw [integral_proj, integral_proj g] at h
  simpa only [← proj_add, hg] using h

theorem coeff_translate {f : X → ℝ} (hp : IsPeriodic f) (v : X) (n : Freq) :
    coeff (fun x => f (x + v)) n = mode n v * coeff f n := by
  have h : IsPeriodic (fun x => mode (-n) x * (f x : ℂ)) :=
    ((isPeriodic_mode _).prodMk hp).comp fun p => p.1 * (p.2 : ℂ)
  rw [coeff, coeff, ← h.integral_translate v, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mode_add_right, ← mul_assoc, mul_left_comm (mode n v), ← mode_add,
    add_neg_cancel, mode_zero, mul_one]

theorem integral_mode (n : Freq) :
    ∫ x, mode n x ∂vol = if n = 0 then 1 else 0 := by
  have h := orthonormal_iff_ite.mp orthonormal_mFourier 0 n
  simp only [mFourierLp, MeasureTheory.ContinuousMap.inner_toLp] at h
  rw [integral_proj] at h
  simpa only [mFourier_proj, mode_zero, map_one, mul_one, eq_comm (a := (0 : Freq))] using h

theorem coeff_const (r : ℝ) (n : Freq) :
    coeff (fun _ => r) n = if n = 0 then (r : ℂ) else 0 := by
  simp only [coeff, integral_mul_const, integral_mode, neg_eq_zero, ite_mul, one_mul, zero_mul]

/-! ## Parseval and inversion -/

private theorem lift_coeff {f : X → ℝ} (hp : IsPeriodic f) (hc : Continuous f) :
    ∃ g : C(Torus, ℂ), (∀ x, g (proj x) = f x) ∧ mFourierCoeff g = coeff f := by
  obtain ⟨g, hg⟩ := exists_lift (hp.comp Complex.ofReal)
  have hg' : g ∘ proj = Complex.ofReal ∘ f := funext hg
  have hgc : Continuous g := by
    apply quotient_proj.continuous_iff.mpr
    rw [hg']
    exact Complex.continuous_ofReal.comp hc
  refine ⟨⟨g, hgc⟩, hg, ?_⟩
  funext n
  simp only [ContinuousMap.coe_mk, mFourierCoeff, coeff]
  rw [integral_proj]
  simp only [mFourier_proj, smul_eq_mul, hg]

private theorem hasSum_pair (f g : C(Torus, ℂ)) :
    HasSum (fun n => conj (mFourierCoeff f n) * mFourierCoeff g n)
      (∫ t, conj (f t) * g t) := by
  have h := hasSum_prod_mFourierCoeff (f.toLp 2 volume ℂ) (g.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at h
  rw [integral_congr_ae (g := fun t => conj (f t) * g t) ?_] at h
  · exact h
  · filter_upwards [f.coeFn_toLp volume (p := 2) (𝕜 := ℂ),
      g.coeFn_toLp volume (p := 2) (𝕜 := ℂ)] with t ht ht'
    rw [ht, ht']

/-- Bilinear Parseval identity. -/
theorem hasSum_coeff_mul {f g : X → ℝ}
    (fp : IsPeriodic f) (fc : Continuous f) (gp : IsPeriodic g) (gc : Continuous g) :
    HasSum (fun n => (conj (coeff f n) * coeff g n).re)
      (∫ x, f x * g x ∂vol) := by
  obtain ⟨F, hF, hF'⟩ := lift_coeff fp fc
  obtain ⟨G, hG, hG'⟩ := lift_coeff gp gc
  have h := hasSum_pair F G
  rw [hF', hG', integral_proj] at h
  simp only [hF, hG, Complex.conj_ofReal, ← Complex.ofReal_mul, integral_complex_ofReal] at h
  exact Complex.hasSum_re h

theorem hasSum_coeff_sq {f : X → ℝ} (fp : IsPeriodic f) (fc : Continuous f) :
    HasSum (fun n => ‖coeff f n‖ ^ 2) (∫ x, (f x) ^ 2 ∂vol) := by
  have h := hasSum_coeff_mul fp fc fp fc
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h
  simpa only [sq] using h

theorem hasSum_coeff {f : X → ℝ} (fp : IsPeriodic f) (fc : Continuous f)
    (hs : Summable (coeff f)) (x : X) :
    HasSum (fun n => coeff f n * mode n x) ↑(f x) := by
  obtain ⟨F, hF, hF'⟩ := lift_coeff fp fc
  rw [← hF'] at hs
  simpa only [hF', hF, smul_eq_mul, mFourier_proj] using
    hasSum_mFourier_series_apply_of_summable hs (proj x)

end Transfer

theorem eq_of_coeff_eq {f g : X → ℝ}
    (fp : IsPeriodic f) (fc : Continuous f) (gp : IsPeriodic g) (gc : Continuous g)
    (h : ∀ n, coeff f n = coeff g n) : f = g := by
  have hz (n) : coeff (fun x => f x - g x) n = 0 := by
    rw [coeff_sub fc gc, h n, sub_self]
  funext x
  have hs := hasSum_coeff (fp.sub gp) (fc.sub gc)
    (summable_zero.congr fun n => (hz n).symm) x
  simp only [hz, zero_mul] at hs
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp (hs.unique hasSum_zero))

section Vector
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : X → E}

theorem eq_of_coeff_eq_clm
    (fp : IsPeriodic f) (fc : Continuous f) (gp : IsPeriodic g) (gc : Continuous g)
    (h : ∀ (L : E →L[ℝ] ℝ) (n : Freq),
      coeff (fun x => L (f x)) n = coeff (fun x => L (g x)) n) : f = g := by
  funext x
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun L => ?_
  exact congrFun (eq_of_coeff_eq (fp.comp L) (L.continuous.comp fc)
    (gp.comp L) (L.continuous.comp gc) (h L)) x

/-! ## Differentiation -/

theorem IsPeriodic.fderiv (hp : IsPeriodic f) :
    IsPeriodic (fderiv ℝ f) := by
  intro x n
  rw [← fderiv_comp_add_right]
  simp only [hp _ n]

/-- Differentiate translation invariance under the integral. -/
theorem integral_fderiv [CompleteSpace E] (hp : IsPeriodic f) (hc : ContDiff ℝ 1 f) (v : X) :
    ∫ x, fderiv ℝ f x v ∂vol = 0 := by
  have hd := hc.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := isCompact_cube.exists_bound_of_continuousOn hd.continuousOn
  have hb (x) : ‖fderiv ℝ f x‖ ≤ C := by
    obtain ⟨y, hy, h⟩ := hp.fderiv.exists_mem_cube x
    rw [← h]
    exact hC y hy
  have h : HasFDerivAt (fun a => ∫ x, f (x + a) ∂vol) (∫ x, fderiv ℝ f (x + 0) ∂vol) 0 := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun a x => fderiv ℝ f (x + a)) univ_mem ?_ ?_ ?_
      (Eventually.of_forall fun _ _ _ => hb _) (integrable_const C) ?_
    · exact Eventually.of_forall fun a =>
        (hc.continuous.comp (continuous_id.add_const a)).aestronglyMeasurable
    · simpa only [add_zero] using integrable_vol hc.continuous
    · simpa only [add_zero] using (integrable_vol hd).aestronglyMeasurable
    · exact Eventually.of_forall fun x a _ =>
        (hasFDerivAt_comp_add_left x).mpr ((hc.differentiable one_ne_zero) _).hasFDerivAt
  simp only [hp.integral_translate, add_zero] at h
  rw [← ContinuousLinearMap.integral_apply (integrable_vol hd), ← h.fderiv,
    fderiv_fun_const]
  rfl

end Vector

/-- Integration by parts, applied to a Fourier mode. -/
theorem coeff_fderiv {f : X → ℝ} (hp : IsPeriodic f) (hc : ContDiff ℝ 1 f)
    (i : Fin 3) (n : Freq) :
    coeff (fun x => fderiv ℝ f x (Pi.single i 1)) n =
      (Complex.I * freqVal n i) * coeff f n := by
  have hm : ContDiff ℝ 1 (mode (-n)) := (contDiff_mode _).of_le (by simp)
  have hper : IsPeriodic (fun x => mode (-n) x * Complex.ofReal (f x)) :=
    ((isPeriodic_mode _).prodMk hp).comp fun p => p.1 * (p.2 : ℂ)
  have h := integral_fderiv hper (hm.mul (Complex.ofRealCLM.contDiff.comp hc))
    (Pi.single i 1)
  have hd (x) :
      fderiv ℝ (fun x => mode (-n) x * Complex.ofReal (f x)) x (Pi.single i 1) =
        mode (-n) x * Complex.ofReal (fderiv ℝ f x (Pi.single i 1)) -
          (Complex.I * freqVal n i) * (mode (-n) x * Complex.ofReal (f x)) := by
    have h1 : HasFDerivAt (fun x => Complex.ofReal (f x))
        (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hc.differentiable one_ne_zero x).hasFDerivAt
    rw [((hm.differentiable one_ne_zero x).hasFDerivAt.fun_mul h1).fderiv,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      fderiv_mode, freqVal_neg, Complex.ofReal_neg]
    ring
  simp only [hd] at h
  rw [integral_sub, integral_const_mul] at h
  · exact sub_eq_zero.mp h
  · exact integrable_mode_mul
      ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const) _
  · exact (integrable_mode_mul hc.continuous _).const_mul _

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
