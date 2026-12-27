module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Whorl
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex

/-!
# Polar-angle substitution on the upper half-plane

Use a strip of log-radii and angles. The angular kernel paired
with dK becomes a radial derivative (with the angular multiplier).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate



open Set MeasureTheory
open scoped Real
open Complex (I)

abbrev sky : Set ℂ := {z | 0 < z.im}
abbrev band : Set ℂ := {u | u.im ∈ Ioo 0 π}

def strand (A : Mat ℤ) (u : ℂ) := mz A.adjugate u.exp

lemma open_sky : IsOpen sky := isOpen_lt continuous_const Complex.continuous_im

lemma open_band : IsOpen band := isOpen_Ioo.preimage Complex.continuous_im

variable {A : Mat ℤ} {z u : ℂ}

lemma sky_ne (hz : z ∈ sky) : z ≠ 0 := by
  rintro rfl
  exact lt_irrefl (0:ℝ) hz

lemma band_exp (hu : u ∈ band) : u.exp ∈ sky := by
  change 0 < u.exp.im
  rw [Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2)

lemma sky_log (hz : z ∈ sky) : z.log ∈ band := by
  change z.log.im ∈ Ioo 0 π
  rw [Complex.log_im]
  change 0 < z.im at hz
  refine ⟨(Complex.arg_nonneg_iff.mpr hz.le).lt_of_ne ?_,
    Complex.arg_lt_pi_iff.mpr (.inr hz.ne')⟩
  exact fun he => hz.ne' (Complex.arg_eq_zero_iff.mp he.symm).2

lemma log_band_exp (hu : u ∈ band) : u.exp.log = u :=
  Complex.log_exp (lt_trans (neg_neg_of_pos Real.pi_pos) hu.1) hu.2.le

lemma strand_pos (hA : 0 < A.det) (hu : u ∈ band) :
    0 < (strand A u).im :=
  mz_pos (by rwa [det_adj]) (band_exp hu)


lemma mz_strand (hA : 0 < A.det) (hu : u ∈ band) :
    mz A (strand A u) = u.exp :=
  mz_mz_adj hA (band_exp hu)

lemma bij_strand (hA : 0 < A.det) : BijOn (strand A) band sky := by
  refine ⟨fun _ hu => strand_pos hA hu, ?_, ?_⟩
  · intro u hu v hv e
    rw [← log_band_exp hu, ← log_band_exp hv,
      ← mz_strand hA hu, ← mz_strand hA hv, e]
  · intro z hz
    refine ⟨_, sky_log (mz_pos hA hz), ?_⟩
    rw [strand, Complex.exp_log (sky_ne (mz_pos hA hz)), mz_adj_mz hA hz]

lemma strand_mul (hA : 0 < A.det) (γ : Mob) (hu : u ∈ band) :
    strand (A * γ) u = mz ↑(γ⁻¹) (strand A u) := by
  rw [strand, adjugate_mul_distrib, mz_mul _ _ (band_exp hu)]
  · rfl
  · rwa [det_adj]

def wakeDz (A : Mat ℤ) (u : ℂ) := u.exp * md A (strand A u) ^ 2 / A.det

lemma wakeDz_ne (hA : 0 < A.det) (hu : u ∈ band) :
    wakeDz A u ≠ 0 :=
  div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
    (pow_ne_zero _ (md_ne hA (strand_pos hA hu)))) (by exact_mod_cast hA.ne')


lemma strand_deriv (hA : 0 < A.det) (hu : u ∈ band) :
    HasDerivAt (strand A) (wakeDz A u) u := by
  have d : DifferentiableAt ℂ (strand A) u :=
    ((mz_deriv (A := A.adjugate) (by rwa [det_adj]) (band_exp hu)).comp
      u (Complex.hasDerivAt_exp _)).differentiableAt
  have dz := (mz_deriv hA (strand_pos hA hu)).comp u d.hasDerivAt
  have e := dz.unique ((Complex.hasDerivAt_exp u).congr_of_eventuallyEq <|
    Eventually.mono (open_band.mem_nhds hu) fun _ h => mz_strand hA h)
  convert! d.hasDerivAt using 1
  rw [wakeDz, ← e]
  have h := md_ne hA (strand_pos hA hu)
  have : (A.det : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  field_simp

def rootD (a : ℂ) : ℂ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight a).restrictScalars ℝ

lemma rootD_apply (a v : ℂ) : rootD a v = v * a := rfl

lemma rootD_det (a : ℂ) : (rootD a).det = a.normSq := by
  simp [rootD, ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq]

lemma strand_D (hA : 0 < A.det) (hu : u ∈ band) :
    HasFDerivAt (strand A) (rootD (wakeDz A u)) u :=
  (strand_deriv hA hu).hasFDerivAt.restrictScalars ℝ



def sweep {E : Type*} [SMul ℝ E] (A : Mat ℤ) (f : ℂ → E) (u : ℂ) :=
  (wakeDz A u).normSq • f (strand A u)

lemma sweep_norm (A : Mat ℤ) (f : ℂ → ℂ) (u : ℂ) :
    sweep A (fun z => ‖f z‖) u = ‖sweep A f u‖ := by
  rw [sweep,sweep,norm_smul,Real.norm_of_nonneg (Complex.normSq_nonneg _)]
  rfl

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integral_sweep (hA : 0 < A.det) (f : ℂ → E) :
    ∫ u in band, sweep A f u = ∫ z in sky, f z := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume open_band.measurableSet
    (fun u hu => (strand_D hA hu).hasFDerivWithinAt) (bij_strand hA).injOn f
  rw [(bij_strand hA).image_eq] at h
  unfold sweep
  simpa only [rootD_det,abs_of_nonneg (Complex.normSq_nonneg _)] using h.symm

lemma integrableOn_sweep (hA : 0 < A.det) (f : ℂ → E) :
    IntegrableOn (sweep A f) band ↔ IntegrableOn f sky := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume open_band.measurableSet
    (fun u hu => (strand_D hA hu).hasFDerivWithinAt) (bij_strand hA).injOn f
  rw [(bij_strand hA).image_eq] at h
  unfold sweep
  simpa only [rootD_det,abs_of_nonneg (Complex.normSq_nonneg _)] using h.symm

end

/-! ## Kernel conversion -/


lemma reed_strand (hA : 0 < A.det) (hu : u ∈ band) :
    reed (strand A u) (A 0) = u.exp * reed (strand A u) (A 1) := by
  have h : vz (A 0) (strand A u) / vz (A 1) (strand A u) = u.exp :=
    mz_strand hA hu
  have d : vz (A 1) (strand A u) ≠ 0 := md_ne hA (strand_pos hA hu)
  rw [reed,reed, (div_eq_iff d).mp h, mul_div_assoc]

lemma bead_exp (u : ℂ) : bead u.exp = Complex.exp (u.im * I) := by
  conv_lhs => rw [← Complex.re_add_im u, Complex.exp_add, bead_mul, ← Complex.ofReal_exp]
  rw [bead_pos (Real.exp_pos _), one_mul, bead_unit (by simp)]

lemma bead_strand (hA : 0 < A.det) (hu : u ∈ band) :
    bead (reed (strand A u) (A 0)) / bead (reed (strand A u) (A 1)) =
      Complex.exp (u.im * I) := by
  have d := md_ne hA (strand_pos hA hu)
  have e : reed (strand A u) (A 1) ≠ 0 :=
    div_ne_zero d (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (strand_pos hA hu)).ne')
  rw [reed_strand hA hu, bead_mul, mul_div_cancel_right₀ _ (bead_ne e), bead_exp]


lemma sin_strand (hA : 0 < A.det) (hu : u ∈ band) :
    Real.sin u.im * ‖reed (strand A u) (A 0) * reed (strand A u) (A 1)‖ = A.det := by
  let z := strand A u
  have hz : 0 < z.im := strand_pos hA hu
  have d := md_ne hA hz
  rw [reed_strand hA hu, mul_assoc, norm_mul, Complex.norm_exp, ← mul_assoc,
    mul_comm (Real.sin _), ← Complex.exp_im, ← mz_strand hA hu, mz_im]
  change (A.det * z.im / (md A z).normSq) *
    ‖(md A z / Real.sqrt z.im) * (md A z / Real.sqrt z.im)‖ = _
  rw [norm_mul,← sq, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt hz.le, Complex.normSq_eq_norm_sq]
  have : ‖md A z‖ ≠ 0 := norm_ne_zero_iff.mpr d
  field_simp

lemma prod_strand (hA : 0 < A.det) (hu : u ∈ band) :
    reed (strand A u) (A 0) * reed (strand A u) (A 1) * (strand A u).im =
      wakeDz A u * A.det := by
  let z := strand A u
  have hz : 0 < z.im := strand_pos hA hu
  rw [reed_strand hA hu, wakeDz, div_mul_cancel₀ _ (by exact_mod_cast hA.ne'),
    mul_assoc u.exp, ← sq, mul_assoc]
  congr 1
  change (md A z / Real.sqrt z.im)^2 * z.im = _
  rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt hz.le,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz.ne')]


lemma pennon_strand (n : ℕ) (s t : ℂ) (hA : 0 < A.det) (hu : u ∈ band) :
    (wakeDz A u).normSq • pennon n s (strand A u) t (A 0) (A 1) =
      -((A.det:ℂ)^(-s)) * gobo n s u.im * (prism n (wakeDz A u) * t) := by
  rw [pennon, vane_gobo n t (strand_pos hA hu) (bead_strand hA hu)
    (by exact_mod_cast hA) (sin_strand hA hu), Complex.ofReal_intCast]
  rw [prod_strand hA hu, Complex.ofReal_intCast]

/-! ## The test differential -/

/-- Radial (log-radius) derivative in the coordinates for A. -/
def run (K : ℂ → ℂ) (A : Mat ℤ) (u : ℂ) := fderiv ℝ K (strand A u) (wakeDz A u)

lemma run_eq {K : ℂ → ℂ} (hA : 0 < A.det) (hu : u ∈ band)
    (hK : DifferentiableAt ℝ K (strand A u)) :
    run K A u = fderiv ℝ (K ∘ strand A) u 1 := by
  rw [(hK.hasFDerivAt.comp u (strand_D hA hu)).fderiv,
    ContinuousLinearMap.comp_apply, rootD_apply, one_mul]
  rfl

lemma run_deriv {K : ℂ → ℂ} (hA : 0 < A.det)
    (hK : ∀ z ∈ sky, DifferentiableAt ℝ K z)
    (x : ℝ) {θ : ℝ} (hh : θ ∈ Ioo 0 π) :
    HasDerivAt (fun x : ℝ => K (strand A (x + θ*I))) (run K A (x + θ*I)) x := by
  have hu : (x:ℂ) + θ*I ∈ band := by simpa [band]
  have ds := (strand_D hA hu).comp_hasDerivAt x
    ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).add_const (θ*I))

  simpa only [run,Complex.ofRealCLM_apply, Complex.ofReal_one,
    rootD_apply,one_mul,Function.comp_def] using
    (hK _ (strand_pos hA hu)).hasFDerivAt.comp_hasDerivAt x ds

/-- Radial compatibility if the differential is invariant. -/
lemma run_mul {K L : ℂ → ℂ} (hA : 0 < A.det)
    (hL : ∀ z ∈ sky, DifferentiableAt ℝ L z)
    (γ : Mob) (hu : u ∈ band)
    (he : ∀ z ∈ sky, fderiv ℝ (L ∘ mz ↑(γ⁻¹)) z = fderiv ℝ K z) :
    run L (A * γ) u = run K A u := by
  have hA' : 0 < (A*γ).det := by simpa
  have hz := strand_pos hA hu
  have hb := (hL _ (mz_pos (det_pos γ⁻¹) hz)).comp _
    ((mz_deriv (det_pos γ⁻¹) hz).differentiableAt.restrictScalars ℝ)
  have h : (L ∘ strand (A * γ)) =ᶠ[𝓝 u] ((L ∘ mz ↑(γ⁻¹)) ∘ strand A) :=
    Eventually.mono (open_band.mem_nhds hu) fun _ hx => congrArg L (strand_mul hA γ hx)
  rw [run_eq hA' hu (hL _ (strand_pos hA' hu)), h.fderiv_eq,
    ← run_eq hA hu hb, run, he _ hz, run]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
