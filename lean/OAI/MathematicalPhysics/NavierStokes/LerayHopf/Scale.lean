module

public import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Common
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace


open OAI.Analysis.Fourier.WeightedSobolev OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set _root_.MeasureTheory Filter
open scoped RealInnerProductSpace Topology ContDiff

namespace LerayHopf
open scoped FastNormed FastVector FastLp FastSob

/-! ## Dilation -/

open HartleySpace (dilate)
variable {s : ℝ} {k : ℕ}

public lemma rescale_def (a s : ℝ) {k : ℕ} (f : Sobolev k R3) :
    SobolevSolution.rescale a s 0 f = a • HartleySpace.dilate s f := by
  have h : HartleySpace.translate 0 f = f := HartleySpace.ext_ae
    (by simpa using HartleySpace.translate_ae 0 f)
  rw [SobolevSolution.rescale, smul_apply, ContinuousLinearMap.comp_apply, h]

public lemma toH0_dilate (hs : 0 < s) (v : Sobolev k R3) :
    toH0 (HartleySpace.dilate s v) = HartleySpace.dilate s (toH0 v) := by
  have h := Weight.polynomial_mono (Nat.zero_le k)
  exact ((v.hasHart.dilate hs).toWeight h).eq ((v.hasHart.toWeight h).dilate hs) fun _ => rfl

-- Choose Hartley-transform representatives for the next multiplier calculations.
lemma scale_inv (hs : 0 < s) (v : Sobolev k R3) :
    HartleySpace.dilate s⁻¹ (HartleySpace.dilate s v) = v := by
  obtain ⟨g, hg⟩ : ∃ g, v.HasHartleyTransform g := ⟨_, v.hasHart⟩
  refine ((hg.dilate hs).dilate (inv_pos.mpr hs)).eq hg fun ξ => ?_
  rw [inv_pow, inv_inv, inv_inv, inv_smul_smul₀ hs.ne', smul_inv_smul₀ (by positivity)]

lemma pd_scale {l : ℕ} (h : (Weight.polynomial l).up 1 ≤ Weight.polynomial k) (hs : 0 < s)
    (i : Fin 3) (v : Sobolev k R3) :
    HartleySpace.partialDeriv (.polynomial l) i (HartleySpace.dilate s v) =
      s • HartleySpace.dilate s (HartleySpace.partialDeriv (.polynomial l) i v) := by
  obtain ⟨g, hg⟩ : ∃ g, v.HasHartleyTransform g := ⟨_, v.hasHart⟩
  refine ((hg.dilate hs).partialDeriv h i).eq (((hg.partialDeriv h i).dilate hs).smul s) fun ξ => ?_
  rw [smul_neg, PiLp.smul_apply, smul_eq_mul]
  simp only [smul_smul]
  congr 1
  field_simp

lemma lap_scale (hs : 0 < s) (φ : H3) :
    HartleySpace.coordLaplacian (.polynomial 0) (HartleySpace.dilate s φ) =
      s ^ 2 • HartleySpace.dilate s (HartleySpace.coordLaplacian (.polynomial 0) φ) := by
  have h : (Weight.polynomial 0).up 2 ≤ Weight.polynomial 3 :=
    Weight.polynomial_mono (show 2 ≤ 3 by decide)
  obtain ⟨g, hg⟩ : ∃ g, φ.HasHartleyTransform g := ⟨_, φ.hasHart⟩
  refine ((hg.dilate hs).coordLaplacian h).eq (((hg.coordLaplacian h).dilate hs).smul _) fun ξ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  simp only [smul_smul]
  congr 1
  field_simp

lemma sol_scale (hs : 0 < s) {v : Sobolev k R3} (hv : Solenoidal v) :
    Solenoidal (HartleySpace.dilate s v) := by
  rw [HartleySpace.solenoidal_iff] at *
  rw [HartleySpace.leray_dilate hs, hv]

lemma jacobian (hs : 0 < s) (f : R3 → ℝ) :
    ∫ x, f (s • x) = (s ^ 3)⁻¹ * ∫ x, f x := by
  exact HartleySpace.Scale.integral_scale hs f

lemma inner_scale (hs : 0 < s) (u v : H0) :
    ⟪HartleySpace.dilate s u, HartleySpace.dilate s v⟫ = (s ^ 3)⁻¹ * ⟪u, v⟫ := by
  rw [inner_eq_integral, inner_eq_integral, ← jacobian hs]
  refine integral_congr_ae ?_
  filter_upwards [HartleySpace.dilate_ae hs u,
    HartleySpace.dilate_ae hs v] with x hx hy using congrArg₂ _ hx hy

lemma norm_sq_scale (hs : 0 < s) (u : H0) :
    ‖HartleySpace.dilate s u‖ ^ 2 = (s ^ 3)⁻¹ * ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_scale hs, real_inner_self_eq_norm_sq]

lemma gradSq_scale (hs : 0 < s) (v : H1) :
    gradSq (HartleySpace.dilate s v) = gradSq v / s := by
  unfold gradSq
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_scale (l := 0) (k := 1) le_rfl hs, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
    mul_pow, norm_sq_scale hs]
  field_simp

/-! Scaling commutes with trying to lift H⁰ to H¹; thus the dissipation scales
everywhere (not just where we have a lift). -/

lemma lift_scale (hs : 0 < s) {a : ℝ} (ha : 0 < a) (u : H0) :
    liftH1 (a • HartleySpace.dilate s u) = a • HartleySpace.dilate s (liftH1 u) := by
  by_cases h : ∃ v : H1, toH0 v = u
  · obtain ⟨v, rfl⟩ := h
    rw [liftH1_toH0, ← toH0_dilate hs, ← map_smul, liftH1_toH0]
  · have h' : ¬ ∃ v : H1, toH0 v = a • HartleySpace.dilate s u := by
      rintro ⟨v, hv⟩
      exact h ⟨HartleySpace.dilate s⁻¹ (a⁻¹ • v), by rw [toH0_dilate (inv_pos.mpr hs), map_smul,
        hv, inv_smul_smul₀ ha.ne', scale_inv hs]⟩
    unfold liftH1 HartleySpace.realizing
    rw [dite_eq_right h, dite_eq_right h', map_zero, smul_zero]

lemma diss_scale (hs : 0 < s) {a : ℝ} (ha : 0 < a) (u : H0) :
    diss (a • HartleySpace.dilate s u) = (a ^ 2 / s) * diss u := by
  rw [diss, diss, lift_scale hs ha, ← gradNorm_sq, gradNorm_smul, abs_of_pos ha,
    mul_pow, gradNorm_sq, gradSq_scale hs, ← mul_div_assoc, div_mul_eq_mul_div]

lemma test_deriv (hs : 0 < s) (i : Fin 3) (φ : H3) (x) :
    partialDeriv i (HartleySpace.dilate s φ) x = s • partialDeriv i φ (s • x) := by
  have h : (Weight.polynomial 2).up 1 ≤ Weight.polynomial 3 := le_rfl
  have c (u : H3) : ContDiff ℝ 1 u := HartleySpace.contDiff (k := 1) (by decide) u
  rw [← HartleySpace.partialDeriv_apply h i
    (c _), ← HartleySpace.partialDeriv_apply h i (c φ), pd_scale h hs,
    HartleySpace.smul_apply le_rfl, HartleySpace.dilate_apply le_rfl hs]

public lemma smul_ae (a : ℝ) (u : H0) : (a • u : H0) =ᵐ[volume] fun x => a • u x := by
  apply (a • u : H0).toL2_ae.symm.trans
  rw [HartleySpace.toL2_smul]
  exact (Lp.coeFn_smul ..).trans (u.toL2_ae.const_smul _)

/-! ## The normalized equation -/

lemma stress_scale (hs : 0 < s) (a : ℝ) (u : H0) (φ : H3) (i : Fin 3) :
    let v := a • HartleySpace.dilate s u
    (∫ x, v x i * ⟪v x, partialDeriv i (HartleySpace.dilate s φ) x⟫) =
      (a ^ 2 * s * (s ^ 3)⁻¹) * ∫ x, u x i * ⟪u x, partialDeriv i φ x⟫ := by
  dsimp only
  rw [mul_assoc, ← jacobian hs, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [smul_ae a (HartleySpace.dilate s u), HartleySpace.dilate_ae hs u] with x hx hy
  rw [hx, hy, test_deriv hs, real_inner_smul_left, real_inner_smul_right, PiLp.smul_apply,
    smul_eq_mul]
  ring

lemma rhs_scale (hs : 0 < s) {ν : ℝ} (hν : 0 < ν) (u : H0) (φ : H3) :
    weakRhs 1 1 ((s / ν) • HartleySpace.dilate s u) (HartleySpace.dilate s φ) =
      ((s / ν * (s ^ 3)⁻¹) * (s ^ 2 / ν)) * weakRhs ν 1 u φ := by
  simp only [weakRhs, stress_scale hs, ← Finset.mul_sum, lap_scale hs,
    real_inner_smul_left, real_inner_smul_right, inner_scale hs, one_mul]
  field_simp

lemma scale_surj (hs : 0 < s) :
    Function.Surjective (HartleySpace.dilate s : Sobolev k R3 →L[ℝ] Sobolev k R3) :=
  fun g => ⟨HartleySpace.dilate s⁻¹ g, by simpa only [inv_inv] using scale_inv (inv_pos.mpr hs) g⟩

lemma test_surj (hs : 0 < s) {φ : H3} (sm : ContDiff ℝ ∞ φ) (cp : HasCompactSupport φ)
    (sol : Solenoidal φ) :
    ∃ ψ : H3, HartleySpace.dilate s ψ = φ ∧ ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ Solenoidal ψ := by
  obtain ⟨ψ, rfl⟩ := scale_surj hs φ
  refine ⟨ψ, rfl, ?_⟩
  let θ := HartleySpace.dilate s ψ
  have h := inv_pos.mpr hs
  rw [← scale_inv hs ψ]
  refine ⟨?_, ?_, sol_scale h sol⟩ <;>
    rw [funext (HartleySpace.dilate_apply (by decide) h θ)]
  · exact sm.comp (f := fun x => s⁻¹ • x) (by fun_prop)
  · exact cp.comp_homeomorph (Homeomorph.smulOfNeZero _ h.ne')

lemma stretch_ae {r : ℝ} (hr : 0 < r) {P : ℝ → Prop}
    (hp : ∀ᵐ t ∂(volume.restrict (Ioi 0)), P t) :
    ∀ᵐ t ∂(volume.restrict (Ioi 0)), P (r * t) := by
  rw [ae_restrict_iff' measurableSet_Ioi] at hp ⊢
  exact ((Measure.quasiMeasurePreserving_smul volume hr.ne').ae hp).mono
    (fun _ h ht => h (mul_pos hr ht))

/-- With space dilation s, normalize ν to 1 using velocity factor a = s/ν
and time dilation r = s²/ν. By `rhs_scale`, tested against dilated tests
(which exhaust all tests by `test_surj`) the pairings acquire the constant
a/s³ and RHS the additional r needed for time change. Likewise energy
acquires a²/s³ and dissipation the additional s² = rν. -/
public lemma normalize {ν : ℝ} {f : H0} {u} (hu : IsSolution ν f u) (hs : 0 < s) :
    IsSolution 1 (SobolevSolution.rescale (s / ν) s 0 f)
      (fun t => SobolevSolution.rescale (s / ν) s 0 (u (s ^ 2 / ν * t))) := by
  simp only [rescale_def]
  let a := s / ν
  let r := s ^ 2 / ν
  have hν := hu.pos
  have ha : 0 < a := div_pos hs hν
  have hr : 0 < r := div_pos (pow_pos hs _) hν
  have hr' : s ^ 2 = r * ν := (div_mul_cancel₀ _ hν.ne').symm
  have stretch {t : ℝ} (ht : 0 ≤ t) := mul_nonneg hr.le ht
  have restart {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (can : CanRestart ν u (r * t₀)) :
      CanRestart 1 (fun t => a • HartleySpace.dilate s (u (r * t))) t₀ := by
    refine ⟨ht₀, fun t ht => ?_⟩
    simp only [diss_scale hs ha, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow,
      norm_sq_scale hs]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun t => diss (u t)) hr.ne', smul_eq_mul]
    rw [show ν = s ^ 2 / r by rw [hr']; field_simp] at can
    simp only [← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (can.2 (r * t) (by gcongr)) (by positivity))
    apply le_of_eq
    field_simp
  change IsSolution 1 (a • HartleySpace.dilate s f) (fun t => a • HartleySpace.dilate s (u (r * t)))
  refine ⟨⟨one_pos, by rw [mul_zero, hu.init], fun t ht => ?_, fun g => ?_, ?_, fun t ht => ?_,
    restart le_rfl (by rw [mul_zero]; exact hu.energy), fun φ sm cp sol t ht => ?_⟩, ?_⟩
  · have h := sol_scale hs (hu.sol _ (stretch ht))
    rw [HartleySpace.solenoidal_iff] at h ⊢
    rw [map_smul, h]
  · obtain ⟨g, rfl⟩ := scale_surj hs g
    simp only [real_inner_smul_left, inner_scale hs]
    exact (((hu.weak g).comp (f := (r * ·)) (by fun_prop)
      (fun _ => stretch)).const_mul _).const_mul _
  · filter_upwards [stretch_ae hr hu.lifted] with t h
    rw [lift_scale hs ha, map_smul, toH0_dilate hs, h]
  · simp only [diss_scale hs ha]
    apply IntervalIntegrable.const_mul
    simpa only [zero_div, mul_div_cancel_left₀ _ hr.ne'] using
      (hu.int_diss _ (stretch ht)).comp_mul_left (c := r)
  · obtain ⟨ψ, rfl, sm, cp, sol⟩ := test_surj hs sm cp sol
    simp only [toH0_dilate hs, real_inner_smul_left, inner_scale hs, a, rhs_scale hs hν]
    rw [← mul_sub, ← mul_sub, hu.pde ψ sm cp sol _ (stretch ht),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun t => weakRhs ν 1 (u t) ψ) hr.ne',
      mul_zero, smul_eq_mul, mul_assoc _ r, mul_inv_cancel_left₀ hr.ne', mul_assoc]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, stretch_ae hr hu.ae_restart]
      with t ht hc using restart (le_of_lt ht) hc

public theorem norm_dilate {s : ℝ} (hs : 0 < s) (f : H0) :
    ‖HartleySpace.dilate s f‖ = ‖f‖ / (s * Real.sqrt s) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_scale hs, div_pow, mul_pow, Real.sq_sqrt hs.le]
  ring

public theorem gradNorm_dilate {s : ℝ} (hs : 0 < s) (v : H1) :
    gradNorm (HartleySpace.dilate s v) = gradNorm v / Real.sqrt s := by
  rw [gradNorm, gradSq_scale hs, Real.sqrt_div (gradSq_nonneg _), gradNorm]

end LerayHopf

end

end OAI.MathematicalPhysics.NavierStokes
