module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator.Inverse
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Inversion
import Mathlib.Analysis.MellinInversion


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator

open Complex Set MeasureTheory
open scoped Real

lemma norm_gamma_le {z : ℂ} (hz : 0 < z.re) :
    ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Gamma_eq_integral hz, GammaIntegral, Real.Gamma_eq_integral hz]
  apply le_trans (norm_integral_le_integral_norm _)
  apply le_of_eq
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ ?_)

  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, sub_re, one_re]

private lemma norm_add_nonneg {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : 0 ≤ x) :
    ‖z‖ ≤ ‖z + x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [← normSq_eq_norm_sq, normSq_apply]
  nlinarith

lemma rapid_gamma {σ : ℝ} (hσ : 0 < σ) : RapidOn Gamma {z | z.re = σ} := by
  intro k
  induction k generalizing σ with
  | zero =>
    refine ⟨_, (Real.Gamma_pos_of_pos hσ).le, ?_⟩
    rintro z (rfl : z.re = σ)
    simpa using norm_gamma_le hσ
  | succ k ih =>
    obtain ⟨C, hC, hb⟩ := ih (show 0 < σ+1 by positivity)
    refine ⟨C, hC, ?_⟩
    rintro z (rfl : z.re = σ)
    rw [pow_succ, mul_assoc, ← norm_mul, ← Gamma_add_one z (by rintro rfl; simp at hσ)]
    apply le_trans _ (hb (z+1) (by simp))
    gcongr
    simpa using norm_add_nonneg hσ zero_le_one

private lemma continuous_gamma {z : ℂ} (hz : 0 < z.re) : ContinuousAt Gamma z := by
  refine (differentiableAt_Gamma z ?_).continuousAt
  rintro m rfl
  simp at hz

  exact not_lt_of_ge (by positivity) hz

/-- Also used (together with rapid_gamma) by [the Mellin calculation](../../Common/ArtinRep/Mellin.lean). -/
lemma brom_gamma {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    brom Gamma σ t = Real.exp (-Real.exp t) := by
  let f (x : ℝ) : ℂ := Real.exp (-x)
  have hm (y : ℝ) : mellin f (σ + y * I) = Gamma (vert σ y) := by
    rw [Gamma_eq_integral (by simpa), GammaIntegral_eq_mellin, vert, mul_comm I]
  have hi : VerticalIntegrable (mellin f) σ := by
    unfold VerticalIntegrable
    simp_rw [hm]
    exact (rapid_gamma hσ).integrable (continuous_iff_continuousAt.mpr fun y ↦
      (continuous_gamma (by simpa)).comp ((continuous_vert σ).continuousAt (x := y)))
  have hf : MellinConvergent f σ := by
    simpa [MellinConvergent, f, mul_comm] using!
      GammaIntegral_convergent (show 0 < (σ:ℂ).re from hσ)
  change _ = f _
  rw [← mellinInv_mellin_eq σ f (Real.exp_pos t) hf hi (by unfold f; fun_prop),
    mellinInv, brom, Complex.real_smul, ofReal_div, ofReal_one, ofReal_mul,
    ofReal_ofNat, one_div, inv_mul_eq_div]
  simp only [smul_eq_mul, hm]

  simp only [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
    ← ofReal_log (Real.exp_pos t).le, Real.log_exp, vert, mul_comm]

structure HasBrom (n : ℕ) (D : ℂ → ℂ) (P : Polynomial ℝ) : Prop where
  rapid (σ : ℝ) : 0 < σ → RapidOn D {z | z.re = σ}
  cont (σ : ℝ) : 0 < σ → Continuous (fun y ↦ D (vert σ y))
  eqn (σ : ℝ) : 0 < σ → ∀ t, brom D σ t = ker n P t

namespace HasBrom

variable {n : ℕ} {D : ℂ → ℂ} {P : Polynomial ℝ}

lemma integrable (h : HasBrom n D P) {σ} (hs : 0 < σ) :
    Integrable (fun y ↦ D (vert σ y)) :=
  (h.rapid σ hs).integrable (h.cont σ hs)

lemma neg (h : HasBrom n D P) :
    HasBrom n (fun z ↦ -1 * D z) (-P) where
  rapid σ hs := (h.rapid σ hs).cmul _
  cont σ hs := continuous_const.mul (h.cont σ hs)
  eqn σ hs t := by rw [ker_neg, ofReal_neg, brom_cmul, h.eqn σ hs, neg_one_mul]

lemma step (h : HasBrom n D P) (c : ℝ) :
    HasBrom n (fun z ↦ -z * D z + c * D z) (act n c P) := by
  have hr (σ : ℝ) (hs : 0 < σ) :
      RapidOn (fun z ↦ -z * D z) {z | z.re = σ} := by
    simpa using (h.rapid σ hs).zmul.cmul (-1)
  have hc σ hs := (continuous_vert σ).neg.mul (h.cont σ hs)
  refine ⟨fun σ hs => (hr σ hs).add ((h.rapid σ hs).cmul _),
    fun σ hs => (hc σ hs).add (continuous_const.mul (h.cont σ hs)), fun σ hs t => ?_⟩
  have hi := (hr σ hs).integrable (hc σ hs)
  have hd := brom_derivative (h.integrable hs) hi t
  rw [funext (h.eqn σ hs)] at hd
  rw [brom_add hi ((h.integrable hs).const_mul _), brom_cmul, h.eqn σ hs, ker_act,
    ofReal_add, ofReal_mul, hd.unique (ker_deriv ..).ofReal_comp]

variable (n : ℕ)

private def g (z : ℂ) := Gamma (z + 1/2) ^ (n+1)

private lemma rapid_g {σ} (hs : 0 < σ) : RapidOn (g n) {z | z.re = σ} := by
  have h := rapid_gamma (show 0 < σ+1/2 by positivity)
  intro k
  obtain ⟨C,hC,hc⟩ := h k
  obtain ⟨B,hB,hb⟩ := h 0
  simp only [pow_zero, one_mul] at hb
  refine ⟨C*B^n, by positivity, ?_⟩
  rintro z (rfl : z.re = σ)
  rw [g, norm_pow, pow_succ', ← mul_assoc]
  gcongr
  · refine le_trans ?_ (hc (z+1/2) (by simp))
    gcongr
    simpa using norm_add_nonneg hs (show (0:ℝ) ≤ 1/2 by norm_num)
  · exact hb _ (by simp)

private lemma slice (s : ℂ) (x : ℝ) :
    (∫ u, exp ((s+1/2)*x - z n x u)) = exp (s*x) * ker n 1 x := by
  rw [ker, ← integral_complex_ofReal, ← integral_const_mul]
  congr 1
  ext1 u
  simp [amp, ← exp_add]
  ring_nf

private lemma base : HasBrom n (g n) 1 := by
  have hc (σ : ℝ) (hs : 0 < σ) : Continuous (fun y ↦ g n (vert σ y)) := by
    rw [continuous_iff_continuousAt]
    intro y
    unfold g
    exact ((continuous_gamma (by simp; positivity)).comp
      (((continuous_vert σ).add continuous_const).continuousAt)).pow _
  refine ⟨fun _ => rapid_g n, hc, fun σ hs t => ?_⟩
  let f (x : ℝ) := exp (σ * (x:ℂ)) * ker n 1 x
  have hi : Integrable f := by
    simpa only [slice] using (integrable_shear n (s := σ+1/2)
      (by norm_num; positivity)).integral_prod_left
  have hL (y : ℝ) : P1.laplace f (I*y) = g n (vert σ y) := by
    have h : 0 < (vert σ y + 1/2).re := by norm_num; positivity
    rw [g, ← shear_Γ n h, Measure.volume_eq_prod, integral_prod _ (integrable_shear n h),
      P1.laplace]
    congr 1
    ext1 x
    rw [slice]
    unfold f
    rw [← mul_assoc, ← exp_add]
    unfold vert
    ring_nf
  have li : Integrable (fun y : ℝ ↦ P1.laplace f (I*y)) := by
    simpa only [hL] using (rapid_g n hs).integrable (hc σ hs)
  have ct : ContinuousAt f t := by
    have := (ker_deriv n 1 t).continuousAt
    unfold f
    fun_prop
  apply mul_left_cancel₀ (exp_ne_zero (σ * (t:ℂ)))
  rw [show exp _ * (ker n 1 t:ℂ) = f t from rfl, ← P1.laplace_inversion hi li ct, brom,
    ← mul_div_assoc, ← integral_const_mul]
  congr 2
  ext1 y
  rw [hL, ← mul_assoc, ← exp_add]
  unfold vert
  ring_nf

end HasBrom

variable (n : ℕ)

def pulse (s : ℂ) :=
  (1-s^2) * (s^2-1/4) * Gamma (s+1/2) ^ (n+1)

lemma pulse_brom : HasBrom n (pulse n) (echo n) := by
  unfold echo
  convert (((((HasBrom.base n).step (-(1/2))).step (1/2)).step (-1)).step 1).neg using 1
  ext1 s
  unfold pulse HasBrom.g
  push_cast
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator
