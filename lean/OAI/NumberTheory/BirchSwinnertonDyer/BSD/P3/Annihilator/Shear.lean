module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Γ power in logarithmic coordinates

Total log $t$, remaining coordinates $u_i$ such that the log variables are $u_i+t/d$
and $-∑u_i+t/d$.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator

open Complex MeasureTheory Filter Set

variable (n : ℕ)

abbrev V := Fin n → ℝ

def z (t : ℝ) (u : V n) : ℝ :=
  Real.exp (t/(n+1)) * (∑ i, Real.exp (u i)) +
    Real.exp (t/(n+1)) * Real.exp (-∑ i, u i)

lemma z_lb (t u) : Real.exp (t/(n+1)) * (n+1) ≤ z n t u := by
  rw [z, ← mul_add]
  gcongr 1
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Real.add_one_le_exp (u i))
  simp [Finset.sum_add_distrib] at a
  linarith [Real.add_one_le_exp (-∑ i, u i)]

lemma z_pos (t u) : 0 < z n t u := lt_of_lt_of_le (by positivity) (z_lb ..)

lemma z_mono {t t'} (h : t ≤ t') (u) : z n t u ≤ z n t' u := by
  unfold z
  gcongr

lemma z_add (t t' u) : z n (t+t') u = Real.exp (t'/(n+1)) * z n t u := by
  unfold z
  rw [add_div, Real.exp_add]
  ring

private def shear (p : ℝ × V n) : V n × ℝ :=
  (fun i => p.1/(n+1) + p.2 i, p.1/(n+1) - ∑ i, p.2 i)

private lemma preserves : MeasurePreserving (shear n) := by
  have h : MeasurePreserving (fun p : ℝ × V n => (p.1, (fun _ => p.1/(n+1)) + p.2)) :=
    (MeasurePreserving.id _).skew_product
      (g := fun t : ℝ => fun u : V n => (fun _ => t/(n+1)) + u) (by unfold Function.uncurry; fun_prop)
      (.of_forall fun _ => (measurePreserving_add_left ..).map_eq)
  have h' : MeasurePreserving (fun p : V n × ℝ => (p.1, (-∑ i, p.1 i) + p.2)) :=
    (MeasurePreserving.id _).skew_product
      (g := fun u : V n => fun t : ℝ => (-∑ i, u i) + t) (by unfold Function.uncurry; fun_prop)
      (.of_forall fun _ => (measurePreserving_add_left ..).map_eq)
  convert h'.comp (Measure.measurePreserving_swap.comp h) using 1
  ext1 p
  simp [shear, Finset.sum_add_distrib]
  refine ⟨rfl,?_⟩
  field_simp
  ring

private lemma logΓ {s : ℂ} (hs : 0 < s.re) :
    Gamma s = ∫ t : ℝ, exp (s * t - Real.exp t) := by
  rw [Gamma_eq_integral hs, GammaIntegral, ← Real.range_exp, ← image_univ,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    setIntegral_univ]
  congr 1
  ext1 t
  rw [abs_of_pos (Real.exp_pos _), real_smul,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
    ← ofReal_log (Real.exp_pos _).le, Real.log_exp]
  push_cast
  rw [← exp_add, ← exp_add]
  ring_nf

lemma shear_Γ {s : ℂ} (hs : 0 < s.re) :
    (∫ p : ℝ × V n, exp (s * p.1 - z n p.1 p.2)) = Gamma s ^ (n+1) := by
  let f (x : ℝ) := exp (s * x - Real.exp x)
  let g (v : V n) := ∏ i, f (v i)
  have hg : (∫ v, g v) = (∫ t, f t) ^ n := by
    simpa using! integral_fintype_prod_eq_pow (ι := Fin n) (μ := volume) f
  rw [pow_succ, logΓ hs, ← hg, ← integral_prod_mul]
  rw [← show volume = (volume : Measure (V n)).prod (volume : Measure ℝ) from rfl,
    ← (preserves n).map_eq, integral_map (preserves n).measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by unfold g f; fun_prop))]
  congr 1
  ext1 p
  dsimp only [f,g,shear]
  rw [← exp_sum, ← exp_add]
  congr 1
  unfold z
  rw [sub_eq_add_neg (p.1/_)]
  simp only [Real.exp_add]
  push_cast
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const]
  simp
  have : (n:ℂ)+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  field_simp
  ring

lemma integrable_shear {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun p : ℝ × V n => exp (s * p.1 - z n p.1 p.2)) (volume.prod volume) := by
  have h : Integrable (fun p : ℝ × V n => exp ((s.re:ℂ) * p.1 - z n p.1 p.2)) := by
    by_contra hn
    have hz := integral_undef hn
    rw [shear_Γ n (by simpa), Gamma_ofReal] at hz
    exact pow_ne_zero _ (ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hs).ne') hz
  exact h.mono (by unfold z; fun_prop) (.of_forall (by simp [norm_exp]))

lemma integrable_exp_z (t : ℝ) : Integrable (fun u => Real.exp (-z n t u)) := by
  have h := (integrable_shear n (s := 1) (by simp)).prod_right_ae
  have hf : ∃ᵐ x, x ∈ Iio t := frequently_ae_iff.mpr (show volume (Iio t) ≠ 0 by simp)
  obtain ⟨x,hx,h'⟩ := (hf.and_eventually h).exists
  refine (h'.norm.const_mul (Real.exp (-x))).mono' (by unfold z; fun_prop)
    (.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_exp, ← Real.exp_add]
  simpa [sub_eq_add_neg] using z_mono n (show x < t from hx).le u

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator
