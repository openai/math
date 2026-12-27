module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FormulaTerms
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Digamma


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArchTime

open Common MeasureTheory
open Set hiding center

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {g : ℝ → ℂ}

variable (hi : Integrable g)
  (hl : Integrable fun y ↦ ‖g y‖ * Real.log (2 + |y|))
include hi hl

private lemma integrable_joint {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun z : ℝ × ℝ ↦ g z.1 * gammaNoise (center z.1 + a) z.2)
      (volume.prod (volume.restrict (Ioi 0))) := by
  have hm := gammaNoise_measurable.comp
    (show Measurable (fun z : ℝ × ℝ ↦ (center z.1 + a, z.2)) by unfold center; fun_prop)
  have hm' : AEStronglyMeasurable
      (fun z : ℝ × ℝ ↦ g z.1 * gammaNoise (center z.1 + a) z.2)
      (volume.prod (volume.restrict (Ioi 0))) :=
    (hi.aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul hm.aestronglyMeasurable
  refine (integrable_prod_iff hm').mpr ⟨?_, ?_⟩
  · filter_upwards with y
    exact (integrableOn_gammaNoise (by simp; linarith)).integrable.const_mul _
  · obtain ⟨C,_,hc⟩ := integral_norm_gammaNoise_le (1/2+a) (1/2+a) (by positivity)
    apply (hl.const_mul C).mono' hm'.norm.integral_prod_right'
    filter_upwards with y
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
    simp only [norm_mul, integral_const_mul]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (by simpa using hc (center y + a) (by simp)) (norm_nonneg _)

omit hi hl
private def buzz (r : Irr Gal(F/ℚ)) (y t : ℝ) :=
  r.artin.dPlus * gammaNoise (center y) t +
    r.artin.dMinus * gammaNoise (center y + 1) t

@[expose] def tail (r : Irr Gal(F/ℚ)) :=
  (r.artin.logConductor : ℂ) / 2 + r.d * logDeriv Complex.Gammaℝ 2

lemma dim (r : Irr Gal(F/ℚ)) :
    (r.d : ℂ) = (r.artin.dPlus : ℂ) + r.artin.dMinus := by
  rw [← Nat.cast_add, r.artin.dPlus_add_dMinus, r.dim_artin]

private lemma ld (r : Irr Gal(F/ℚ)) (y : ℝ) :
    archLogDeriv r (center y) = tail r + ∫ t in Ioi (0 : ℝ), buzz r y t := by
  have h₀ : 0 < (center y).re := by simp
  have h₁ : 0 < (center y + 1).re := by norm_num
  unfold buzz
  rw [integral_add ((integrableOn_gammaNoise h₀).integrable.const_mul _)
      ((integrableOn_gammaNoise h₁).integrable.const_mul _),
    integral_const_mul, integral_const_mul, archLogDeriv, archLD,
    logDeriv_Gammaℝ_eq_integral h₀, logDeriv_Gammaℝ_eq_integral h₁, tail, dim]
  ring

include hi hl
private lemma integrable_buzz (r : Irr Gal(F/ℚ)) :
    Integrable (fun z : ℝ × ℝ ↦ g z.1 * buzz r z.1 z.2)
      (volume.prod (volume.restrict (Ioi 0))) := by
  have h₀ := integrable_joint hi hl (le_refl 0)
  have h₁ := integrable_joint hi hl zero_le_one
  rw [Complex.ofReal_zero] at h₀
  simp only [add_zero] at h₀
  rw [Complex.ofReal_one] at h₁
  simp only [buzz, mul_add, mul_left_comm (g _)]
  exact (h₀.const_mul _).add (h₁.const_mul _)

def beat (r : Irr Gal(F/ℚ)) (g : ℝ → ℂ) (t : ℝ) :=
  ∫ y, g y * buzz r y t

lemma pairing (r : Irr Gal(F/ℚ)) :
    (∫ y, g y * archLogDeriv r (center y)) =
      (∫ y, g y) * tail r + ∫ t in Ioi (0 : ℝ), beat r g t := by
  have hI := integrable_buzz hi hl r
  simp only [ld, mul_add, ← integral_const_mul]
  rw [integral_add (hi.mul_const _) hI.integral_prod_left,
    integral_mul_const, integral_integral_swap hI]
  rfl

lemma integrable_beat (r : Irr Gal(F/ℚ)) : IntegrableOn (beat r g) (Ioi (0 : ℝ)) :=
  (integrable_buzz hi hl r).integral_prod_right

omit hi hl

@[expose] def spike (t : ℝ) : ℂ :=
  Complex.exp (-2 * t) / (1 - Complex.exp (-2 * t))

@[expose] def multt (r : Irr Gal(F/ℚ)) (t : ℝ) : ℂ :=
  ((r.artin.dPlus : ℂ) + Complex.exp (-t) * r.artin.dMinus) /
    (1 - Complex.exp (-2 * t))

private lemma buzz_eq (r : Irr Gal(F/ℚ)) (y t : ℝ) :
    buzz r y t =
      spike t * r.d - multt r t * Complex.exp (-center y * t) := by
  rw [multt, buzz, gammaNoise, gammaNoise, spike, dim,
    show -(center y + 1) * t = -(t:ℂ) + -center y * t by ring, Complex.exp_add]
  ring

include hi

lemma beat_eq (r : Irr Gal(F/ℚ)) {t : ℝ} (ht : 0 < t) :
    beat r g t =
      spike t * (r.d * (∫ y, g y)) - multt r t * (∫ y : ℝ, Complex.exp (-center y * t) * g y) := by
  have hI : Integrable (fun y ↦ Complex.exp (-center y * t) * g y) := by
    apply hi.bdd_mul (c := 1)
      (by unfold center; fun_prop)
    filter_upwards with y
    simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
      sub_zero, Real.exp_le_one_iff, Complex.neg_re]
    simp; linarith
  rw [← mul_assoc, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hi.const_mul _) (hI.const_mul _), beat]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [buzz_eq]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArchTime
