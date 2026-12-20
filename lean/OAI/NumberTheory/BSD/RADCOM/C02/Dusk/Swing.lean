module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.DigitAPI
import OAI.NumberTheory.RankCircuits.Momentum.Homogeneous

/-! # Profile rescaling -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace Pointwise


variable (p : Nat.Primes) (j : ℤ)

lemma scale_pos : 0 < scale p j := by
  unfold scale
  have := p.property.pos
  positivity

lemma scale_ne : scale p j ≠ 0 := (scale_pos ..).ne'

@[simp] lemma scale_zero : scale p 0 = 1 := by simp [scale]

@[simp] lemma scale_one : scale p 1 = p.val := by simp [scale]

lemma scale_add (k : ℤ) : scale p (j+k) = scale p j * scale p k :=
  zpow_add₀ (by exact_mod_cast p.property.ne_zero) ..

lemma scale_neg : scale p (-j) = (scale p j)⁻¹ :=
  zpow_neg ..

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma swing_pos (h : E → ℝ) (q : E) :
    (swing p j h q)⁺ = scale p j * (h (scale p (-j) • q))⁺ :=
  by
    change max _ 0 = _ * max _ 0
    rw [mul_max_of_nonneg _ _ (scale_pos ..).le,mul_zero]
    rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


lemma swing_int {h : E → ℝ} (i : Integrable h (Λ E)) :
    Integrable (swing p j h) (Λ E) := by
  have m : Integrable h ((Λ E).map (scale p (-j) • ·)) := by
    rw [map_Λ E (scale_pos ..)]
    exact i.smul_measure ENNReal.ofReal_ne_top
  exact (m.comp_measurable (by fun_prop)).const_mul _


lemma Licit.swing {h : E → ℝ} (i : Licit h) : Licit (Dusk.swing p j h) := by
  simp only [Licit,Dusk.swing_pos]
  exact swing_int p j i


lemma swing_integral (h : E → ℝ) :
    (∫ q, swing p j h q ∂Λ E) = ∫ q, h q ∂Λ E := by
  have em : MeasurableEmbedding (scale p (-j) • · : E → E) :=
    (Homeomorph.smulOfNeZero _ (scale_ne _ _)).measurableEmbedding
  simp only [swing]
  rw [integral_const_mul, ← em.integral_map,
    map_Λ E (scale_pos ..), integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (scale_pos ..).le, scale_neg,
    mul_inv_cancel_left₀ (scale_ne _ _)]


lemma mass_smul (U : Set E) {c : ℝ} (hc : 0 < c) :
    (Λ E).real (c • U) = c⁻¹ * (Λ E).real U := by
  have hi : 0 < c⁻¹ := inv_pos.mpr hc
  have em : MeasurableEmbedding (c⁻¹ • · : E → E) :=
    (Homeomorph.smulOfNeZero _ hi.ne').measurableEmbedding
  have e : c • U = (c⁻¹ • ·) ⁻¹' U := by
    ext q
    simp [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  rw [e, Measure.real,← em.map_apply, map_Λ E hi,
    Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hi.le, Measure.real]
