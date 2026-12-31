module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder

/-!
# Pressure changes by density
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Opt

open Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω}

/-- All square-integrable real functions (modulo a.e.) over `m`; we'll view the offers here. -/
abbrev H (m : Measure Ω) := Lp ℝ 2 m

lemma inner_eq (x y : H m) : ⟪x, y⟫ = ∫ a, x a * y a ∂m := by
  rw [real_inner_comm, L2.inner_def]
  simp

lemma int_mul (x y : H m) : Integrable (fun a => x a * y a) m := by
  simpa using L2.integrable_inner (𝕜 := ℝ) y x

lemma witness {x : H m} (h : ¬ x ≤ 0) :
    ∃ p : H m, 0 ≤ p ∧ 0 < ⟪p, x⟫ := by
  refine ⟨x ⊔ 0, le_sup_right, ?_⟩
  have hp : x ⊔ 0 ≠ 0 := fun e => h (by rw [← e]; exact le_sup_left)
  refine (real_inner_self_pos.mpr hp).trans_eq ?_
  rw [inner_eq, inner_eq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sup x 0, Lp.coeFn_zero ℝ 2 m] with a ha hb
  simp only [ha, Pi.sup_apply, hb, Pi.zero_apply]
  rcases le_total (x a) 0 with k | k
  · rw [sup_eq_right.mpr k, zero_mul, zero_mul]
  · rw [sup_eq_left.mpr k]

variable [IsFiniteMeasure m]

lemma int (x : H m) : Integrable (fun a => x a) m :=
  (Lp.memLp x).integrable (by norm_num)

lemma revenue_pos {x : H m} (nn : 0 ≤ x) (pos : x ≠ 0) : 0 < ∫ a, x a ∂m := by
  have h := (Lp.coeFn_nonneg _).mpr nn
  refine lt_of_le_of_ne (integral_nonneg_of_ae h) fun e => pos (Lp.ext ?_)
  exact ((integral_eq_zero_iff_of_nonneg_ae h (int x)).mp e.symm).trans (Lp.coeFn_zero ..).symm

def ones (m : Measure Ω) [IsFiniteMeasure m] : H m := Lp.const 2 m 1

lemma ones_val : (fun x => ones m x) =ᵐ[m] fun _ => (1 : ℝ) :=
  Lp.coeFn_const 2 m 1

lemma inner_ones (x : H m) : ⟪ones m, x⟫ = ∫ a, x a ∂m := by
  rw [inner_eq]
  exact integral_congr_ae (ones_val.mono fun a ha => by simp [ha])

/-- Reading revenues by integration against a probability law. -/
structure Meter (x : H m) (ν : Measure Ω) (r : ℝ) : Prop where
  pos : 0 < r
  prob : IsProbabilityMeasure ν
  ac : ν ≪ m
  positive : ∀ᵐ a ∂ν, 0 < x a
  recover {P : Ω → Prop} : (∀ᵐ a ∂ν, P a) → ∀ᵐ a ∂m, 0 < x a → P a
  int (y : H m) : Integrable (fun a => y a) ν
  reads (y : H m) : ∫ a, y a ∂ν = r * ⟪x, y⟫

lemma meter {x : H m} (nn : 0 ≤ x) (pos : x ≠ 0) : ∃ ν r, Meter x ν r := by
  let r := (∫ a, x a ∂m)⁻¹
  have hr := revenue_pos nn pos
  have rp : 0 < r := inv_pos.mpr hr
  let w a := ENNReal.ofReal (r * x a)
  have mw : Measurable w :=
    (measurable_const.mul (Lp.stronglyMeasurable x).measurable).ennreal_ofReal
  have tw a : w a < ∞ := ENNReal.ofReal_lt_top
  have one : ∫ a, r * x a ∂m = 1 := by rw [integral_const_mul, inv_mul_cancel₀ hr.ne']
  have pw : 0 ≤ᵐ[m] (fun a => r * x a) :=
    ((Lp.coeFn_nonneg _).mpr nn).mono fun _ h => mul_nonneg rp.le h
  have e (y : H m) : (fun a => (w a).toReal • y a) =ᵐ[m] fun a => r * (x a * y a) := by
    filter_upwards [pw] with a h
    rw [smul_eq_mul, ← mul_assoc, ENNReal.toReal_ofReal h]
  refine ⟨m.withDensity w, r, rp, ⟨?_⟩, withDensity_absolutelyContinuous .., ?_, ?_, ?_, ?_⟩
  · rw [withDensity_apply w MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ((int x).const_mul r) pw, one, ENNReal.ofReal_one]
  · refine (ae_withDensity_iff mw).mpr (.of_forall fun a h => ?_)
    exact pos_of_mul_pos_right (ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr h)) rp.le
  · intro P h
    exact ((ae_withDensity_iff mw).mp h).mono fun a h ha =>
      h (ENNReal.ofReal_pos.mpr (mul_pos rp ha)).ne'
  · intro y
    rw [integrable_withDensity_iff_integrable_smul' mw (.of_forall tw)]
    exact ((int_mul ..).const_mul r).congr (e y).symm
  · intro y
    rw [integral_withDensity_eq_integral_toReal_smul mw (.of_forall tw),
      integral_congr_ae (e y), integral_const_mul, inner_eq]

end OAI.ArithmeticGeometry.Langlands.Viaduct.Opt
