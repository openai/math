module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Phase
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Universal phases and Haar
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

instance : μ.IsHaarMeasure := by unfold μ; infer_instance

instance : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

lemma denseRange_phase : DenseRange phase := by
  let f : ℝ → phaseGroup := phase
  change Dense (Set.range f)
  apply Subtype.dense_iff.mpr
  rw [← Set.range_comp]
  exact subset_rfl

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  apply Subtype.ext
  exact map_mul waves (.ofAdd x) (.ofAdd y)

@[simp] lemma phase_zero : phase 0 = 1 := Subtype.ext (map_one waves)

lemma phase_neg (x : ℝ) : phase (-x) = (phase x)⁻¹ := by
  apply Subtype.ext
  exact map_inv waves (.ofAdd x)

lemma coord_mul (t : ℝ) (w v : Ω) : coord t (w*v) = coord t w * coord t v := rfl

@[simp] lemma coord_one (t : ℝ) : coord t 1 = 1 := rfl

lemma coord_inv (t : ℝ) (w : Ω) : coord t w⁻¹ = conj (coord t w) := Circle.coe_inv_eq_conj _

@[simp] lemma norm_coord (t : ℝ) (w : Ω) : ‖coord t w‖ = 1 := by simp [coord]

lemma coord_phase (t x : ℝ) :
    coord t (phase x) = Complex.exp (t * Complex.I * x) := by
  change (Circle.exp (t*x) : ℂ) = _
  rw [Circle.coe_exp, Complex.ofReal_mul, mul_right_comm]

@[fun_prop] lemma continuous_phase : Continuous phase := by
  have h : Continuous fun x : ℝ => fun t => Circle.exp (t*x) :=
    continuous_pi <| fun _ => Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  exact h.subtype_mk (p := (· ∈ phaseGroup)) _

@[fun_prop] lemma continuous_coord (t : ℝ) : Continuous (coord t) := by
  have h : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
  exact h.comp ((continuous_apply t).comp
    (continuous_subtype_val (p := (· ∈ phaseGroup))))

@[simp] lemma coord_zero (w : Ω) : coord 0 w = 1 := by
  refine denseRange_phase.induction_on w (isClosed_eq (continuous_coord _) continuous_const) ?_
  intro x
  simp [coord_phase]

lemma coord_neg (t : ℝ) (w : Ω) : coord (-t) w = conj (coord t w) := by
  refine denseRange_phase.induction_on w (isClosed_eq (continuous_coord _) (by fun_prop)) ?_
  intro x
  simp [coord_phase, ← Complex.exp_conj]

lemma coord_add (s t : ℝ) (w : Ω) : coord (s+t) w = coord s w * coord t w := by
  refine denseRange_phase.induction_on w (isClosed_eq (continuous_coord _) (by fun_prop)) ?_
  intro x
  simp [coord_phase, add_mul, Complex.exp_add]

lemma phase_ext {w v : Ω} (h : ∀ t, coord t w = coord t v) : w = v :=
  Subtype.ext (funext fun t => Circle.ext (h t))

lemma integral_coord (t : ℝ) : ∫ ω, coord t ω ∂μ = if t = 0 then 1 else 0 := by
  split_ifs with ht
  · subst t; simp
  have e : coord t (phase (Real.pi / t)) = -1 := by
    rw [coord_phase, Complex.ofReal_div, ← Complex.exp_pi_mul_I]
    congr 1
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    field_simp
  have h := integral_mul_left_eq_self (μ := μ) (coord t) (phase (Real.pi/t))
  simp_rw [coord_mul, e, neg_one_mul, integral_neg] at h
  linear_combination -h/2

lemma Z_odd (m : ℂ → ℝ) (ω : Ω) : Z m ω⁻¹ = -Z m ω := by
  unfold Z
  rw [← tsum_neg]
  refine tsum_congr fun n => ?_
  rw [← tsum_neg]
  refine tsum_congr fun t => ?_
  split_ifs
  · have : lineTerm m t ω⁻¹ = -conj (lineTerm m t ω) := by
      simp [lineTerm, coord_inv, div_neg]
    rw [this, Complex.neg_re, Complex.conj_re]
  · simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
