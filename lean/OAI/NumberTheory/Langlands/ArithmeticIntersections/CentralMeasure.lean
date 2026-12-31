module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CharMoment
public import OAI.NumberTheory.Langlands.FourierMeasure
import OAI.Analysis.Langlands.Integral
import Mathlib.Data.Matrix.Basis

/-!
# Moments of a central measure
-/

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands

open Multiplicative TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

open scoped Analysis.Langlands.Frobenius

lemma isCentralMeasure_centralize [SecondCountableTopology G] (μ : Measure G) [SFinite μ] :
    IsCentralMeasure (centralize μ) := (isCentralMeasure_iff _).mpr (map_conj_centralize μ)

private lemma scalar_of_commute (X : UDual G) (A : X.Mat)
    (h : ∀ g, A * X.ρ g = X.ρ g * A) :
    A = (A.trace / X.dim) • (1 : X.Mat) := by
  have all (B : X.Mat) : Commute A B := by
    rw [← X.fourier_poly B]
    exact X.urep.fourier_intertwines X.urep h
      (integrable_haarProb_continuous (X.poly B).continuous)
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr fun _ _ => (all _).symm
  have he : A = c • (1 : X.Mat) := by
    rw [← hc, Matrix.scalar_apply]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hn : (X.dim : ℂ) ≠ 0 := by exact_mod_cast X.dim_pos.ne'
  rw [he]
  simp [hn]

namespace IsCentralMeasure

open Analysis.Langlands

variable {μ : Measure G}

omit [CompactSpace G] in
lemma map (hμ : IsCentralMeasure μ) {f : G → G}
    (hf : Measurable f) (he : ∀ k x, f (k * x * k⁻¹) = k * f x * k⁻¹) :
    IsCentralMeasure (μ.map f) := by
  rw [isCentralMeasure_iff] at hμ ⊢
  intro k
  let t := fun x => k * x * k⁻¹
  have ht : Measurable t := (show Continuous t by unfold t; fun_prop).measurable
  rw [Measure.map_map ht hf, show t ∘ f = f ∘ t from funext fun _ => (he _ _).symm,
    ← Measure.map_map hf ht, hμ k]

omit [CompactSpace G] in
lemma map_inv (hμ : IsCentralMeasure μ) : IsCentralMeasure (μ.map (·⁻¹)) :=
  hμ.map measurable_inv (by simp [mul_assoc])

omit [CompactSpace G] in
lemma map_pow (hμ : IsCentralMeasure μ) (n : ℕ) : IsCentralMeasure (μ.map (· ^ n)) :=
  hμ.map ((continuous_pow n).measurable) (fun _ _ => conj_pow)

variable [IsFiniteMeasure μ]

lemma integral_ρ (hμ : IsCentralMeasure μ) (X : UDual G) :
    ∫ g, X.ρ g ∂μ = charMoment μ X • 1 := by
  have h := X.integrable_ρ μ
  change _ = ((∫ g, (X.ρ g).trace ∂μ) / X.dim) • 1
  rw [integral_matrix_trace h]
  apply scalar_of_commute
  intro k
  rw [← integral_matrix_mul_left h, ← integral_matrix_mul_right h]
  have ht : Continuous (fun x => k * x * k⁻¹) := by fun_prop
  have hm : Continuous (fun x => X.ρ x * X.ρ k) :=
    X.urep.continuous_ρ.mul continuous_const
  conv_lhs =>
    rw [← hμ.map_eq k, integral_map ht.measurable.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  rw [← map_mul, inv_mul_cancel_right, map_mul]

lemma integral_poly (hμ : IsCentralMeasure μ) (X : UDual G) (A) :
    ∫ g, X.poly A g ∂μ = charMoment μ X * X.poly A 1 := by
  rw [UDual.integral_poly, hμ.integral_ρ, UDual.poly_apply, Matrix.mul_smul, map_one,
    mul_one, Matrix.trace_smul, smul_eq_mul, mul_left_comm]

lemma integral_poly_mul (hμ : IsCentralMeasure μ) (X : UDual G) (A) (k) :
    ∫ g, X.poly A (k * g) ∂μ = charMoment μ X * X.poly A k := by
  have e (g) : X.poly A (k * g) = X.poly (A * X.ρ k) g := by
    simp [UDual.poly_apply, mul_assoc]
  simp_rw [e]
  rw [hμ.integral_poly, ← e, mul_one]

variable [T2Space G] [SecondCountableTopology G]

lemma ext (hμ : IsCentralMeasure μ) {ν : Measure G} [IsFiniteMeasure ν]
    (hν : IsCentralMeasure ν) (h : ∀ X, charMoment μ X = charMoment ν X) :
    μ = ν :=
  measure_ext_of_integral_ρ fun X => by rw [hμ.integral_ρ, hν.integral_ρ, h]

end IsCentralMeasure

end OAI.NumberTheory.Langlands.ArithmeticIntersections
