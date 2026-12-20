module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Rotation

/-!
# Radial factors in Gaussian compression
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace
open Topology

namespace OAI.NumberTheory.BSD.RADCOM.Gauss
public section

variable {m : ℕ}

/-- Gaussian length divided by square root of dimension. -/
@[expose] def radial (x : Fin m → ℝ) : ℝ :=
  Real.sqrt (x ⬝ᵥ x) / Real.sqrt m

theorem radial_nonneg (x : Fin m → ℝ) : 0 ≤ radial x := by
  unfold radial; positivity

theorem radial_sq (x : Fin m → ℝ) :
    radial x ^ 2 = (∑ i, x i ^ 2) / (m : ℝ) := by
  rw [radial, div_pow, Real.sq_sqrt (dot_nonneg x), Real.sq_sqrt (by positivity)]
  simp only [dotProduct, sq]

@[fun_prop] theorem pleasant_radial :
    Pleasant (radial : (Fin m → ℝ) → ℝ) := by
  unfold radial dotProduct; fun_prop

theorem avg_radial_sq (hm : 0 < m) :
    avg (gauss (Fin m → ℝ)) (fun x ↦ radial x ^ 2) = 1 := by
  simp only [radial_sq]
  simp only [avg_div, avg_sum, sq, gauss_coord_mul, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (by positivity)

/-- Variance for sum of i.i.d. centered observables. -/
theorem avg_sum_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Std E] [Centered (gauss E)]
    (ι : Type*) [Fintype ι] {f : E → ℝ} (hf : Pleasant f) (h : avg (gauss E) f = 0) :
    avg (gauss (ι → E)) (fun x ↦ (∑ i, f (x i)) ^ 2) =
      Fintype.card ι * avg (gauss E) (fun x ↦ f x ^ 2) := by
  classical
  simp only [sq, Finset.sum_mul, Finset.mul_sum, avg_sum, gauss_eval_mul _ _ hf hf,
    h, zero_mul]
  simp

theorem avg_radial_dev (hm : 0 < m) :
    avg (gauss (Fin m → ℝ)) (fun x ↦ (radial x - 1)^2) ≤
      avg (gauss ℝ) (fun x ↦ (x^2 - 1)^2) / (m : ℝ) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ avg (gauss (Fin m → ℝ)) (fun x ↦ ((∑ i, (x i ^ 2 - 1)) / (m : ℝ))^2) := by
      refine avg_mono (by fun_prop) (by fun_prop) ?_
      intro x
      rw [Finset.sum_sub_distrib, sub_div, ← radial_sq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, div_self hm']
      rw [show radial x ^ 2 - 1 = (radial x - 1) * (radial x + 1) by ring, mul_pow]
      exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith [radial_nonneg x]))
    _ = _ := by
      simp only [div_pow, avg_div]
      rw [avg_sum_sq _ (f := fun x : ℝ ↦ x^2 - 1) (by fun_prop)
        (by rw [avg_sub, avg_const, gauss_sq_real, sub_self]), Fintype.card_fin]
      field_simp

theorem avg_radial_even_le (hm : 0 < m) (k : ℕ) :
    avg (gauss (Fin m → ℝ)) (fun x ↦ radial x ^ (2*k)) ≤
      avg (gauss ℝ) (fun x ↦ x ^ (2*k)) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ avg (gauss (Fin m → ℝ)) (fun x ↦ (m : ℝ)⁻¹ * ∑ i, x i ^ (2*k)) := by
      refine avg_mono (by fun_prop) (by fun_prop) ?_
      intro x
      have h := (convexOn_pow k).map_sum_le (t := Finset.univ) (w := fun _ ↦ (m : ℝ)⁻¹)
        (p := fun i ↦ x i ^ 2) (by intros; positivity) (by simp [hm']) (fun i _ ↦ sq_nonneg (x i))
      simpa only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul, pow_mul, radial_sq] using h
    _ = _ := by
      simp only [avg_const_mul, avg_sum,
        gauss_eval _ (f := fun x : ℝ ↦ x ^ (2*k)) (by fun_prop),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact inv_mul_cancel_left₀ hm' _

theorem tendsto_avg_radial (k : ℕ) :
    Tendsto (fun m ↦ avg (gauss (Fin m → ℝ)) (fun x ↦ radial x ^ k)) atTop (𝓝 1) := by
  induction k with
  | zero =>
    simp only [pow_zero, avg_const]
    exact tendsto_const_nhds
  | succ k ih =>
    have h0 : Tendsto (fun m ↦ avg (gauss (Fin m → ℝ)) (fun x ↦ radial x ^ k * (radial x - 1)))
        atTop (𝓝 0) := by
      let C := avg (gauss ℝ) (fun x ↦ x ^ (2*k))
      let D := avg (gauss ℝ) (fun x ↦ (x^2 - 1)^2)
      have h : Tendsto (fun m : ℕ ↦ Real.sqrt (C * (D / (m : ℝ)))) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          (a := D)).const_mul C).sqrt
      refine squeeze_zero_norm' ?_ h
      filter_upwards [eventually_gt_atTop 0] with m hm
      apply Real.le_sqrt_of_sq_le
      rw [Real.norm_eq_abs, sq_abs]
      refine (avg_cs (by fun_prop) (by fun_prop)).trans ?_
      simp only [← pow_mul, Nat.mul_comm k 2]
      refine mul_le_mul (avg_radial_even_le hm k) (avg_radial_dev hm)
        (avg_nonneg (by fun_prop) (by intros; positivity)) ?_
      exact avg_nonneg (by fun_prop) (fun x ↦ by rw [pow_mul]; positivity)
    simpa only [mul_sub, mul_one, avg_sub, sub_add_cancel, zero_add, pow_succ] using h0.add ih

end
end OAI.NumberTheory.BSD.RADCOM.Gauss
