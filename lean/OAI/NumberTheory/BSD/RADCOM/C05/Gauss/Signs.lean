module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Quadratic
public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Finite
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Signs

/-!
# Coupling Gaussian vectors and signs
-/

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace
open Topology

namespace OAI.NumberTheory.BSD.RADCOM.Gauss
public section

open PermCharge
open scoped SignMetric

/-- Expected absolute value of a standard Gaussian. -/
@[expose] def meanAbs : ℝ := avg (gauss ℝ) (fun x ↦ |x|)

theorem meanAbs_pos : 0 < meanAbs := by
  have hf : Pleasant (fun x : ℝ ↦ |x|) := by fun_prop
  refine lt_of_le_of_ne (avg_nonneg hf (fun _ ↦ abs_nonneg _)) ?_
  intro h
  have h0 : (fun x : ℝ ↦ |x|) =ᵐ[gauss ℝ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hf.integrable).mp
      ((avg_eq hf.integrable).symm.trans h.symm)
  have : avg (gauss ℝ) (fun x ↦ x ^ 2) ≤ avg (gauss ℝ) (fun _ ↦ 0) := by
    refine avg_mono_ae (by fun_prop) (by fun_prop) ?_
    filter_upwards [h0] with x hx
    rw [abs_eq_zero.mp hx]; simp
  rw [gauss_sq_real, avg_zero] at this
  exact not_le.mpr zero_lt_one this

variable {ι : Type*} [Fintype ι]

/-- Gaussian conditional on signs `q`, using magnitudes from `x`. -/
@[expose] def signed (q : ι → ZMod 2) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ signVec q i * |x i|

@[fun_prop] theorem pleasant_signVal : Pleasant signVal := Pleasant.finite _

@[fun_prop] theorem pleasant_signVec :
    Pleasant (signVec : (ι → ZMod 2) → ι → ℝ) :=
  Pleasant.finite _

@[fun_prop] theorem pleasant_signed :
    Pleasant (fun p : (ι → ZMod 2) × (ι → ℝ) ↦ signed p.1 p.2) := by
  unfold signed; fun_prop

theorem preserving_sign (q : ι → ZMod 2) :
    MeasurePreserving (fun x i ↦ signVec q i * x i)
      (gauss (ι → ℝ)) (gauss (ι → ℝ)) := by
  rw [gauss_pi]
  refine measurePreserving_pi _ _ (f := fun i x ↦ signVec q i * x) ?_
  intro i
  rcases eq_zero_or_one (q i) with h|h
  · simp only [signVec_apply, h, signVal_zero, one_mul]
    exact MeasurePreserving.id _
  · simp only [signVec_apply, h, signVal_one, neg_mul, one_mul]
    exact preserving_neg _

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem avg_signed_comp {f : (ι → ℝ) → V} (hf : Pleasant f) :
    avg (uniform (ι → ZMod 2)) (fun q ↦
      avg (gauss (ι → ℝ)) (fun x ↦ f (signed q x))) =
      avg (gauss (ι → ℝ)) f := by
  classical
  have h (x : ι → ℝ) :
      avg (uniform (ι → ZMod 2)) (fun q ↦ f (signed q x)) =
        avg (uniform (ι → ZMod 2)) (fun q ↦ f (fun i ↦ signVec q i * x i)) := by
    rw [uniform_avg_eq, uniform_avg_eq]
    congr 1
    let e : ι → ZMod 2 := fun i ↦ if 0 ≤ x i then 0 else 1
    apply Fintype.sum_equiv (Equiv.addRight e)
    intro q
    change f _ = f (fun i ↦ signVal (q i + e i) * x i)
    congr 1; funext i
    simp only [signed, signVec_apply, signVal_add, e]
    split
    · rename_i hx; simp [abs_of_nonneg hx]
    · rename_i hx; simp [abs_of_neg (lt_of_not_ge hx)]
  rw [avg_comm (by fun_prop), avg_congr h, avg_comm (by fun_prop),
    avg_congr (fun q ↦ avg_comp (preserving_sign q) _ hf), avg_const]

theorem avg_signVec (i : ι) :
    avg (uniform (ι → ZMod 2)) (fun q ↦ signVec q i) = 0 := by
  classical
  rw [uniform_avg_real, expect_signVec]

theorem avg_signVec_mul [DecidableEq ι] (i j : ι) :
    avg (uniform (ι → ZMod 2)) (fun q ↦ signVec q i * signVec q j) =
      if i = j then 1 else 0 := by
  rw [uniform_avg_real, expect_signVec_mul]

theorem avg_signed (q : ι → ZMod 2) :
    avg (gauss (ι → ℝ)) (fun x ↦ signed q x) = meanAbs • signVec q := by
  funext i
  rw [← avg_apply]
  simp only [signed, avg_const_mul,
    gauss_eval i (f := fun x : ℝ ↦ |x|) (by fun_prop), meanAbs,
    Pi.smul_apply, smul_eq_mul]
  exact mul_comm ..

theorem avg_signed_mul [DecidableEq ι] (q : ι → ZMod 2) (i j : ι) :
    avg (gauss (ι → ℝ)) (fun x ↦ signed q x i * signed q x j) =
      meanAbs^2 * (signVec q i * signVec q j) +
      (1 - meanAbs^2) * (if i = j then 1 else 0) := by
  have hf : Pleasant (fun x : ℝ ↦ |x|) := by fun_prop
  simp only [signed]
  rw [avg_congr (fun _ ↦ mul_mul_mul_comm ..), avg_const_mul,
    gauss_eval_mul i j hf hf]
  split
  · subst j
    simp only [signVec_sq, ← sq, sq_abs, gauss_sq_real]
    ring
  · unfold meanAbs; ring

theorem avg_signVec_quad (Q : QuadraticMap ℝ (ι → ℝ) V) :
    avg (uniform (ι → ZMod 2)) (fun q ↦ Q (signVec q)) =
      avg (gauss (ι → ℝ)) (fun x ↦ Q x) := by
  classical
  rw [avg_congr (fun _ ↦ quad_pi Q _), avg_congr (quad_pi Q)]
  simp only [avg_sum, avg_smul_const, avg_signVec_mul, gauss_coord_mul]

theorem avg_signed_quad (Q : QuadraticMap ℝ (ι → ℝ) V) (q : ι → ZMod 2) :
    avg (gauss (ι → ℝ)) (fun x ↦ Q (signed q x)) =
      meanAbs^2 • Q (signVec q) +
      (1 - meanAbs^2) • avg (gauss (ι → ℝ)) (fun x ↦ Q x) := by
  classical
  rw [avg_congr (fun _ ↦ quad_pi Q _), avg_congr (quad_pi Q), quad_pi Q (signVec q)]
  simp only [avg_sum, avg_smul_const, avg_signed_mul, gauss_coord_mul,
    Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, add_smul]

end
end OAI.NumberTheory.BSD.RADCOM.Gauss
