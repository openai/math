module
public import OAI.NumberTheory.BSD.C05.Gauss.Av
public import OAI.NumberTheory.BSD.C05.Gauss.Frame
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Gaussian covariances as sums

Purely algebraic rule converting expected quadratics to sums given raw second
moments; specialized to `white` and `base`. Also first and second moments in
coordinates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open MeasureTheory ProbabilityTheory

variable {ι : Type*} [Fintype ι]
variable {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

/-- Average quadratic given moments. -/
lemma av_quad_of_moments [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (r : Ω → ι → ℝ)
    (hr : ∀ i j, av μ (fun ω => r ω i * r ω j) = if i = j then 1 else 0)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Q : QuadraticMap ℝ E U) (x : ι → E) :
    av μ (fun ω => Q (∑ i, r ω i • x i)) = ∑ i, Q (x i) := by
  simp only [← QuadraticMap.associated_eq_self_apply ℝ Q,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul, av_sum, av_smul_const, hr]
  simp

section White

private lemma coordLp (i : ι) : MemLp (fun x => x i) 2 (white ι) :=
  (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
    (measurePreserving_eval (fun _ => gaussianReal 0 1) i)

lemma integral_white_coord (i : ι) : ∫ x, x i ∂white ι = 0 := by
  simp [white, integral_eval]

lemma av_white_coord (i : ι) : av (white ι) (fun x => x i) = 0 := by
  rw [av_eq ((coordLp i).integrable (by norm_num)), integral_white_coord]

lemma av_white_id : av (white ι) (fun x => x) = 0 :=
  funext fun i => (av_apply ..).trans (av_white_coord i)

lemma integral_white_mul [DecidableEq ι] (i j : ι) :
    ∫ x, x i * x j ∂white ι = if i = j then 1 else 0 := by
  split
  next he =>
    subst j
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    rw [white, integral_comp_eval (X := fun _ => ℝ) (μ := fun _ => gaussianReal 0 1)
      (i := i) (f := fun x : ℝ => x * x) (by fun_prop)]
    simpa [sq] using h
  next ne =>
    have h : iIndepFun (fun i x => x i) (white ι) :=
      iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
    rw [(h.indepFun ne).integral_fun_mul_eq_mul_integral
      (coordLp i).aestronglyMeasurable (coordLp j).aestronglyMeasurable,
      integral_white_coord, zero_mul]

lemma av_white_mul [DecidableEq ι] (i j : ι) :
    av (white ι) (fun x => x i * x j) = if i = j then 1 else 0 :=
  (av_eq ((coordLp i).integrable_mul (coordLp j))).trans (integral_white_mul i j)

lemma av_white_sq (i : ι) :
    av (white ι) (fun x => x i ^ 2) = 1 := by
  classical
  simp [sq, av_white_mul]

lemma av_white_eq_sum [DecidableEq ι] (Q : QuadraticMap ℝ (ι → ℝ) U) :
    av (white ι) Q = ∑ i, Q (Pi.single i 1) := by
  rw [← av_quad_of_moments id av_white_mul Q (fun i => Pi.single i 1)]
  simp_rw [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single, id_eq]

end White

namespace GFrame

/-- Coordinate on the two halves. -/
def coordPair : ι ⊕ ι → Pair ι → ℝ
  | .inl i, z => z.1 i
  | .inr i, z => z.2 i

/-- Unit vector on the two halves. -/
def stdPair [DecidableEq ι] : ι ⊕ ι → Pair ι
  | .inl i => (Pi.single i 1, 0)
  | .inr i => (0, Pi.single i 1)

lemma stdPair_sum [DecidableEq ι] (z : Pair ι) :
    ∑ i, coordPair i z • stdPair i = z := by
  apply Prod.ext <;> simp [Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum,
    stdPair, coordPair, ← Pi.single_smul, Finset.univ_sum_single]

private lemma coordLpPair : ∀ i : ι ⊕ ι, MemLp (coordPair i) 2 (base ι)
  | .inl i => (coordLp i).comp_measurePreserving measurePreserving_fst
  | .inr i => (coordLp i).comp_measurePreserving measurePreserving_snd

lemma av_base_coord (i : ι ⊕ ι) : av (base ι) (coordPair i) = 0 := by
  rw [av_eq ((coordLpPair i).integrable (by norm_num))]
  rcases i with i|i <;> simp only [coordPair, base]
  · rw [integral_fun_fst (fun x : ι → ℝ => x i), integral_white_coord, smul_zero]
  · rw [integral_fun_snd (fun x : ι → ℝ => x i), integral_white_coord, smul_zero]

lemma av_base_mul [DecidableEq ι] (i j : ι ⊕ ι) :
    av (base ι) (fun z => coordPair i z * coordPair j z) = if i = j then 1 else 0 := by
  rw [av_eq (show Integrable (fun z => _ * _) (base ι) from
    (coordLpPair i).integrable_mul (coordLpPair j))]
  rcases i with i|i <;> rcases j with j|j <;> simp only [coordPair, base]
  · rw [integral_fun_fst (fun x : ι → ℝ => x i * x j)]
    simp [integral_white_mul]
  · rw [integral_prod_mul (fun x : ι → ℝ => x i) (fun x : ι → ℝ => x j)]
    simp [integral_white_coord]
  · conv_lhs => enter [2, x]; rw [mul_comm]
    rw [integral_prod_mul (fun x : ι → ℝ => x j) (fun x : ι → ℝ => x i)]
    simp [integral_white_coord]
  · rw [integral_fun_snd (fun x : ι → ℝ => x i * x j)]
    simp [integral_white_mul]

lemma av_base_eq_sum [DecidableEq ι] (Q : QuadraticMap ℝ (Pair ι) U) :
    av (base ι) Q = ∑ i, Q (stdPair i) := by
  rw [← av_quad_of_moments (fun z i => coordPair i z) av_base_mul Q stdPair]
  simp_rw [stdPair_sum]

end GFrame
end OAI.NumberTheory.BSD
