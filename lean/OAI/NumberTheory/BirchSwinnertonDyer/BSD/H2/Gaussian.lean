module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Shape
public import Mathlib.Probability.Distributions.Gaussian.Real


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT ProbabilityTheory MeasureTheory Set

theorem gaussian_tail_first (t : ℝ) :
    (∫ x in Ici t, x ∂gaussianReal 0 1) = gaussianPDFReal 0 1 t := by
  let f := gaussianPDFReal 0 1
  let c := (Real.sqrt (2 * Real.pi))⁻¹
  have e : f = fun x => c * Real.exp (-(1/2) * x^2) := by
    funext x
    simp only [f,c,gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
    ring_nf
  have der (x : ℝ) : HasDerivAt (-f) (f x * x) x := by
    rw [e]
    have h := ((((hasDerivAt_id' x).pow 2).const_mul (-(1/2))).exp.const_mul c).neg
    convert! h using 1
    norm_num
    ring
  have int : IntegrableOn (fun x => f x * x) (Ioi t) := by
    rw [e]
    refine Integrable.integrableOn ?_
    convert (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)).const_mul c using 1
    funext; ring
  calc
    _ = ∫ x in Ici t, f x * x := by
      rw [← integral_indicator measurableSet_Ici, integral_gaussianReal_eq_integral_smul one_ne_zero,
        ← integral_indicator measurableSet_Ici]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp [indicator,f]
    _ = _ := by
      rw [integral_Ici_eq_integral_Ioi,integral_Ioi_of_hasDerivAt_of_tendsto' (m:=0)
        (fun x _ => der x) int]
      · simp [f]
      · exact tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ => der x) int
          (integrable_gaussianPDFReal 0 1).neg.integrableOn

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
    [Zero X] [Based X] [CAT0 X] [IsCone X]

theorem gaussian_normalize {x : X} {σ : ℝ} (hσ : 0 < σ)
    (law : disp 0 x = gaussianReal 0 (σ ^ 2).toNNReal) :
    disp 0 (scale σ⁻¹ x) = gaussianReal 0 1 := by
  rw [disp_scale_right (by positivity),law,gaussianReal_map_const_mul,mul_zero]
  congr 1
  ext
  simp [Real.coe_toNNReal _ (sq_nonneg σ),hσ.ne']

variable [CompleteSpace X] [Tight X]

namespace IsExpense
open _root_.Filter Filter
variable {g : X → WithTop ℝ} {slope : ℝ}

theorem gaussian_threshold (H : IsExpense g slope) (x : X) (σ : ℝ)
    (hσ : 0 < σ) (hx : dist 0 x = σ)
    (law : disp 0 x = gaussianReal 0 (σ ^ 2).toNNReal)
    (law_reply : ∀ a : ℝ, 0 ≤ a →
      let p := reply g (scale a x)
      disp 0 p = gaussianReal 0 (dist 0 p ^ 2).toNNReal)
    (t : ℝ) :
    g (threshold t x).val = (gaussianPDFReal 0 1 (t/σ) / σ).toNNReal • g x := by
  have hp := gaussianPDFReal_pos 0 1 (t/σ) one_ne_zero
  have hi : 0 < σ⁻¹ := by positivity
  rw [show threshold t x = threshold (t/σ) (scale σ⁻¹ x) by
    rw [threshold_scale _ hi]; congr 1; field_simp]
  conv_rhs =>
    rw [div_eq_mul_inv _ σ, Real.toNNReal_mul hp.le, mul_smul, ← H.map_scale hi.le]
  apply H.shape _ _ _ hp
  · rw [dist_zero_scale hi.le,hx,inv_mul_cancel₀ hσ.ne']
  · filter_upwards [eventually_ge_atTop 0] with n hn
    intro hr
    rw [gaussian_normalize hσ law, radial]
    apply gaussian_normalize hr
    rw [radius,scale_scale hn hi.le]
    exact law_reply _ (mul_nonneg hn hi.le)
  · rw [gaussian_normalize hσ law,gaussian_tail_first]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.IsExpense
