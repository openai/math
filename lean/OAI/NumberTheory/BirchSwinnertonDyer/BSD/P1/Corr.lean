module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.HS
import OAI.NumberTheory.BirchSwinnertonDyer.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Correlation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Inversion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Fourier
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Inversion for the correlation

For real tests of bounded variation, express the correlation with a central law
as an absolutely convergent integral of matrix Fourier pairings.
This includes Plancherel for these tests.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Common MeasureTheory
open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius BigOperators Real

variable {G : Type} [Group G]

variable [Finite G]

/-- Plancherel with a central label shift. -/
lemma central_plancherel {L : Law G} (hL : L.IsCentral) (F H : G → ℂ) :
    L.expect (fun a ↦ (Law.uniform G).expect fun g ↦ H (a * g) * conj (F g)) =
      ∑ r : Irr G, L.expect r.char * (r.fourier H * (r.fourier F)ᴴ).trace := by
  let := Fintype.ofFinite G
  have h (a : G) : (Law.uniform G).expect (fun g ↦ H (a * g) * conj (F g)) =
      ∑ r : Irr G, ↑r.d * (r.fourier H * r.matrix a * (r.fourier F)ᴴ).trace := by
    simpa [Irr.fourier_mul_left, Law.expect_uniform, Nat.card_eq_fintype_card,
      Complex.real_smul, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
      using (Irr.plancherel (fun g ↦ H (a * g)) F).symm
  simp_rw [h]
  rw [Law.expect_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  trans ↑r.d * (r.fourier H * L.expect r.matrix * (r.fourier F)ᴴ).trace
  · simp only [Law.expect_eq, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
      mul_left_comm (r.d : ℂ)]
  rw [r.expect_matrix hL, Matrix.mul_smul, mul_one, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ (NeZero.ne _)]

private def HasLaplace (f : ℝ → ℝ) (z v : ℂ) : Prop :=
  Integrable (fun x : ℝ ↦ Complex.exp (z * x) * ↑(f x)) ∧ laplace (fun x ↦ f x) z = v

private lemma hasLaplace_expect {ι : Type} [Finite ι] (L : Law ι)
    {f : ι → ℝ → ℝ} {z : ℂ} {v : ι → ℂ} (h : ∀ i, HasLaplace (f i) z (v i)) :
    HasLaplace (fun x ↦ L.expect (fun i ↦ f i x)) z (L.expect v) := by
  let := Fintype.ofFinite ι
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun x : ℝ ↦ (L i : ℂ) * (Complex.exp (z * x) * f i x)) :=
    (h i).1.const_mul _
  simp only [HasLaplace, laplace, Law.expect_eq, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    mul_left_comm (Complex.exp _) (↑(L _) : ℂ)]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, ← (h i).2]
  rfl

private lemma hasLaplace_corr {f h : ℝ → ℝ} {z : ℂ}
    (hf : Integrable (fun x : ℝ ↦ Complex.exp (-z * x) * f x))
    (hh : Integrable (fun x : ℝ ↦ Complex.exp (z * x) * h x)) :
    HasLaplace (fun w ↦ ∫ x, f x * h (x + w)) z
      (laplace (fun x ↦ h x) z * conj (laplace (fun x ↦ f x) (-conj z))) := by
  let F := fun x : ℝ ↦ Complex.exp (-z * x) * f x
  let H := fun x : ℝ ↦ Complex.exp (z * x) * h x
  have he : (fun w : ℝ ↦ Complex.exp (z * w) * (↑(∫ x, f x * h (x + w)) : ℂ)) =
      convolution (fun x ↦ F (-x)) H (ContinuousLinearMap.mul ℝ ℂ) volume := by
    funext w
    rw [← integral_complex_ofReal, ← integral_const_mul, convolution,
      ← integral_neg_eq_self]
    congr 1
    ext1 x
    rw [Complex.ofReal_mul, show -x + w = w - x by ring]
    change _ = F (-x) * H (w - x)
    rw [show z * ↑w = -z * ↑(-x) + z * ↑(w - x) by push_cast; ring, Complex.exp_add]
    dsimp [F, H]
    ring
  rw [← laplace_ofReal_conj, map_neg, starRingEnd_self_apply]
  rw [HasLaplace, laplace, he]
  refine ⟨hf.comp_neg.integrable_convolution _ hh, ?_⟩
  rw [integral_convolution _ hf.comp_neg hh, integral_neg_eq_self F, mul_comm]
  rfl

namespace BVTest

variable {f h : G → ℝ → ℝ}

lemma laplace_corr (hf : BVTest f) (hh : BVTest h) {L : Law G}
    (hL : L.IsCentral) (s : ℂ) :
    laplace (fun w ↦ corr L f h w) (s - 1 / 2) =
      ∑ r : Irr G, L.expect r.char *
        (fourier r h s * (fourier r f (1 - conj s))ᴴ).trace := by
  unfold fourier fourierC
  rw [← central_plancherel hL, show 1 - conj s - 1 / 2 = -conj (s - 1 / 2) by simp [map_ofNat]; ring]
  exact (hasLaplace_expect L fun a ↦ hasLaplace_expect (Law.uniform G) fun g ↦
    hasLaplace_corr ((hf.ofReal.cexp_mul _).integrable g)
      ((hh.ofReal.cexp_mul _).integrable (a * g))).2

lemma laplace_corr_center (hf : BVTest f) (hh : BVTest h) {L : Law G}
    (hL : L.IsCentral) (y : ℝ) :
    laplace (fun w ↦ corr L f h w) (Complex.I * y) =
      ∑ r : Irr G, L.expect r.char *
        (fourier r h (center y) * (fourier r f (center y))ᴴ).trace := by
  rw [show Complex.I * y = center y - 1 / 2 by unfold center; ring, hf.laplace_corr hh hL,
    show 1 - conj (center y) = center y by simp [center, map_ofNat]; ring]

lemma integrable_fourier_norm_sq (hf : BVTest f) (r : Irr G) :
    Integrable (fun y ↦ ‖fourier r f (center y)‖ ^ 2) := by
  obtain ⟨C, _, hC⟩ := hf.fourier_center_bound r
  have b : Integrable (fun y : ℝ ↦ C ^ 2 * (1 + ‖y‖) ^ (- (2 : ℝ))) :=
    (integrable_one_add_norm (by simp)).const_mul _
  apply b.mono' ((hf.continuous_fourier_center r).norm.pow 2).aestronglyMeasurable
  filter_upwards with y
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv, ← div_pow,
    Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
  gcongr
  exact hC y

open scoped HilbertSchmidt in
lemma integrable_fourier_pair (hf : BVTest f) (hh : BVTest h) (r : Irr G) :
    Integrable (fun y ↦ (fourier r h (center y) * (fourier r f (center y))ᴴ).trace) := by
  apply ((hf.integrable_fourier_norm_sq r).add (hh.integrable_fourier_norm_sq r)).mono'
  · exact ((hf.continuous_fourier_center r).inner
      (hh.continuous_fourier_center r)).aestronglyMeasurable
  · filter_upwards with y
    rw [Pi.add_apply]
    apply (norm_trace_mul_conjTranspose_le ..).trans
    nlinarith [sq_nonneg (‖fourier r f (center y)‖ - ‖fourier r h (center y)‖)]

lemma integrable_cexp_fourier_pair (hf : BVTest f) (hh : BVTest h) (r : Irr G) (w : ℝ) :
    Integrable (fun y : ℝ ↦ Complex.exp (-Complex.I * y * w) *
      (fourier r h (center y) * (fourier r f (center y))ᴴ).trace) := by
  apply (hf.integrable_fourier_pair hh r).bdd_mul (c := 1) (by fun_prop)
  filter_upwards with y
  simp [Complex.norm_exp]

/-- Inversion for correlations with a central label shift. -/
lemma corr_formula (hf : BVTest f) (hh : BVTest h) {L : Law G}
    (hL : L.IsCentral) (w : ℝ) :
    (corr L f h w : ℂ) = ∑ r : Irr G, L.expect r.char *
      (∫ y : ℝ, Complex.exp (-Complex.I * y * w) *
        (fourier r h (center y) * (fourier r f (center y))ᴴ).trace) / (2 * π) := by
  have hi : Integrable (fun y : ℝ ↦ laplace (fun x ↦ corr L f h x) (Complex.I * y)) := by
    simp_rw [hf.laplace_corr_center hh hL]
    exact integrable_finsetSum _ fun r _ ↦ (hf.integrable_fourier_pair hh r).const_mul _
  rw [← laplace_inversion (f := fun x ↦ corr L f h x) (hf.integrable_corr hh L).ofReal hi
    (hf.continuous_corr hh L).continuousAt.ofReal]
  simp_rw [hf.laplace_corr_center hh hL, Finset.mul_sum,
    mul_left_comm (Complex.exp _) (L.expect _)]
  rw [integral_finsetSum, Finset.sum_div]
  · simp_rw [integral_const_mul]
  · exact fun r _ ↦ (hf.integrable_cexp_fourier_pair hh r w).const_mul _

lemma corr_formula_diag (hf : BVTest f) {L : Law G} (hL : L.IsCentral) (w : ℝ) :
    (corr L f f w : ℂ) = ∑ r : Irr G, L.expect r.char *
      (∫ y : ℝ, Complex.exp (-Complex.I * y * w) *
        (‖fourier r f (center y)‖ ^ 2 : ℝ)) / (2 * π) := by
  rw [hf.corr_formula hf hL]
  simp_rw [trace_mul_conjTranspose]

/-- Plancherel for real BV tests. -/
lemma plancherel (hf : BVTest f) :
    l2Sq f = ∑ r : Irr G, r.d * (∫ y : ℝ, ‖fourier r f (center y)‖ ^ 2) / (2 * π) := by
  classical
  have hL : (Law.point (1 : G)).IsCentral := fun x g ↦ by
    simp [Law.point_apply, mul_inv_eq_one]
  apply Complex.ofReal_injective
  rw [← corr_point_one, hf.corr_formula_diag hL]
  simp [← integral_complex_ofReal]

end BVTest
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
