module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Real Fourier transform

For use in tube continuation. We want to take Fourier transforms
in two variables. As in many applications to PDEs of even order,
we can conveniently use the partly symmetrized version (Hartley
transform) with kernel cos + sin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast.Hartley

set_option autoImplicit false

@[expose] public section
noncomputable section

open Real MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def cas (u : ℝ) : ℝ := cos u + sin u

lemma abs_cas (u : ℝ) : |cas u| ≤ 2 :=
  (abs_add_le ..).trans (by linarith [abs_cos_le_one u, abs_sin_le_one u])

lemma deriv (u : ℝ) : HasDerivAt cas (cas (-u)) u := by
  simpa only [cas, cos_neg, sin_neg, add_comm] using! (hasDerivAt_cos u).add (hasDerivAt_sin u)

lemma cd : ContDiff ℝ ∞ cas := contDiff_cos.add contDiff_sin

def K (x y : X) := cas (2 * π * ⟪x, y⟫)

lemma K_swap (x y : X) : K x y = K y x := by
  simp only [K, real_inner_comm]

lemma K_neg (x y : X) : K x (-y) = K (-x) y := by
  simp only [K, inner_neg_left, inner_neg_right]

lemma K_bound (x y : X) : |K x y| ≤ 2 := abs_cas _

lemma K_cd (x : X) : ContDiff ℝ ∞ (K x) :=
  cd.comp (contDiff_const.mul (innerSL ℝ x).contDiff)

lemma K_deriv (x y v : X) : fderiv ℝ (K x) y v = 2 * π * ⟪x, v⟫ * K (-x) y := by
  let L := (2*π) • innerSL ℝ x
  change fderiv ℝ (cas ∘ L) y v = L v * _
  rw [((deriv (L y)).comp_hasFDerivAt y L.hasFDerivAt).fderiv]
  simp [K, L]
  exact mul_comm ..

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Hartley transform using the volume of an inner product space. -/
def H (f : X → E) (x : X) := ∫ y, K x y • f y

variable {f g : X → E}

lemma integrand (hf : Integrable f) (x : X) :
    Integrable (fun y => K x y • f y) :=
  hf.bdd_smul 2 (K_cd x).continuous.aestronglyMeasurable
    (.of_forall fun y => K_bound x y)

lemma add (hf : Integrable f) (hg : Integrable g) (x : X) :
    H (f + g) x = H f x + H g x := by
  simp only [H, Pi.add_apply, smul_add]
  exact integral_add (integrand hf x) (integrand hg x)

lemma sub (hf : Integrable f) (hg : Integrable g) (x : X) :
    H (f - g) x = H f x - H g x := by
  simp only [H, Pi.sub_apply, smul_sub]
  exact integral_sub (integrand hf x) (integrand hg x)

lemma map [CompleteSpace E] [CompleteSpace F]
    (hf : Integrable f) (L : E →L[ℝ] F) (x : X) :
    H (L ∘ f) x = L (H f x) := by
  simpa only [map_smul] using! L.integral_comp_comm (integrand hf x)

/-- Transform of spatial derivative. -/
lemma diff (hf : Differentiable ℝ f) (x v : X)
    (hi : Integrable f) (hd : Integrable (fun y => fderiv ℝ f y v)) :
    H (fun y => fderiv ℝ f y v) x =
      -(2 * π * ⟪x, v⟫) • H f (-x) := by
  rw [H, integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable _
    (integrand hd x) (integrand hi x)
    (fun y _ => (K_cd x).differentiable (by simp) y)
    (fun y _ => hf y)]
  · simp only [K_deriv, mul_smul _ (K _ _), neg_smul, integral_smul, H]
  · simp only [K_deriv, mul_smul _ (K _ _)]
    exact (integrand hi (-x)).smul (2 * π * ⟪x,v⟫)

/-! ## Inversion -/

section
open scoped FourierTransform

private def a := (1 - Complex.I) / 2
private def b := (1 + Complex.I) / 2

private lemma coeff (x : ℝ) :
    Complex.exp (((-x : ℝ) : ℂ) * Complex.I) = a * cas x + b * cas (-x) := by
  rw [Complex.exp_mul_I]
  unfold a b cas
  simp only [Complex.ofReal_add, Complex.ofReal_sin, Complex.ofReal_cos,
    Complex.ofReal_neg, Complex.sin_neg, Complex.cos_neg]
  ring

private def mix (g : X → ℂ) (x : X) := a * g x + b * g (-x)

variable {h : X → ℂ}

private lemma int_mix (ih : Integrable h) : Integrable (mix h) :=
  (ih.const_mul _).add (ih.comp_neg.const_mul _)

private lemma transform (ih : Integrable h) : 𝓕 h = mix (H h) := by
  funext x
  rw [fourier_eq', mix, H, H, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrand ih x).const_mul _) ((integrand ih (-x)).const_mul _)]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  dsimp only
  rw [smul_eq_mul, real_inner_comm x, neg_mul, neg_mul, coeff, add_mul]
  simp [K, Complex.real_smul, mul_assoc]

private lemma mix_comm (ih : Integrable h) : H (mix h) = mix (H h) := by
  funext x
  rw [mix, H, H, H, ← integral_const_mul, ← integral_const_mul,
    ← integral_neg_eq_self (fun y => b * (K (-x) y • h y)),
    ← integral_add ((integrand ih x).const_mul _) (((integrand ih (-x)).const_mul _).comp_neg)]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  simp only [mix, K_neg, neg_neg, Complex.real_smul]
  ring

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private lemma twice (x : X) : mix (mix h) (-x) = h x := by
  simp only [mix, a, b, neg_neg]
  linear_combination ((h (-x) - h x) / 2) * Complex.I_sq

private lemma inv (ih : Integrable h) (hh : Integrable (H h)) {x : X}
    (hc : ContinuousAt h x) : H (H h) x = h x := by
  have l : Integrable (𝓕 h) := (transform ih).symm ▸ int_mix hh
  have := ih.fourierInv_fourier_eq l hc
  rwa [Real.fourierInv_eq_fourier_neg, transform ih, transform (int_mix hh),
    mix_comm hh, twice] at this

end

theorem inversion [CompleteSpace E] (hi : Integrable f) (hh : Integrable (H f)) {x : X}
    (hc : ContinuousAt f x) : H (H f) x = f x := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro l
  apply Complex.ofReal_injective
  let L := Complex.ofRealCLM.comp l
  change L (H (H f) x) = (L ∘ f) x
  have e : H (L ∘ f) = L ∘ H f := funext (map hi L)
  rw [← map hh, ← e]
  refine inv (h := L ∘ f) (L.integrable_comp hi) ?_ (L.continuous.continuousAt.comp hc)
  rw [e]
  exact L.integrable_comp hh

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Fast.Hartley
