import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Polynomials of degree at most five give a finite-dimensional family of perturbations. For a fixed
weight and parametrization, the value and derivative at a point depend linearly on the polynomial
coefficients.
-/

/-! ## Parameters for general position -/

namespace OAI.Analysis.Transversality.JetInterpolation

set_option maxRecDepth 8000
open scoped ContDiff _root_.Topology
open Set Function Filter
noncomputable section

abbrev FirstJet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ × (E →L[ℝ] ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def firstJet (f : E → ℝ) (x : E) : FirstJet E := (f x, fderiv ℝ f x)

section
variable {f g : E → ℝ} {x : E}

lemma firstJet_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    firstJet (fun y => f y + g y) x = firstJet f x + firstJet g x :=
  Prod.ext rfl (fderiv_add hf hg)

lemma firstJet_const_smul (hf : DifferentiableAt ℝ f x) (r : ℝ) :
    firstJet (fun y => r • f y) x = r • firstJet f x :=
  Prod.ext rfl (fderiv_fun_const_smul hf r)

lemma firstJet_mul_of_zero (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (a : f x = 0) (b : g x = 0) :
    firstJet (fun y => f y * g y) x = 0 := by
  simp [firstJet, a, b, fderiv_fun_mul hf hg]

def divideJet (s e : FirstJet E) : FirstJet E :=
  ⟨e.1/s.1, s.1⁻¹ • (e.2 - (e.1/s.1) • s.2)⟩

lemma firstJet_mul_of_divideJet (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (a : f x ≠ 0) {e : FirstJet E} (b : firstJet g x = divideJet (firstJet f x) e) :
    firstJet (fun y => f y * g y) x = e := by
  apply Prod.ext
  · have h := congrArg Prod.fst b
    simp [firstJet, divideJet] at h
    change f x * g x = e.1
    rw [h, mul_div_cancel₀ _ a]
  · change fderiv ℝ (fun y => f y * g y) x = _
    simp [divideJet, firstJet] at b
    rw [fderiv_fun_mul hf hg, b.2, b.1]
    rw [smul_inv_smul₀ a, sub_add_cancel]

end

variable (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]

abbrev AffineIndex :=
  Fin (Module.finrank ℝ (ℝ × W →ₗ[ℝ] ℝ))

/-- Degree ≤ five. -/
abbrev QuinticCoeffs := ((Fin 5 → AffineIndex W) → ℝ)

variable [FiniteDimensional ℝ W]

def affineBasis := Module.finBasis ℝ (ℝ × W →ₗ[ℝ] ℝ)

variable {W}

def eval (q : QuinticCoeffs W) (v : W) : ℝ :=
  ∑ u : Fin 5 → AffineIndex W, q u * ∏ i, affineBasis W (u i) (1, v)

lemma contDiff_eval :
    ContDiff ℝ ∞ (fun z : QuinticCoeffs W × W => eval z.1 z.2) := by
  have h : ContDiff ℝ ∞ (fun z : QuinticCoeffs W × W => ((1 : ℝ), z.2)) :=
    contDiff_const.prodMk contDiff_snd
  exact ContDiff.sum (fun u _ =>
    ((contDiff_apply ℝ ℝ u).comp contDiff_fst).mul (contDiff_prod (fun i _ =>
      ((affineBasis W (u i)).toContinuousLinearMap.contDiff.comp h))))

def evalLinearMap (v : W) : QuinticCoeffs W →ₗ[ℝ] ℝ where
  toFun q := eval q v
  map_add' _ _ := by simp [eval,add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [eval, Finset.mul_sum, mul_assoc]

lemma exists_coeffs_prod (w : Fin 5 → ℝ × W →ₗ[ℝ] ℝ) :
    ∃ q, ∀ v, eval q v = ∏ i, w i (1, v) := by
  let c := fun i j => (affineBasis W).repr (w i) j
  refine ⟨fun u => ∏ i, c i (u i), fun v => ?_⟩
  unfold eval
  calc
    _ = ∏ i, ∑ j, c i j * affineBasis W j (1, v) := by
      rw [Fintype.prod_sum]; simp [Finset.prod_mul_distrib]
    _ = _ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have h := DFunLike.congr_fun ((affineBasis W).sum_repr (w i)) (1, v)
      rw [LinearMap.sum_apply] at h; exact h

lemma contDiff_eval_right (q : QuinticCoeffs W) : ContDiff ℝ ∞ (eval q) :=
  contDiff_eval.comp (contDiff_const.prodMk contDiff_id)

lemma exists_coeffs_double_zeros (a b c : ℝ × W →L[ℝ] ℝ) :
    ∃ q, ∀ v, eval q v = (a (1, v) * b (1, v)) ^ 2 * c (1, v) := by
  obtain ⟨q, h⟩ := exists_coeffs_prod
    (w := ![a.toLinearMap, b.toLinearMap, a.toLinearMap, b.toLinearMap, c.toLinearMap])
  refine ⟨q, fun v => ?_⟩
  rw [h]
  simp [Fin.prod_univ_succ, Matrix.cons_val_succ]
  ring

def affine (a : ℝ) (L : W →L[ℝ] ℝ) : ℝ × W →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst .. + L.comp (ContinuousLinearMap.snd ..)

lemma exists_separating_affine {x y : W} (ne : x ≠ y) :
    ∃ L : ℝ × W →L[ℝ] ℝ, L (1, x) ≠ 0 ∧ L (1, y) = 0 := by
  let B := Module.finBasis ℝ W
  have u : ∃ i, B.repr x i ≠ B.repr y i := by
    by_contra! h
    exact ne (B.repr.injective (DFunLike.ext _ _ h))
  obtain ⟨i, h⟩ := u
  let C := LinearMap.toContinuousLinearMap (B.coord i)
  have d : C x ≠ C y := h
  refine ⟨affine (-C y) C, ?_, ?_⟩
  · simpa [affine, neg_add_eq_zero] using d.symm
  simp [affine]

lemma exists_affine_of_jet {x} {ι : E → W}
    (h : DifferentiableAt ℝ ι x)
    (d : Injective (fderiv ℝ ι x))
    (e : FirstJet E) :
    ∃ c : ℝ × W →L[ℝ] ℝ, firstJet (fun y => c (1, ι y)) x = e := by
  obtain ⟨r, dr⟩ := (fderiv ℝ ι x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr d)
  let L := e.2.comp (r.toContinuousLinearMap)
  let a := e.1 - L (ι x)
  let c := affine a L
  refine ⟨c, Prod.ext ?_ ?_⟩
  · change a * 1 + L (ι x) = e.1
    rw [mul_one]; exact sub_add_cancel _ _
  · have H : HasFDerivAt (fun y => c (1, ι y))
        (c.comp ((0 : E →L[ℝ] ℝ).prod (fderiv ℝ ι x))) x :=
      c.hasFDerivAt.comp x ((hasFDerivAt_const ..).prodMk h.hasFDerivAt)
    rw [firstJet, H.fderiv]
    dsimp only
    ext v
    change a * 0 + e.2 (r (fderiv ℝ ι x v)) = _
    rw [mul_zero, zero_add]
    exact congrArg _ (show r (fderiv ℝ ι x v) = v from DFunLike.congr_fun dr v)

variable (x : E) (ι : E → W)
    (w : E → ℝ) (s : DifferentiableAt ℝ w x)
    (v : DifferentiableAt ℝ ι x)

def weightedEval (q : QuinticCoeffs W) (w : ℝ) (y : W) := w * (eval q y)

def weightedJet (q : QuinticCoeffs W) :=
  firstJet (fun y => weightedEval q (w y) (ι y)) x

lemma weightedEval_add (p q : QuinticCoeffs W) (r y) :
    weightedEval (p+q) r y = weightedEval p r y + weightedEval q r y :=
  (congrArg (r * ·) ((evalLinearMap y).map_add p q)).trans (mul_add ..)

lemma weightedEval_smul (u : ℝ) (p : QuinticCoeffs W) (r y) :
    weightedEval (u • p) r y = u • weightedEval p r y :=
  (congrArg (r * ·) ((evalLinearMap y).map_smul u p)).trans (mul_left_comm ..)

def jetLinearMap (s : DifferentiableAt ℝ w x)
    (v : DifferentiableAt ℝ ι x) :
    QuinticCoeffs W →ₗ[ℝ] FirstJet E :=
  have t (q : QuinticCoeffs W) : DifferentiableAt ℝ (fun y => weightedEval q (w y) (ι y)) x :=
    s.mul (((contDiff_eval_right q).differentiable (by simp)).differentiableAt.comp x v)
  { toFun := weightedJet x ι w
    map_add' := fun p q => by
      simp only [weightedJet, weightedEval_add]
      exact firstJet_add (t p) (t q)
    map_smul' := fun u q => by
      simp only [weightedJet, weightedEval_smul]
      exact firstJet_const_smul (t q) u }

end

end OAI.Analysis.Transversality.JetInterpolation
