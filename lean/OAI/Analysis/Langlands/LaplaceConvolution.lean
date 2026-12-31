module

public import OAI.Analysis.Langlands.FourierBasic
public import Mathlib.Analysis.Convolution

/-!
# Laplace transform of a convolution
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped Real

namespace OAI.Analysis.Langlands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Convolution

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  (B : E →L[ℂ] F →L[ℂ] G) {f : ℝ → E} {g : ℝ → F} {z : ℂ}

lemma exp_smul_convolution (f : ℝ → E) (g : ℝ → F) (z : ℂ) :
    (fun x : ℝ ↦ exp (z * x) • (f ⋆[B] g) x) =
    (fun x : ℝ ↦ exp (z * x) • f x) ⋆[B] (fun x : ℝ ↦ exp (z * x) • g x) := by
  ext x
  unfold convolution
  rw [← integral_smul]
  simp only [map_smul, smul_apply, smul_smul, ← exp_add, ← mul_add, ofReal_sub,
    sub_add_cancel]

lemma LaplaceIntegrable.convolution (hf : LaplaceIntegrable f z) (hg : LaplaceIntegrable g z) :
    LaplaceIntegrable (f ⋆[B] g) z := by
  rw [LaplaceIntegrable, exp_smul_convolution]
  exact hf.integrable.integrable_convolution B hg.integrable

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

lemma laplace_convolution (hf : LaplaceIntegrable f z) (hg : LaplaceIntegrable g z) :
    laplace (f ⋆[B] g) z = B (laplace f z) (laplace g z) := by
  rw [laplace, exp_smul_convolution]
  exact integral_convolution B hf.integrable hg.integrable

lemma angFT_convolution (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    angFT (f ⋆[B] g) t = B (angFT f t) (angFT g t) :=
  laplace_convolution B ((laplaceIntegrable_I_mul t).2 hf) ((laplaceIntegrable_I_mul t).2 hg)

lemma laplace_mul_convolution {f g : ℝ → ℂ} (hf : LaplaceIntegrable f z)
    (hg : LaplaceIntegrable g z) :
    laplace (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) z = laplace f z * laplace g z :=
  laplace_convolution _ hf hg

lemma angFT_mul_convolution {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    angFT (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) t = angFT f t * angFT g t :=
  angFT_convolution _ hf hg t

end OAI.Analysis.Langlands
