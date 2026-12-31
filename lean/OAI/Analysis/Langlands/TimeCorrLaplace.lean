module

public import OAI.Analysis.Langlands.TimeCorr
public import OAI.Analysis.Langlands.FourierBasic
import OAI.Analysis.Langlands.LaplaceConvolution

/-!
# Transform of a correlation
-/

@[expose] public section

namespace OAI.Analysis.Langlands

open MeasureTheory
open scoped ComplexConjugate

lemma LaplaceIntegrable.conj {f : ℝ → ℂ} {z : ℂ} (h : LaplaceIntegrable f z) :
    LaplaceIntegrable (fun x => conj (f x)) (conj z) := by
  rw [laplaceIntegrable_iff] at h ⊢
  exact ⟨Complex.continuous_conj.comp_aestronglyMeasurable h.1, by simpa using h.2⟩

variable {f g : ℝ → ℂ} {z : ℂ}

lemma LaplaceIntegrable.corr_neg (hf : LaplaceIntegrable f (-conj z)) :
    LaplaceIntegrable (fun x => conj (f (-x))) z := by
  apply laplaceIntegrable_comp_neg (f := fun x => conj (f x)) |>.mpr
  simpa using hf.conj

open Convolution in
private theorem corr_eq_conv (f g : ℝ → ℂ) :
    timeCorr f g = (fun x => conj (f (-x))) ⋆[ContinuousLinearMap.mul ℂ ℂ] g := by
  ext x : 1
  change (∫ y, conj (f y) * g (y+x)) = ∫ y, conj (f (-y)) * g (x-y)
  have h := laplace_comp_neg (fun y => conj (f y) * g (y+x)) 0
  simpa [laplace, sub_eq_add_neg, add_comm] using h.symm

lemma LaplaceIntegrable.timeCorr (hf : LaplaceIntegrable f (-conj z))
    (hg : LaplaceIntegrable g z) : LaplaceIntegrable (timeCorr f g) z := by
  rw [corr_eq_conv]
  exact LaplaceIntegrable.convolution _ hf.corr_neg hg

theorem laplace_timeCorr (hf : LaplaceIntegrable f (-conj z)) (hg : LaplaceIntegrable g z) :
    laplace (timeCorr f g) z = conj (laplace f (-conj z)) * laplace g z := by
  rw [corr_eq_conv, laplace_mul_convolution hf.corr_neg hg,
    laplace_conj (fun x => f (-x)), laplace_comp_neg]

theorem angFT_timeCorr (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    angFT (timeCorr f g) t = conj (angFT f t) * angFT g t := by
  have h : -conj (Complex.I*t) = Complex.I*t := by simp
  unfold angFT
  rw [laplace_timeCorr, h]
  · rw [h, laplaceIntegrable_I_mul]
    exact hf
  · rwa [laplaceIntegrable_I_mul]

end OAI.Analysis.Langlands
