import OAI.Geometry.Skein.FramedTube

/-!
Linear identifications of Euclidean product coordinates and determinant formulas control the
orientation of product charts.
-/

/-! ## Coordinate order conventions -/

namespace OAI.Geometry.Manifold.SupportedIsotopy

open scoped BigOperators _root_.Topology _root_.Manifold ContDiff
open Set Function
noncomputable section

abbrev SeamSpace := Skein.Euclidean 3

section Determinant

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

lemma det_prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (s : E →L[ℝ] E) (v : F →L[ℝ] F) :
    (s.prodMap v).det = s.det * v.det := LinearMap.det_prodMap _ _

lemma det_conj (e : E ≃L[ℝ] F) (s : E →L[ℝ] E) :
    (e.toContinuousLinearMap.comp (s.comp e.symm.toContinuousLinearMap)).det = s.det :=
  LinearMap.det_conj _ e.toLinearEquiv

end Determinant

def joinAxes (m n : ℕ) : (Skein.Euclidean m × Skein.Euclidean n) ≃L[ℝ] Skein.Euclidean (m+n) :=
  EuclideanSpace.finAddEquivProd.symm

def axisOne : Skein.Euclidean 1 ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv _ ℝ).trans (ContinuousLinearEquiv.funUnique _ ℝ ℝ)

def axes : Skein.Euclidean 2 ≃L[ℝ] ℝ × ℝ :=
  (joinAxes 1 1).symm.trans (axisOne.prodCongr axisOne)

lemma axes_apply (u : Skein.Euclidean 2) : axes u = (u 0, u 1) := rfl

@[simp] lemma axes_symm_zero (r s : ℝ) : axes.symm (r, s) 0 = r := by
  have h := congrArg Prod.fst (axes.apply_symm_apply (r, s)); rw [axes_apply] at h; exact h

@[simp] lemma axes_symm_one (r s : ℝ) : axes.symm (r, s) 1 = s := by
  have h := congrArg Prod.snd (axes.apply_symm_apply (r, s)); rw [axes_apply] at h; exact h

end

end OAI.Geometry.Manifold.SupportedIsotopy
