module

public import OAI.Analysis.VectorCalculus.Identities
public import Mathlib.Analysis.InnerProductSpace.Symmetric
import OAI.Analysis.VectorCalculus.Intrinsic

/-!
# Irrotationality and symmetry of the spatial derivative
-/

namespace OAI.Analysis.VectorCalculus

public section

theorem transp_eq_iff_isSymmetric {d : ℕ} (A : Mat d d) :
    transp A = A ↔ A.toLinearMap.IsSymmetric := by
  have adj (u v : V d) : inner ℝ (transp A u) v = inner ℝ u (A v) := by
    simpa only [dot_eq_inner] using dot_transp A u v
  constructor
  · intro h u v
    rw [h] at adj
    exact adj u v
  · intro h
    exact ContinuousLinearMap.ext fun u => ext_inner_right ℝ fun v => (adj u v).trans (h u v).symm

theorem curl_eq_zero_iff_isSymmetric {u : V 3 → V 3} {x : V 3} :
    curl u x = 0 ↔ (fderiv ℝ u x).toLinearMap.IsSymmetric := by
  rw [curl_eq_zero_iff, transp_eq_iff_isSymmetric, jacobian_eq_fderiv]

end

end OAI.Analysis.VectorCalculus
