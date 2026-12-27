module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Linear algebra in dimension two
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.GaleTwo

open Module Polynomial

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M] [Module.Finite k M]
  (f : End k M)

lemma charpoly_two (h : finrank k M = 2) :
    f.charpoly = X ^ 2 - C (LinearMap.trace k M f) * X + C (LinearMap.det f) := by
  let b := finBasisOfFinrankEq _ _ h
  rw [← LinearMap.charpoly_toMatrix f b, Matrix.charpoly_fin_two, LinearMap.det_toMatrix,
    LinearMap.trace_eq_matrix_trace k b]

lemma trace_of_eigen (h : finrank k M = 2) {x : M} (hx : x ≠ 0)
    (a b : k) (ha : a ≠ 0) (he : f x = a • x) (hd : LinearMap.det f = a*b) :
    LinearMap.trace k M f = a + b := by
  have hr : f.HasEigenvalue a := by
    change f.eigenspace a ≠ ⊥
    intro e
    have : x ∈ f.eigenspace a := End.mem_eigenspace_iff.mpr he
    rw [e] at this
    exact hx this
  rw [End.hasEigenvalue_iff_isRoot_charpoly, charpoly_two _ h, hd, IsRoot.def,
    eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X, eval_C] at hr
  apply mul_right_cancel₀ ha
  rw [add_mul, ← sq, mul_comm b]
  exact (sub_eq_zero.mp (by rwa [add_sub_right_comm])).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.GaleTwo
