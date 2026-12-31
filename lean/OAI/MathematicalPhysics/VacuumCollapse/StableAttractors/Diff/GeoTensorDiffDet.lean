module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffBasic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Jacobi formula for a derivation -/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff

set_option autoImplicit false

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- First-order expansion with polynomial remainder. -/
theorem det_expansion {A B : Matrix ι ι R} (h : A * B = 1) (H : Matrix ι ι R) :
    ∃ p : Polynomial R, ∀ t : R,
      (A + t • H).det = A.det * (1 + (∑ i, (B * H) i i) * t + p.eval t * t^2) := by
  have ha (t : R) : A + t • H = A * (1 + t • (B * H)) := by
    rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, h, one_mul]
  simp_rw [ha, Matrix.det_mul]
  exact ⟨_, fun t => congrArg (A.det * ·) (Matrix.det_one_add_smul t (B * H))⟩

open scoped DualNumber
open TrivSqZeroExt

set_option backward.isDefEq.respectTransparency.types false in
private def jetRingHom (δ : Derivation ℚ R R) : R →+* R[ε] where
  toFun a := ⟨a, δ a⟩
  map_one' := ext rfl δ.map_one_eq_zero
  map_zero' := ext rfl (map_zero δ)
  map_add' a b := ext rfl (map_add δ a b)
  map_mul' a b := by
    refine ext rfl ?_
    simp only [DualNumber.snd_mul, fst_mk, snd_mk, Derivation.leibniz, smul_eq_mul]
    rw [mul_comm b]

set_option backward.isDefEq.respectTransparency.types false in
theorem deriv_det (δ : Derivation ℚ R R) {A B : Matrix ι ι R} (h : A * B = 1) :
    δ A.det = A.det * ∑ i, ∑ j, B i j * δ (A j i) := by
  -- Apply a + εδa and compare ε coefficients.
  let f := jetRingHom δ
  let g := inlHom R R
  let H := A.map δ
  have he : f.mapMatrix A = g.mapMatrix A + (ε : R[ε]) • g.mapMatrix H := by
    ext i j
    all_goals simp [f, g, H, jetRingHom]
  have h0 : g.mapMatrix A * g.mapMatrix B = 1 := by rw [← map_mul, h, map_one]
  obtain ⟨p, hp⟩ := det_expansion h0 (g.mapMatrix H)
  have hf := f.map_det A
  rw [he, hp, DualNumber.eps_pow_two, mul_zero, add_zero, ← g.map_det, ← map_mul] at hf
  simpa [f, g, H, jetRingHom, fst_sum, Matrix.mul_apply] using congrArg snd hf

theorem deriv_metric_det (δ : Derivation ℚ R R)
    {g gi : ι → ι → R} (hg : Pair g gi) :
    δ (Matrix.of g).det = (Matrix.of g).det * ∑ i, ∑ j, gi i j * δ (g i j) := by
  have h : Matrix.of g * Matrix.of gi = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, hg.mul, Matrix.one_apply]
  rw [deriv_det δ h]
  exact congrArg _ (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by rw [hg.symm i j]; rfl)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff
