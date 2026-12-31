module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate

/-!
# Uniqueness of a pocket normal basis

A Jacobian supplied by Weyl coordinates preserves the flag (... axial,
fiber, tangent, active) at a crossing of the equator. Thus when matching
tests there, we can switch between geometric coordinates and an
algebraic prescription of the orthonormal basis.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Meridian

set_option autoImplicit false

public section
noncomputable section

open Matrix

variable {R : Type} [Field R]

private def order : Fin 4 → ℕ := ![2,3,0,1]

private def sig : Fin 4 → R := ![-1,1,1,1]

private lemma sq_sig : ∀ k, (sig k : R) * sig k = 1
  | 0 => (neg_mul_neg _ _).trans (one_mul _)
  | 1 | 2 | 3 => one_mul _

private lemma mink_eq : (mink : Mat R) = diagonal sig := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma gram {g M : Mat R} (h : Mᵀ * g * M = mink) :
    M * diagonal sig * Mᵀ = g⁻¹ := by
  have w : (diagonal sig * (Mᵀ * g)) * M = 1 := by
    rw [mul_assoc, h, mink_eq, diagonal_mul_diagonal, funext sq_sig, diagonal_one]
  exact (inv_eq_left_inv (by simpa only [mul_assoc] using _root_.mul_eq_one_comm.mp w)).symm

private lemma gram_sum {g M : Mat R} (h : Mᵀ * g * M = mink) (i j : Fin 4) :
    ∑ k, M i k * sig k * M j k = g⁻¹ i j := by
  rw [← gram h, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply]

private def Flag (M : Mat R) : Prop :=
  ∀ i j, i ≠ j → order i ≤ order j → M i j = 0

private lemma flag {M : Mat R} (z : ∀ i, i ≠ 1 → M i 1 = 0)
    (xt : M 2 0 = 0) (yt : M 3 0 = 0) (xy : M 2 3 = 0) : Flag M := by
  intro i j
  fin_cases i <;> fin_cases j <;> intro hn h <;>
    first | exact z _ hn | exact xt | exact yt | exact xy | exact (hn rfl).elim
          | exact False.elim ((by decide : ¬ _ ≤ _) h)

private lemma uniqueness [LinearOrder R] [IsStrictOrderedRing R]
    {g M N : Mat R} (hM : Mᵀ * g * M = mink) (hN : Nᵀ * g * N = mink)
    (m : Flag M) (n : Flag N) (p : ∀ i, 0 < M i i) (q : ∀ i, 0 < N i i) : M = N := by
  suffices h : ∀ j i, M i j = N i j from Matrix.ext (fun i j => h j i)
  refine fun j => (measure order).wf.induction (C := fun j => ∀ i, M i j = N i j) j ?_
  intro j ih
  have h (i : Fin 4) : M i j * M j j = N i j * N j j := by
    have e := (gram_sum hM i j).trans (gram_sum hN i j).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at e
    have nz : (sig j : R) ≠ 0 := left_ne_zero_of_mul_eq_one (sq_sig j)
    apply mul_right_cancel₀ nz
    rw [mul_right_comm _ (M j j), mul_right_comm _ (N j j)]
    refine (add_right_cancel (e.trans (congrArg (_ + ·) (Finset.sum_congr rfl ?_))))
    intro k hk
    obtain h | h := lt_or_ge (order k) (order j)
    · rw [ih k h, ih k h]
    · have ne := (Finset.mem_erase.mp hk).1.symm
      rw [m _ _ ne h, n _ _ ne h, mul_zero, mul_zero]
  have d : M j j = N j j := (sq_eq_sq₀ (p j).le (q j).le).mp (by rw [sq, sq, h])
  intro i
  exact mul_right_cancel₀ (q j).ne' ((congrArg (_ * ·) d.symm).trans (h i))

open ZoomCalc

lemma ortho_unique [Zoom] [OrthoTheory] {g M : Mat K} (h : Close g)
    (b : Mᵀ * g * M = mink) (d : ∀ i, 0 < M i i)
    (z : ∀ i, i ≠ 1 → M i 1 = 0)
    (xt : M 2 0 = 0) (yt : M 3 0 = 0) (xy : M 2 3 = 0) :
    M = ortho g := by
  have o := OrthoTheory.isOrtho h
  refine uniqueness b o.basis (flag z xt yt xy)
    (flag o.ez o.et_x o.et_y o.ey) d fun i => ?_
  have hi := (abs_le.mp (o.bound i i)).1
  rw [one_apply_eq] at hi
  exact lt_of_lt_of_le (by norm_num) (le_sub_iff_add_le.mp hi)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Meridian
