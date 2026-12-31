module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! # Matrix estimates (componentwise sup norm) -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat

set_option autoImplicit false

variable {d e f : ℕ}

lemma norm_entry_le (A : Mat d e) (i : Fin d) (j : Fin e) :
    ‖A i j‖ ≤ ‖A‖ :=
  (norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)

lemma norm_le {A : Mat d e} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, ‖A i j‖ ≤ c) : ‖A‖ ≤ c :=
  (pi_norm_le_iff_of_nonneg hc).mpr fun i => (pi_norm_le_iff_of_nonneg hc).mpr (h i)

lemma norm_tp_le (A : Mat d e) : ‖A.tp‖ ≤ ‖A‖ :=
  norm_le (norm_nonneg _) (fun i j => norm_entry_le A j i)

lemma norm_tp (A : Mat d e) : ‖A.tp‖ = ‖A‖ :=
  le_antisymm (norm_tp_le _) (norm_tp_le A.tp)

private lemma nsum (F : Fin d → ℝ) {b : ℝ} (h : ∀ i, ‖F i‖ ≤ b) :
    ‖∑ i, F i‖ ≤ d * b := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    norm_sum_le_of_le Finset.univ (fun i _ => h i)

lemma norm_tr_le (A : Mat d) : ‖A.tr‖ ≤ d * ‖A‖ :=
  nsum _ (fun _ => norm_entry_le ..)

lemma norm_mv_le (A : Mat d e) (x : X e) : ‖A.mv x‖ ≤ e * (‖A‖ * ‖x‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => nsum _ fun j => ?_
  exact (norm_mul_le ..).trans (mul_le_mul (norm_entry_le ..) (norm_le_pi_norm ..)
    (norm_nonneg _) (norm_nonneg _))

lemma norm_mm_le (A : Mat d e) (B : Mat e f) :
    ‖A.mm B‖ ≤ e * (‖A‖ * ‖B‖) := by
  refine norm_le (by positivity) fun i j => nsum _ fun k => ?_
  exact (norm_mul_le ..).trans (mul_le_mul (norm_entry_le ..) (norm_entry_le ..)
    (norm_nonneg _) (norm_nonneg _))

lemma norm_bil_le (A : Mat d e) (x : X d) (y : X e) :
    ‖A.bil x y‖ ≤ d * e * (‖A‖ * ‖x‖ * ‖y‖) := by
  rw [mul_assoc]
  refine nsum _ fun i => nsum _ fun j => ?_
  rw [norm_mul, norm_mul]
  gcongr
  · exact norm_entry_le ..
  · exact norm_le_pi_norm ..
  · exact norm_le_pi_norm ..

lemma norm_det_le_prod (A : Mat d) :
    ‖A.det‖ ≤ d.factorial * ∏ i, ‖A i‖ := by
  rw [det, ← Matrix.det_transpose, Matrix.det_apply]
  apply le_trans (b := ∑ _σ : Equiv.Perm (Fin d), ∏ i, ‖A i‖)
  · apply norm_sum_le_of_le
    intro σ _
    simp only [Matrix.transpose_apply, toMatrix, Matrix.of_apply]
    have aux (s : ℤˣ) (x : ℝ) : ‖s • x‖ = ‖x‖ := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    rw [aux, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => norm_le_pi_norm ..)
  · simp [Fintype.card_perm]

lemma norm_det_le (A : Mat d) : ‖A.det‖ ≤ d.factorial * ‖A‖ ^ d := by
  refine (norm_det_le_prod A).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (A i))
    (fun _ _ => norm_le_pi_norm A _)

lemma norm_det_sub_le (A B : Mat d) :
    ‖A.det - B.det‖ ≤ d.factorial * d * max ‖A‖ ‖B‖ ^ (d - 1) * ‖A - B‖ := by
  have h := Matrix.detRowAlternating.toMultilinearMap.norm_image_sub_le_of_bound
    (Nat.cast_nonneg d.factorial) norm_det_le_prod A B
  rw [Fintype.card_fin] at h
  exact h

lemma norm_inv_le (A : Mat d) :
    ‖A.inv‖ ≤ d.factorial * (‖A‖ ^ (d - 1) * ‖A.det‖⁻¹) := by
  refine norm_le (by positivity) fun i j => ?_
  rw [inv, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply, norm_mul, norm_inv, mul_comm, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  let B : Mat d := A.toMatrix.updateRow j (Pi.single i 1)
  refine (norm_det_le_prod B).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hone : ‖B j‖ = 1 := by simp [B, Pi.norm_single]
  rw [hone, mul_one]
  have h : ∏ k ∈ Finset.univ.erase j, ‖B k‖ ≤ ∏ _k ∈ Finset.univ.erase j, ‖A‖ := by
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro k hk
    rw [show B k = A k from Matrix.updateRow_ne (Finset.mem_erase.mp hk).1]
    exact norm_le_pi_norm A k
  simpa using h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat
