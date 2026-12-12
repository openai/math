module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ScalarCost
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv

/-!
# Sparse coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence Arith

open Polynomial in
theorem Cost.I : Cost 2 1 Complex.I := by
  let p : ℂ[X] := X^2 + 1
  have hd : p.natDegree = 2 := by simp [p, natDegree_add_eq_left_of_natDegree_lt]
  have hload : Load p.coeff 1 0 := by
    apply Cost.one.load.select
    rintro (_|_|_|i)
    · exact .inr ⟨(), by simp [p]⟩
    · exact .inl (by simp [p, coeff_one, coeff_X_pow])
    · exact .inr ⟨(), by simp [p, coeff_one]⟩
    · exact .inl (coeff_eq_zero_of_natDegree_lt (by omega))
  have hz : p.IsRoot Complex.I := by simp [p, Polynomial.IsRoot]
  simpa [hd] using hload.root (ne_zero_of_natDegree_gt (by omega : 0 < p.natDegree)) hz

open MvPolynomial

variable {ι : Type} {d e h : ℝ} {z : qbar}

lemma sparse_size (hz : Cost e h (z : ℂ))
    {p : MvPolynomial ι qbar} (hp : p.totalDegree ≤ d)
    (hc : ∀ m, coeff m p = 0 ∨ coeff m p = z) : MvSize d e h p := by
  have hl : Load (fun m => ((coeff m p : qbar) : ℂ)) e h := by
    apply hz.load.select
    intro m
    rcases hc m with h|h <;> rw [h]
    · exact .inl rfl
    · exact .inr ⟨(), rfl⟩
  exact ⟨hp, Load.jointDegree_coe _ ▸ hl.degree, Load.affineHeight_coe _ ▸ hl.height⟩

lemma size_C (hz : Cost e h (z : ℂ)) : MvSize 1 e h (C z : MvPolynomial ι qbar) := by
  classical
  apply sparse_size hz (by simp)
  intro m
  rw [MvPolynomial.coeff, coeff_C]
  split <;> simp

lemma size_C_mul_X (hz : Cost e h (z : ℂ)) (i : ι) : MvSize 1 e h (C z * X i) := by
  classical
  apply sparse_size hz
  · exact (Nat.cast_le.mpr (totalDegree_mul ..)).trans (by simp)
  intro m
  rw [MvPolynomial.coeff, coeff_C_mul, coeff_X]
  split <;> simp

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
