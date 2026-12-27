module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan

open FP

/-- Apply inverse matrix to vector. Totalized as usual. -/
def solveN (n : ℕ) (a : ℕ → ℕ → ℂ) (b : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ Finset.range n, invN n a j i * b i

@[fun_prop]
theorem ac_solveN {α : Type} [Code α] {n j : α → ℕ} {a : α → ℕ → ℕ → ℂ} {b : α → ℕ → ℂ}
    (hn : F n) (ha : FC (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2))
    (hb : AC (fun x : α × ℕ => b x.1 x.2)) (hj : F j) :
    AC (fun x => solveN (n x) (a x) (b x) (j x)) := by
  unfold solveN
  refine AF.sum_range hn (AF.mul (FE.af ?_) hb)
  with_reducible_and_instances fun_prop

theorem solveN_eq {n : ℕ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ} (x : ℕ → ℂ)
    (hd : (matN n a).det ≠ 0)
    (hx : ∀ i < n, (∑ k ∈ Finset.range n, a i k * x k) = b i) {j : ℕ} (hj : j < n) :
    solveN n a b j = x j := by
  have h : (matN n a).mulVec (fun i : Fin n => x i) = fun i : Fin n => b i := by
    funext i
    rw [← hx i i.isLt, ← Fin.sum_univ_eq_sum_range]
    rfl
  rw [solveN, ← Fin.sum_univ_eq_sum_range]
  change (matN n (invN n a)).mulVec (fun i : Fin n => b i) ⟨j,hj⟩ = _
  rw [matN_invN, ← h, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan
