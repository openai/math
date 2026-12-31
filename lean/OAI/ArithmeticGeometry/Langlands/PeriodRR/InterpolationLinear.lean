module

public import OAI.ArithmeticGeometry.Langlands.PeriodRR.RiemannRoch
public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Pair.Order

/-!
# Interpolation consequence of RR

Abstract linear algebra for obtaining tuples of sections with
prescribed congruences at infinity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

open Matrix
open scoped Kronecker

variable {K : Type} [Field K] {P : Pair K}
variable {ι n : Type} [Fintype ι] [Fintype n]

theorem tensor_vec (D : Matrix ι ι K) (M : Matrix n n K)
    (y : ι × n → K) (i : ι) (j : n) :
    ((D ⊗ₖ M) *ᵥ y) (i, j) =
      ∑ k, D i k * (M *ᵥ (fun z => y (k, z))) j := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply,
    _root_.mul_assoc, Finset.mul_sum]

namespace Interpolation

variable [DecidableEq ι]

def test (u : K) (r : ι → K) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) K :=
  fromBlocks (diagonal (fun _ => u)) (Matrix.of fun i _ => -(u * r i)) 0 1

theorem det (u : K) (r : ι → K) : (test u r).det = u ^ Fintype.card ι := by
  simp [test, det_fromBlocks_zero₂₁]

variable (u : K) (r : ι → K) (M : Matrix n n K)
variable (y : (ι ⊕ Unit) × n → K)

theorem right (j : n) :
    ((test u r ⊗ₖ M) *ᵥ y) (.inr (), j) =
      (M *ᵥ (fun z => y (.inr (), z))) j := by
  rw [tensor_vec, Fintype.sum_sum_type]
  simp [test]

theorem left (i : ι) (j : n) :
    ((test u r ⊗ₖ M) *ᵥ y) (.inl i, j) = u *
      ((M *ᵥ (fun z => y (.inl i, z))) j - r i * (M *ᵥ (fun z => y (.inr (), z))) j) := by
  rw [tensor_vec, Fintype.sum_sum_type]
  simp [test, diagonal_apply]
  ring

end Interpolation

open Interpolation

/-- Find a nonzero tuple of sections obeying `x_i ≡ r_i x_none`
(written via their coordinates in the given frame). -/
theorem interpolate [Nonempty n] [DecidableEq n]
    (E : Extension P) (M : Matrix n n K) {d J : ℕ} (hm : P.Order M.det d)
    (deg : J * Fintype.card ι * Fintype.card n ≤ (Fintype.card ι + 1) * d)
    (r : ι → K) (hr : ∀ i, r i ∈ P.O) :
    ∃ x : Option ι → n → K, x ≠ 0 ∧ (∀ i, x i ∈ P.sections M) ∧
      ∀ i j, ((M *ᵥ x (some i)) j - r i * (M *ᵥ x none) j) / P.t ^ J ∈ P.O := by
  classical
  let u := (P.t ^ J)⁻¹
  have hu : P.Order u (-(J : ℤ)) := by
    simpa only [one_mul] using ((Pair.Order.t P).pow J).inv
  have ht : P.Order (test u r ⊗ₖ M).det
      (-(J : ℤ) * Fintype.card ι * Fintype.card n +
        (d : ℤ) * (Fintype.card ι + 1 : ℕ)) := by
    rw [det_kronecker, Interpolation.det, Fintype.card_sum, Fintype.card_unit]
    exact ((hu.pow _).pow _).mul (hm.pow _)
  obtain ⟨y, ⟨ha,hi⟩, hn⟩ := E.riemann_roch (.of_ne ht.ne) (ht.int (by
    rw [neg_mul, neg_mul, add_comm, ← sub_eq_add_neg, sub_nonneg, mul_comm (d : ℤ)]
    exact_mod_cast deg))
  let x (i : Option ι) (j : n) := y (Equiv.optionEquivSumPUnit ι i, j)
  have h0 (j) : (M *ᵥ x none) j ∈ P.O := by
    have := hi (.inr (), j)
    rw [right] at this
    exact this
  have hq (i j) :
      ((M *ᵥ x (some i)) j - r i * (M *ᵥ x none) j) / P.t ^ J ∈ P.O := by
    have := hi (.inl i, j)
    rw [left] at this
    rw [div_eq_inv_mul]
    exact this
  refine ⟨x, fun hx => hn ?_, fun i => ⟨fun j => ha _, ?_⟩, hq⟩
  · funext ⟨i,j⟩
    obtain ⟨k, rfl⟩ := (Equiv.optionEquivSumPUnit ι).surjective i
    exact congrFun (congrFun hx k) j
  · cases i with
    | none => exact h0
    | some i =>
      intro j
      have := P.O.mul_mem (hq i j) (P.O.pow_mem P.t_mem J)
      rw [div_mul_cancel₀ _ (pow_ne_zero _ P.t_ne)] at this
      have := P.O.add_mem this (P.O.mul_mem (hr i) (h0 j))
      rwa [sub_add_cancel] at this

end OAI.ArithmeticGeometry.Langlands.PeriodRR
