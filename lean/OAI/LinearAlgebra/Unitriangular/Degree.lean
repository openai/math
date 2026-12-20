module

public import OAI.LinearAlgebra.Unitriangular.Basic
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Polynomial unitriangular matrices of bounded degree

In the `k`th upper diagonal the allowed degree is `k * d`. The bound is
preserved by multiplication and inversion, giving a filtration by subgroups.
-/

@[expose] public section

open Polynomial

namespace OAI.LinearAlgebra.Unitriangular

variable {n d d' : ℕ} {R : Type*} [CommRing R] {g h : Unitriangular n R[X]}

/-- Filtration by subgroups, weighting entries with distance to the diagonal. -/
def WeightedDegreeLE (g : Unitriangular n R[X]) (d : ℕ) : Prop :=
  ∀ i j, (g i j).natDegree ≤ (j.val - i.val) * d

namespace WeightedDegreeLE

theorem of_entry (hg : ∀ i j, (g i j).natDegree ≤ d) :
    g.WeightedDegreeLE d := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (hg i j).trans (Nat.le_mul_of_pos_left d (by omega))
  · simp
  · simp [g.below_diag_zero hij]

theorem entry (hg : g.WeightedDegreeLE d) (i j) : (g i j).natDegree ≤ n * d :=
  (hg i j).trans (Nat.mul_le_mul_right d (by omega))

theorem mono (hg : g.WeightedDegreeLE d) (h : d ≤ d') : g.WeightedDegreeLE d' :=
  fun i j => (hg i j).trans (Nat.mul_le_mul_left _ h)

theorem one : (1 : Unitriangular n R[X]).WeightedDegreeLE d :=
  of_entry fun _ _ => by rw [one_apply]; split <;> simp

private theorem term (hg : g.WeightedDegreeLE d) (i k j)
    (hh : i ≤ k → (h k j).natDegree ≤ (j.val - k.val) * d) :
    (g i k * h k j).natDegree ≤ (j.val - i.val) * d := by
  rcases le_or_gt i k with hik | hik
  · rcases le_or_gt k j with hkj | hkj
    · rw [show j.val - i.val = (k.val - i.val) + (j.val - k.val) by omega, add_mul]
      exact natDegree_mul_le.trans (Nat.add_le_add (hg i k) (hh hik))
    · simp [h.below_diag_zero hkj]
  · simp [g.below_diag_zero hik]

theorem mul (hg : g.WeightedDegreeLE d) (hh : h.WeightedDegreeLE d) :
    (g * h).WeightedDegreeLE d := by
  intro i j
  rw [mul_apply]
  apply natDegree_sum_le_of_forall_le
  exact fun k _ => hg.term i k j (fun _ => hh k j)

theorem inv (hg : g.WeightedDegreeLE d) : g⁻¹.WeightedDegreeLE d := by
  intro i j
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have e : g⁻¹ i j = (1 : Unitriangular n R[X]) i j -
        ∑ k ∈ Finset.univ.erase i, g i k * g⁻¹ k j := by
      rw [← mul_inv_cancel g, mul_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), diag_one, one_mul, add_sub_cancel_right]
    rw [e]
    refine (natDegree_sub_le ..).trans (max_le (one i j) ?_)
    apply natDegree_sum_le_of_forall_le
    intro k hk
    exact hg.term i k j fun hik => ih k (lt_of_le_of_ne hik (Ne.symm (Finset.mem_erase.mp hk).1))

theorem div (hg : g.WeightedDegreeLE d) (hh : h.WeightedDegreeLE d) :
    (g / h).WeightedDegreeLE d := by
  rw [div_eq_mul_inv]
  exact hg.mul hh.inv

end WeightedDegreeLE
end OAI.LinearAlgebra.Unitriangular
