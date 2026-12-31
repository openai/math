module

public import OAI.NumberTheory.Langlands.Param.Sp
import OAI.NumberTheory.Langlands.Param.Box
import OAI.NumberTheory.Langlands.SU2.Classification

/-!
# Clebsch–Gordan formula
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

section
variable {R : Type*} [CommSemiring R] [IsCancelAdd R]
  (x : ℕ → R) (h0 : x 0 = 1)
  (hs : ∀ i : ℕ, x 1 * x (i+1) = x (i+2) + x i)
include h0 hs

theorem clebsch_step (i j : ℕ) :
    x (i+1) * x (j+1) = x (i+j+2) + x i * x j := by
  induction i generalizing j with
  | zero => simpa [h0] using hs j
  | succ i ih =>
    apply add_right_cancel (b := x i * x (j+1))
    rw [← add_mul, ← hs, mul_comm (x 1), mul_assoc, hs, mul_add, ih (j+1),
      show i+1+j+2 = i+(j+1)+2 from by omega]
    exact add_right_comm ..

theorem clebsch_sum (i j : ℕ) :
    x i * x j = ∑ t ∈ Finset.range (min i j + 1), x (i+j-2*t) := by
  induction i generalizing j with
  | zero => simp [h0]
  | succ i ih =>
    cases j with
    | zero => simp [h0]
    | succ j =>
      rw [clebsch_step x h0 hs, Nat.succ_min_succ, Finset.sum_range_succ', ih]
      have e t : i+1+(j+1)-2*(t+1) = i+j-2*t := by omega
      simp only [e, mul_zero, Nat.sub_zero]
      rw [show i+1+(j+1) = i+j+2 from by omega, add_comm]

end

namespace Param

theorem sym_step (i : ℕ) :
    sym 1 * sym (i+1) = sym (i+2) + sym i := by
  ext
  simp only [char_mul, char_add, char_sym, Pi.add_apply, Pi.mul_apply, SU2.char_sym_one]
  exact SU2.char_sym_step ..

theorem sym_mul_sym_succ (i j : ℕ) :
    sym (i+1) * sym (j+1) = sym (i+j+2) + sym i * sym j :=
  clebsch_step sym sym_zero sym_step i j

theorem sym_mul_sym (i j : ℕ) :
    sym i * sym j = ∑ t ∈ Finset.range (min i j + 1), sym (i+j-2*t) :=
  clebsch_sum sym sym_zero sym_step i j

variable {G : Type*} [Group G] [TopologicalSpace G] (A B : Param G) (i j : ℕ)

theorem sp_mul_sp_succ :
    A.sp (i+1) * B.sp (j+1) = (A*B).sp (i+j+2) + A.sp i * B.sp j := by
  simp only [sp_eq_box, box_mul_box, sym_mul_sym_succ, box_add]

theorem sp_mul_sp :
    A.sp i * B.sp j = ∑ t ∈ Finset.range (min i j + 1), (A*B).sp (i+j-2*t) := by
  simp only [sp_eq_box, box_mul_box, sym_mul_sym, box_sum]

theorem multSp_sp_mul_sp (h : ℕ) :
    (A.sp i * B.sp j).multSp h =
      if i ≤ j+h ∧ j ≤ i+h ∧ h ≤ i+j ∧ (i+j+h)%2 = 0 then A*B else 0 := by
  rw [sp_mul_sp, multSp_sum]
  simp only [multSp_sp]
  split
  · rw [Finset.sum_eq_single_of_mem ((i+j-h)/2) (Finset.mem_range.mpr (by omega))]
    · rw [ite_eq_left (by omega)]
    · intro t ht hne
      rw [Finset.mem_range] at ht
      rw [ite_eq_right (by omega)]
  · exact Finset.sum_eq_zero (fun t ht => by
      rw [Finset.mem_range] at ht
      rw [ite_eq_right (by omega)])

theorem multSp_zero_sp_mul_sp :
    (A.sp i * B.sp j).multSp 0 = if i = j then A * B else 0 := by
  rw [multSp_sp_mul_sp]
  exact if_congr (by omega) rfl rfl

theorem multSp_zero_sp_mul (P : Param (G × SU2)) :
    (A.sp i * P).multSp 0 = A * P.multSp i := by
  induction P using sp_induction with
  | zero => simp
  | add => simp [*, mul_add]
  | sp B j _ =>
    rw [multSp_zero_sp_mul_sp, multSp_sp]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]

end Param
end OAI.NumberTheory.Langlands
