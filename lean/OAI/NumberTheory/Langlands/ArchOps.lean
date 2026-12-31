module

public import OAI.NumberTheory.Langlands.ArchBlocks
import OAI.NumberTheory.Langlands.Param.FactorTwist

/-!
# Operations on archimedean blocks
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open Param ArchBlock LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

namespace ArchBlock

variable (hr : absDegree K = 1) (hc : absDegree K = 2)
variable (e f : Fin 2) (k l : ℕ+) (m n : ℤ) (s t : ℂ)

section
include hr

theorem param_real_zero : (real 0 0).param K = 1 := by rw [param_radial hr, Param.twist_zero]

theorem real_mul_real :
    (real e s).param K * (real f t).param K = (real (e + f) (s + t)).param K := by
  have hs : (-1 : ℂ)^((e + f).val) = (-1 : ℂ)^e.val * (-1 : ℂ)^f.val := by
    fin_cases e <;> fin_cases f <;> norm_num
  have ht : ((0 : ℤ), s + t) = (0, s) + (0, t) := by simp
  apply ext_arch
  · simp only [comp_mul, comp_param_real hr]
    rw [ht, weightParam_add]
  · intro _ z
    simp only [char_mul, Pi.mul_apply, char_param_real_neg hr]
    rw [ht, weightChar_add, hs]
    exact mul_mul_mul_comm ..

theorem real_mul_plane :
    (real e s).param K * (plane k t).param K = (plane k (s + t)).param K := by
  rw [← ind_plane hr, mul_ind, comp_param_real hr, ← weightParam_add, ← ind_plane hr]
  simp

theorem plane_mul_real :
    (plane k s).param K * (real e t).param K = (plane k (s + t)).param K := by
  rw [mul_comm, real_mul_plane hr, add_comm]

/-- Product of two planes. See `ind_real`, `ind_plane_of_ne_zero` for expansion. -/
theorem plane_mul_plane :
    (plane k s).param K * (plane l t).param K =
      (plane (k + l) (s + t)).param K +
        (weightParam ((k.val : ℤ) - l.val, s + t)).ind (ofComplex K) := by
  rw [← ind_plane hr, ind_mul, comp_param_plane hr, mul_add, ind_add, ← weightParam_add,
    ← weightParam_add, ← ind_plane hr]
  simp [sub_eq_add_neg]

theorem dual_param_real :
    ((real e s).param K).dual = (real e (-s)).param K := by
  apply left_inv_eq_right_inv
  · exact dual_mul_of_dim_one (dim_param (b := real e s) hr.symm)
  · rw [real_mul_real hr, show e + e = 0 by fin_cases e <;> rfl, add_neg_cancel, param_real_zero hr]

theorem dual_param_plane :
    ((plane k s).param K).dual = (plane k (-s)).param K := by
  rw [← ind_plane hr, dual_ind, dual_weightParam]
  exact ind_plane_neg hr k _

end

section
include hc

theorem complex_mul_complex :
    (complex m s).param K * (complex n t).param K = (complex (m+n) (s+t)).param K := by
  rw [← ind_complex hc, ind_mul, comp_param_complex hc, ← weightParam_add]
  exact ind_complex hc _ _

theorem dual_param_complex :
    ((complex m s).param K).dual = (complex (-m) (-s)).param K := by
  rw [← ind_complex hc, dual_ind, dual_weightParam]
  exact ind_complex hc _ _

theorem param_radial_complex :
    (complex 0 s).param K = (1 : Param (LocalWeil K)).twist s := by
  apply ext_arch
  · rw [comp_param_complex hc]
    ext
    simp [weightChar]
  · omega

theorem param_complex_zero : (complex 0 0).param K = 1 := by
  rw [param_radial_complex hc, Param.twist_zero]

end

variable (K) (b : ArchBlock)

@[simp] theorem dual_param : (b.param K).dual = b.dual.param K := by
  by_cases hd : b.degree = absDegree K
  · cases b with
    | real e s => exact dual_param_real hd.symm _ _
    | plane k s => exact dual_param_plane hd.symm _ _
    | complex m s => exact dual_param_complex hd.symm _ _
  · rw [param_eq_zero K _ hd, param_eq_zero K _ (by simpa), dual_zero]

@[simp] theorem twist_param : (b.param K).twist t = (b.twist t).param K := by
  by_cases hd : b.degree = absDegree K
  · rw [← mul_one (b.param K), ← mul_twist]
    cases b with
    | real e s =>
      have hr : absDegree K = 1 := hd.symm
      rw [← param_radial hr, real_mul_real hr, add_zero]
      rfl
    | plane k s =>
      have hr : absDegree K = 1 := hd.symm
      rw [← param_radial hr, plane_mul_real hr]
      rfl
    | complex m s =>
      have hc : absDegree K = 2 := hd.symm
      rw [← param_radial_complex hc, complex_mul_complex hc, add_zero]
      rfl
  · rw [param_eq_zero K _ hd, param_eq_zero K _ (by simpa), zero_twist]

end ArchBlock

namespace Param

variable (P : Param (LocalWeil K))

@[simp] theorem archBlocks_dual :
    P.dual.archBlocks = P.archBlocks.map ArchBlock.dual := by
  induction P using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | block b hd =>
    rw [dual_param, archBlocks_param hd, archBlocks_param (by simpa), Multiset.map_singleton]

@[simp] theorem archBlocks_twist (s : ℂ) :
    (P.twist s).archBlocks = P.archBlocks.map (·.twist s) := by
  induction P using arch_induction with
  | zero => simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]
  | block b hd =>
    rw [twist_param, archBlocks_param hd, archBlocks_param (by simpa), Multiset.map_singleton]

theorem archBlocks_one_real (hr : absDegree K = 1) :
    (1 : Param (LocalWeil K)).archBlocks = {real 0 0} := by
  rw [← param_real_zero hr]
  exact archBlocks_param hr.symm

theorem archBlocks_one_complex (hc : absDegree K = 2) :
    (1 : Param (LocalWeil K)).archBlocks = {complex 0 0} := by
  rw [← param_complex_zero hc]
  exact archBlocks_param hc.symm

end Param
end OAI.NumberTheory.Langlands
