module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta.Shift
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.Modular

/-!
# Modular transformations of theta pair
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta

open Ell Matrix
open scoped Matrix.Norms.Elementwise MatrixGroups Real UpperHalfPlane

open ModularGroup (S)

namespace Cov

variable {g h : SL(2,ℤ)}

def one : Cov 1 where
  c _ := 1
  U := 1
  unitary := one_mem _
  row _ _ := by simp

def mul (p : Cov g) (q : Cov h) : Cov (g*h) where
  c τ := p.c (h • τ) * q.c τ
  U := q.U * p.U
  unitary := mul_mem q.unitary p.unitary
  row _ _ := by
    rw [map_mul,mul_smul,mul_smul,p.row,q.row,smul_vecMul,vecMul_vecMul,
      ← mul_smul,Units.val_mul]

def inv (p : Cov g) : Cov g⁻¹ where
  c τ := (p.c (g⁻¹ • τ))⁻¹
  U := star p.U
  unitary := by
    exact ⟨by rw [star_star,p.unitary.2],by rw [star_star,p.unitary.1]⟩
  row τ v := by
    have h := p.row (g⁻¹ • τ) (L g⁻¹ • v)
    rw [map_inv,smul_inv_smul,smul_inv_smul] at h
    rw [h,smul_vecMul,vecMul_vecMul,p.unitary.2,vecMul_one,
      ←mul_smul,Units.inv_mul,one_smul,map_inv]

end Cov

theorem L_T (v : V) : L ModularGroup.T • v = ![v 0 - v 1, v 1] := by
  ext i
  fin_cases i <;> simp [L,SpecialLinearGroup.smul_def,smul_eq_mulVec,mulVec,
    dotProduct,Fin.sum_univ_two,labelSL_apply,ModularGroup.T,sub_eq_add_neg]

def Cov.Tmove : Cov ModularGroup.T where
  c _ := 1
  U := diagonal (fun j => (ph (j.val^2/4) : ℂ))
  unitary := by
    apply mem_unitaryGroup_iff'.mpr
    ext i j
    by_cases h : i=j
    · subst j
      simp [ph_conj,ph_neg]
    · simp [one_apply,h,Ne.symm h]
  row τ v := by
    have hc : (↑(ModularGroup.T • τ) : ℂ) = 1 + τ := by
      rw [UpperHalfPlane.modular_T_smul]; simp
    have hz : ell (ModularGroup.T • τ) (L ModularGroup.T • v) = ell τ v := by
      rw [ell_apply,hc,ell_apply,L_T]; simp
      ring
    ext j
    rw [Units.val_one,one_smul,vecMul_diagonal,R,R,hz,L_T,hc]
    dsimp
    rw [mul_assoc]
    congr 1
    rw [T,T,← tsum_mul_right]
    refine tsum_congr fun p => ?_
    rw [TT,TT,ph_e,← e_add]
    apply e_eq _ _ (p^2 + p*j.val)
    push_cast
    ring

theorem L_S (v : V) : L S • v = ![v 1,-v 0] := by
  ext i
  fin_cases i <;> simp [L,SpecialLinearGroup.smul_def,smul_eq_mulVec,mulVec,
    dotProduct,Fin.sum_univ_two,labelSL_apply,S]

theorem coe_S (τ : ℍ) : (↑(S • τ) : ℂ) = -(τ:ℂ)⁻¹ := by
  rw [UpperHalfPlane.modular_S_smul]
  simp

def multiplier (τ : ℍ) : ℂˣ :=
  Units.mk0 (1 / (-Complex.I * (2 * ((S • τ : ℍ) : ℂ))) ^ (1 / 2 : ℂ))
    (one_div_ne_zero (Complex.cpow_ne_zero_iff.mpr
      (.inl (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (mul_ne_zero (by norm_num) (UpperHalfPlane.ne_zero _))))))

theorem R_S_first (τ v) :
    R (S • τ) (L S • v) 0 = multiplier τ * (R τ v 0 + R τ v 1) := by
  have h := τ.ne_zero
  have hx : 2 * ell (S • τ) (L S • v) / (2 * ((S • τ : ℍ) : ℂ)) = -(ell τ v) := by
    rw [ell_apply,coe_S,L_S,ell_apply]
    simp only [cons_val_zero,cons_val_one,Complex.ofReal_neg]
    field_simp
    ring
  have hy : (-1) / (2 * ((S • τ : ℍ) : ℂ)) = τ/2 := by
    rw [coe_S]
    field_simp
  rw [R,T0_jac,jacobiTheta₂_functional_equation,hx,hy,jacobiTheta₂_neg_left,
    ← T_total,R,R,← mul_add]
  rw [mul_assoc (_ / _),mul_left_comm (e _)]
  congr 1
  rw [← mul_assoc]
  congr 1
  rw [e,e,← Complex.exp_add]
  congr 1
  rw [ell_apply,ell_apply,coe_S,L_S]
  simp only [cons_val_zero,cons_val_one,Complex.ofReal_neg]
  field_simp
  ring

theorem R_S_second (τ v) :
    R (S • τ) (L S • v) 1 = multiplier τ * (R τ v 0 - R τ v 1) := by
  have h := R_S_first τ (v + half ![1,0])
  have hn : labelSL S • ![(1:ℤ),0] = ![0,-1] := by
    ext i
    fin_cases i <;> simp [SpecialLinearGroup.smul_def,smul_eq_mulVec,mulVec,
      dotProduct,Fin.sum_univ_two,labelSL_apply,S]
  rw [smul_add,← half_move,R_add_half,R_add_half,R_add_half,
    ←mul_add,mul_left_comm (multiplier τ : ℂ),half_move,br_move,hn,P_x,P_z] at h
  have h' := mul_left_cancel₀ (ph _).ne_zero h
  simpa only [vecMul,dotProduct,Fin.sum_univ_two,of_apply,cons_val_zero,
    cons_val_one,mul_zero,mul_one,mul_neg_one,zero_add,add_zero,sub_eq_add_neg] using h'

def eta : ℂˣ := Units.mk0 ((1 + Complex.I)/2) (by
  apply div_ne_zero _ (by norm_num)
  intro h
  replace h := congrArg Complex.re h
  simp at h)

def had : Mat2 := (eta : ℂ) • !![1,1; 1,-1]

theorem had_unitary : had ∈ unitary Mat2 := by
  apply mem_unitaryGroup_iff'.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [had,mul_apply,Fin.sum_univ_two,eta,map_ofNat] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

def Cov.Smove : Cov S where
  c τ := multiplier τ / eta
  U := had
  unitary := had_unitary
  row τ v := by
    rw [had,vecMul_smul, ←mul_smul, ←Units.val_mul,div_mul_cancel]
    ext i
    rcases show i=0 ∨ i=1 from by omega with h|h <;> subst i
    · rw [R_S_first]
      simp [vecHead,vecTail]
    · rw [R_S_second]
      simp [vecHead,vecTail,sub_eq_add_neg]

theorem cov (g : SL(2,ℤ)) : Nonempty (Cov g) := by
  have h : g ∈ Subgroup.closure {S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    exact Subgroup.mem_top _
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl|h
    · exact ⟨.Smove⟩
    · have : x = ModularGroup.T := h
      subst x
      exact ⟨.Tmove⟩
  | one => exact ⟨.one⟩
  | mul _ _ _ _ hx hy => exact ⟨hx.some.mul hy.some⟩
  | inv _ _ hx => exact ⟨hx.some.inv⟩

/-- Reduce odd theta nonvanishing to the large y region.
Use w=v/2 so addition tests the square. -/
theorem theta_reduction
    (large : ∀ {τ : ℍ} {v}, 0.85 ≤ τ.im → 0 < dlat v → theta τ v ≠ 0)
    {τ : ℍ} {v} (hv : 0 < dlat v) : theta τ v ≠ 0 := by
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd τ
  have hy : 0.85 ≤ (g • τ).im := by
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg,(g • τ).im_pos]
  have hn : theta (g • τ) (L g • v) ≠ 0 := large hy (dlat_smul_pos (labelSL g) _ hv)
  obtain ⟨p⟩ := cov g
  intro h
  have hd := congrArg Matrix.det (p.gate τ v ((2:ℝ)⁻¹ • v))
  rw [det_M,L_smul,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0),
    det_smul,det_mul,det_M,h,zero_mul,neg_zero,zero_mul,mul_zero] at hd
  exact (neg_ne_zero.mpr (mul_ne_zero hn hn)) hd

theorem modular
    (hne : ∀ {τ v}, 0 < dlat v → theta τ v ≠ 0) (g : SL(2,ℤ)) :
    ∃ (c : ℍ → ℂˣ) (U : Mat2), U ∈ unitary Mat2 ∧
      ((∀ n : Z, ∃ m : Z, labelSL g • n = n + 4 • m) → U = 1) ∧
      ∀ t a b, M (g • t) (L g • a) (L g • b) = (c t : ℂ) • (M t a b * U) := by
  let v : V := ![1/2,0]
  have hv : 0 < dlat v := by
    by_contra! h
    obtain ⟨n,hn⟩ := (dlat_eq_zero v).mp (le_antisymm h (dlat_nonneg _))
    have h' : (1:ℤ) = n 0 * 2 := by
      have hh := congrFun hn 0
      rw [zcast_apply] at hh
      change (1:ℝ)/2 = _ at hh
      exact_mod_cast (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mp hh
    omega
  obtain ⟨p⟩ := cov g
  apply p.modular_of (τ := default) (v := v) (w := (2:ℝ)⁻¹ • v)
  rw [isUnit_iff_isUnit_det,det_M,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0),
    isUnit_iff_ne_zero,neg_ne_zero]
  exact mul_ne_zero (hne hv) (hne hv)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta
