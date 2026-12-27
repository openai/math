module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Boost.Boost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Twin
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Ell
import Mathlib.Tactic.LinearCombination

/-! Hyperbolic field at level 6: Gaussian integrality. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public section
noncomputable section

namespace BSD.Ad

open Matrix CongruenceSubgroup
open scoped ComplexConjugate UpperHalfPlane MatrixGroups

namespace Boost

@[expose] def ints := (Int.castRingHom ℝ).range

@[expose] def gauss : Subring ℂ where
  carrier := {z | z.re ∈ ints ∧ z.im ∈ ints}
  zero_mem' := ⟨ints.zero_mem, ints.zero_mem⟩
  one_mem' := ⟨ints.one_mem, ints.zero_mem⟩
  add_mem' hx hy := ⟨ints.add_mem hx.1 hy.1, ints.add_mem hx.2 hy.2⟩
  neg_mem' hx := ⟨ints.neg_mem hx.1, ints.neg_mem hx.2⟩
  mul_mem' hx hy := by
    simp only [_root_.Set.mem_ofPred_eq, Complex.mul_re, Complex.mul_im]
    exact ⟨ints.sub_mem (ints.mul_mem hx.1 hy.1) (ints.mul_mem hx.2 hy.2),
      ints.add_mem (ints.mul_mem hx.1 hy.2) (ints.mul_mem hx.2 hy.1)⟩

theorem gauss_I : Complex.I ∈ gauss := ⟨ints.zero_mem, ints.one_mem⟩

theorem gauss_conj {z} (h : z ∈ gauss) : conj z ∈ gauss := ⟨h.1, ints.neg_mem h.2⟩

theorem gauss_rMul {z} (h : z ∈ gauss) (i j) : rMul z i j ∈ ints := by
  fin_cases i <;> fin_cases j
  exacts [h.1, ints.neg_mem h.2, h.2, h.1]

theorem ints_rMat {α β : Type*} {z : Matrix α β ℂ} (h : ∀ i j, z i j ∈ gauss) (i j) :
    rMat z i j ∈ ints := gauss_rMul (h _ _) _ _

theorem rep_inv (g : SL(2,ℝ)) : rep g⁻¹ = (rep g)⁻¹ :=
  (Matrix.inv_eq_left_inv (by rw [← rep_mul, inv_mul_cancel, rep_one])).symm

private theorem rep_gauss_aux (g : SL(2,ℝ)) (a b c d : ℤ)
    (ha : g 0 0 = 1+2*a) (hb : g 0 1 = 2*b) (hc : g 1 0 = 2*c) (hd : g 1 1 = 1+2*d)
    (i j) : rep g i j ∈ gauss := by
  have h₁ : alpha g ∈ gauss := by
    refine ⟨⟨1+a+d,?_⟩,⟨b-c,?_⟩⟩ <;> simp [alpha,ha,hb,hc,hd] <;> ring
  have h₂ : beta g ∈ gauss := by
    refine ⟨⟨d-a,?_⟩,⟨b+c,?_⟩⟩ <;> simp [beta,ha,hb,hc,hd] <;> ring
  fin_cases i <;> fin_cases j
  exacts [h₁,h₂,gauss_conj h₂,gauss_conj h₁]

@[expose] def incl : Γ(6) →* SL(2,ℝ) :=
  (SpecialLinearGroup.map (Int.castRingHom ℝ)).comp (Γ(6)).subtype

private theorem six_aux (x k : ℤ) (h : (x:ZMod 6)=k) : ∃ n : ℤ, (x:ℝ)=k+6*n := by
  have e : ((x-k:ℤ) : ZMod 6)=0 := by rw [Int.cast_sub, h, sub_self]
  obtain ⟨n,hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e
  have : x=k+6*n := by norm_num at hn; omega
  exact ⟨n, by exact_mod_cast this⟩

private theorem six (g : Γ(6)) : ∃ a b c d : ℤ,
    incl g 0 0=1+6*a ∧ incl g 0 1=6*b ∧ incl g 1 0=6*c ∧ incl g 1 1=1+6*d := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Gamma_mem.mp g.property
  obtain ⟨a,ha⟩ := six_aux (g.val 0 0) 1 (by rw [h₁, Int.cast_one])
  obtain ⟨b,hb⟩ := six_aux (g.val 0 1) 0 (by rw [h₂, Int.cast_zero])
  obtain ⟨c,hc⟩ := six_aux (g.val 1 0) 0 (by rw [h₃, Int.cast_zero])
  obtain ⟨d,hd⟩ := six_aux (g.val 1 1) 1 (by rw [h₄, Int.cast_one])
  simp only [Int.cast_one, Int.cast_zero, zero_add] at ha hb hc hd
  exact ⟨a,b,c,d,ha,hb,hc,hd⟩

theorem rep_gauss (g : Γ(6)) (i j) : rep (incl g) i j ∈ gauss := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd⟩ := six g
  refine rep_gauss_aux _ (3*a) (3*b) (3*c) (3*d) ?_ ?_ ?_ ?_ i j
  all_goals simp only [ha,hb,hc,hd, Int.cast_mul, Int.cast_ofNat]; ring

private theorem three : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

@[expose] def shrink : SL(2,ℝ) :=
  ⟨!![√3/3,0;0,√3], by
    simp
    linear_combination three/3⟩

@[expose] def shrunk : Γ(6) →* SL(2,ℝ) :=
  (MulAut.conj shrink).toMonoidHom.comp incl

theorem shrunk_smul (g : Γ(6)) (τ : ℍ) :
    shrink • (g • τ) = shrunk g • (shrink • τ) := by
  change shrink • (incl g • τ) = (shrink * incl g * shrink⁻¹) • (shrink • τ)
  rw [mul_smul,inv_smul_smul,mul_smul]

theorem shrunk_val (g : Γ(6)) :
    (shrunk g).val = !![incl g 0 0, incl g 0 1/3;3*incl g 1 0,incl g 1 1] := by
  change (shrink * incl g * shrink⁻¹).val = _
  rw [SpecialLinearGroup.SL2_inv_expl]
  ext i j
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [shrink]
  · linear_combination incl g 0 0/3 * three
  · linear_combination incl g 0 1/9 * three
  · linear_combination incl g 1 0 * three
  · linear_combination incl g 1 1/3 * three

theorem shrunk_gauss (g : Γ(6)) (i j) : rep (shrunk g) i j ∈ gauss := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd⟩ := six g
  refine rep_gauss_aux _ (3*a) b (9*c) (3*d) ?_ ?_ ?_ ?_ i j <;>
    simp [shrunk_val,ha,hb,hc,hd] <;> ring

theorem ints_labels {f : Γ(6) →* SL(2,ℝ)}
    (hf : ∀ g i j, rep (f g) i j ∈ gauss)
    (g : Γ(6)) (i j) : labels (rep (f g)) i j ∈ ints := by
  unfold labels
  rw [← rep_inv, ← map_inv]
  exact ints_rMat (fun i j => hf _ j i) _ _

@[expose] def parabolic : Γ(6) :=
  ⟨ModularGroup.T^(6:ℤ), ModularGroup_T_pow_mem_Gamma 6 6 dvd_rfl⟩

private theorem parabolic_val :
    (shrunk parabolic).val = !![1,2;0,1] := by
  have e (i j) : incl parabolic i j =
      ((ModularGroup.T ^ (6:ℤ)) i j : ℝ) := rfl
  simp only [shrunk_val,e,ModularGroup.coe_T_zpow]
  norm_num

private theorem parabolic_rep :
    rep (shrunk parabolic) = m (1+Complex.I) Complex.I := by
  unfold rep
  congr 1 <;> apply Complex.ext <;> norm_num [alpha,beta,parabolic_val]

theorem parabolic_labels :
    labels (rep (shrunk parabolic)) = rMat (m (1-Complex.I) Complex.I) := by
  rw [parabolic_rep,labels]
  congr 1
  rw [← transpose_inj, transpose_transpose]
  apply inv_eq_left_inv
  ext i j : 2
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [m, Matrix.mul_apply, Fin.sum_univ_two]

end Boost

end BSD.Ad
end
end

/-! Algebra of hyperbolic fields, and change of frame from elliptic labels. -/

public section
noncomputable section

namespace BSD.Ad

open Matrix
open scoped MatrixGroups UpperHalfPlane ComplexConjugate

namespace Twin

@[expose] def reverse : Matrix P P ℝ := mat cross * blockSum rConj rConj

private theorem reverse_blocks : reverse = fromBlocks 0 rConj rConj 0 := by
  simp [reverse,mat_blocks,cross,blockSum,fromBlocks_multiply]

theorem reverse_sq : reverse * reverse = 1 := by
  simp [reverse_blocks,fromBlocks_multiply,rConj_sq,fromBlocks_one]

theorem reverse_det : reverse.det ≠ 0 := det_ne_zero_of_left_inverse reverse_sq

theorem reverse_mat (a b : ℂ) :
    reverse * mat (Boost.m a b) = mat (Boost.m a b) * reverse := by
  simp [reverse_blocks,mat_blocks,Boost.m,fromBlocks_multiply,rConj_mul_rMul]

/-- Interchange the two middle wires. -/
abbrev transpose4 : P ⊕ P ≃ P ⊕ P := Equiv.sumSumSumComm ..

private theorem transpose4_block (a b c d : Matrix (Fin 2) (Fin 2) ℝ) :
    reindex transpose4 transpose4 (blockSum (fromBlocks a b c d) (fromBlocks a b c d)) =
      fromBlocks (blockSum a a) (blockSum b b) (blockSum c c) (blockSum d d) := by
  ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl

theorem transpose4_comm (g h : Two) :
    blockSum (lab g) (lab g) *
      reindex transpose4 transpose4 (blockSum (lab h) (lab h)) =
    reindex transpose4 transpose4 (blockSum (lab h) (lab h)) *
      blockSum (lab g) (lab g) := by
  rw [lab_mat,lab_mat,mat_blocks h⁻¹ᵀ,transpose4_block,blockSum]
  simp [fromBlocks_multiply,mat_central]

end Twin

open Twin

namespace Boost

theorem unit_rep (g : SL(2,ℝ)) : IsUnit (rep g) := by simp [SqMat.unit_iff]

theorem unit_rot {p : ℂ} (hp : ‖p‖=1) : IsUnit (rot p) := by simp [SqMat.unit_iff,det_rot hp]

theorem unit_frame (z : ℍ) : IsUnit (frame z) := by simp [SqMat.unit_iff]

private theorem invTran_m {a b : ℂ} (h : (m a b).det = 1) :
    (m a b)⁻¹ᵀ = m (conj a) (-conj b) := by
  rw [← transpose_inj,transpose_transpose]
  apply inv_eq_left_inv
  simp only [m,det_fin_two] at h
  simp at h
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [m,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination h
  · ring
  · ring
  · linear_combination h

theorem reverse_frame (z : ℍ) :
    reverse * lab (frame z) = lab (frame z) * reverse := by
  have d := det_frame z
  unfold frame at d ⊢
  rw [lab_mat,invTran_m d,reverse_mat]

private def iv := √2 / 2

private theorem iv_sq : iv*iv + iv*iv = 1 := by
  unfold iv
  linear_combination (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))/2

private def Fourier : Two := !![iv,-Complex.I*iv;iv,Complex.I*iv]

private theorem Fourier_unitary : Fourierᴴ * Fourier = 1 := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [Fourier,Matrix.mul_apply,Fin.sum_univ_two] <;>
    exact iv_sq

/-- Change from two copies with real label action to a complex pair. -/
def transport : Matrix P P ℝ := blockSum rConj 1 * mat Fourier

theorem transport_desc :
    ∃ g : Two, gᴴ * g = 1 ∧ transport = blockSum rConj 1 * mat g :=
  ⟨Fourier, Fourier_unitary, rfl⟩

theorem transport_det : transport.det ≠ 0 := by
  simp [transport,det_mul,rConj_det,mat_det (SqMat.unit_left Fourier_unitary)]

private theorem transport_blocks :
    transport = iv • fromBlocks rConj (rMul Complex.I * rConj) 1 (rMul Complex.I) := by
  simp [transport,blockSum,mat_blocks,Fourier,fromBlocks_multiply,
    rConj_mul_rMul,rMul_mul,rMul_ofReal,fromBlocks_smul]

private theorem transport_aux (a b : ℂ) (g : Matrix (Fin 2) (Fin 2) ℝ)
    (h : rConj * g = rMul a * rConj + rMul b) :
    transport * blockSum g g = mat (m a b) * transport := by
  rw [transport_blocks,smul_mul_assoc,mul_smul_comm]
  suffices h' : _ by exact congrArg (iv • ·) h'
  have e : g = rMul (conj b) * rConj + rMul (conj a) := by
    calc
      g = rConj * (rConj * g) := by rw [← mul_assoc,rConj_sq,one_mul]
      _ = _ := by rw [h,mul_add,← mul_assoc,rConj_mul_rMul,mul_assoc,rConj_sq,mul_one,
        rConj_mul_rMul,add_comm]
  simp [blockSum,fromBlocks_multiply,mat_blocks,m,h]
  refine ⟨?_, e, ?_⟩
  · rw [mul_assoc,h,mul_add]
    simp [← mul_assoc,← rMul_mul,mul_comm Complex.I]
  · rw [e,mul_add]
    simp [← mul_assoc,← rMul_mul,mul_comm Complex.I]

theorem transport_mul (g : SL(2,ℝ)) :
    transport * blockSum (labelSL g).val (labelSL g).val = lab (rep g) * transport := by
  have d := det_rep g
  unfold rep at d ⊢
  rw [lab_mat,invTran_m d]
  apply transport_aux
  ext i j
  rw [rConj,diagonal_mul,Matrix.add_apply,mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [labelSL_val,rMul,alpha,beta] <;> ring

theorem integral_grid {x : ℝ} (h : x ∈ ints) : x ∈ dyGrid 0 := by
  obtain ⟨n, rfl⟩ := h
  exact mem_dyGrid.mpr ⟨n,by simp⟩

theorem grid_mat {g : Two} (h : ∀ i j, g i j ∈ gauss) : GridMap (mat g) 0 0 :=
  fun _ _ => integral_grid (ints_rMat h _ _)

theorem iso_mat {g f : Two} (h : ∀ i j, g i j ∈ gauss)
    (h' : ∀ i j, f i j ∈ gauss) (e : f*g=1) : GridIso (mat g) 0 0 :=
  .ofLeftInv (grid_mat h) (grid_mat h') (by rw [← mat_mul,e,mat_one])

open CongruenceSubgroup

private theorem iso_lab {f : Γ(6) →* SL(2,ℝ)}
    (hf : ∀ g i j, rep (f g) i j ∈ gauss)
    (g : Γ(6)) : GridIso (lab (rep (f g))) 0 0 := by
  have h (a : Γ(6)) : GridMap (lab (rep (f a))) 0 0 :=
    fun _ _ => integral_grid (ints_labels hf a _ _)
  exact .ofLeftInv (h g) (h g⁻¹) (by rw [← lab_mul,← rep_mul,← map_mul,
    inv_mul_cancel,map_one,rep_one,lab_one])

theorem iso_incl (g : Γ(6)) : GridIso (lab (rep (incl g))) 0 0 := iso_lab rep_gauss g

theorem iso_shrunk (g : Γ(6)) : GridIso (lab (rep (shrunk g))) 0 0 := iso_lab shrunk_gauss g

end Boost

namespace Twin

open Boost (gauss)

theorem iso_U {z} (h : z ∈ gauss) : GridIso (lab (U z)) 0 0 := by
  rw [lab_U]
  exact .shear (fun i j => Boost.integral_grid (Boost.gauss_rMul (gauss.neg_mem h) i j))

theorem iso_L {z} (h : z ∈ gauss) : GridIso (lab (L z)) 0 0 := by
  rw [lab_L]
  exact .upper (fun i j => Boost.integral_grid (Boost.gauss_rMul (gauss.neg_mem h) i j))

/-- Staggered bands compatible with a dyadic shear of denominator 2^m. -/
@[expose] def stagger (n m : ℕ) : P → Band
  | .inl _ => ⟨-n,n+(m:ℤ),by omega⟩
  | .inr _ => ⟨-(n+(m:ℤ)),n,by omega⟩

theorem le_stagger (n m : ℕ) (i : P) : Band.symm n ≤ stagger n m i := by
  cases i <;> simp [Band.le_iff,stagger]

theorem stagger_le (n m : ℕ) (i : P) : stagger n m i ≤ Band.symm (n+m) := by
  cases i <;> simp [Band.le_iff,stagger]

theorem fits_U (n m : ℕ) {z : ℂ} (hr : z.re ∈ dyGrid (-m)) (hi : z.im ∈ dyGrid (-m)) :
    FitsBands (lab (U z)) (stagger n m) (stagger n m) := by
  have h (i j) : rMul z i j ∈ dyGrid (-m) := by
    fin_cases i <;> fin_cases j
    exacts [hr,AddSubgroup.neg_mem _ hi,hi,hr]
  rw [lab_U,rMul_neg]
  apply FitsBands.shear
  apply PassBands.neg
  constructor
  · intro i j
    change _ ∈ dyGrid (-(n+(m:ℤ)) - -(n:ℤ))
    rw [show -(n+(m:ℤ)) - -(n:ℤ) = -m by omega]
    exact h i j
  · intro i j
    change _ ∈ dyGrid (n-(n+(m:ℤ)))
    rw [show n-(n+(m:ℤ)) = -m by omega]
    exact h i j

theorem lattice_j (j m : ℕ) : (j:ℝ) / 2^m ∈ dyGrid (-m) :=
  mem_dyGrid.mpr ⟨j,by simp [div_eq_mul_inv]⟩

theorem lattice_half {m : ℕ} (hm : 1 ≤ m) : 1/2 ∈ dyGrid (-m) := by
  apply dyGrid_anti (show -(m:ℤ) ≤ -(1:ℕ) by omega)
  simpa using lattice_j 1 1

end Twin

end BSD.Ad

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
