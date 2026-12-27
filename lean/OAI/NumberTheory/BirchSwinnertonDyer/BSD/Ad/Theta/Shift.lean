module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta.Series

/-!
# Half-shift Pauli matrices and gate shift laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta

open Ell Matrix
open scoped Matrix.Norms.Elementwise MatrixGroups Real UpperHalfPlane

theorem flip_invol (q j) : flipBit q (flipBit q j) = j := by
  apply Fin.ext
  simp [flipBit]
  omega

theorem flip_inj (q) : Function.Injective (flipBit q) :=
  Function.LeftInverse.injective (flip_invol q)

theorem flip_even (q j) : flipBit (2*q) j = j := by
  apply Fin.ext
  simp [flipBit]; omega

theorem P_apply (n i j) : P n i j =
    if i = flipBit (n 1) j then
      (ph (n 0 * (n 1 : ℝ) / 4 + n 0 * (j.val : ℝ) / 2) : ℂ)
    else 0 := by simp [P,ph_e]

theorem P_twice (n) : P (2 • n) = 1 := by
  ext i j
  simp only [P_apply, Pi.smul_apply,nsmul_eq_mul (α := ℤ),Nat.cast_ofNat,flip_even,one_apply]
  split
  · rw [(ph_eq_one _).mpr,Units.val_one]
    refine ⟨n 0 * (n 1 + j.val), ?_⟩
    push_cast
    ring
  · rfl

theorem P_mod (n m) : P (n + 4 • m) = P n := by
  ext i j
  have h : flipBit (n 1 + 4 * m 1) j = flipBit (n 1) j := by
    apply Fin.ext
    simp [flipBit]
    omega
  simp only [P,of_apply,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul (α := ℤ),Nat.cast_ofNat,h]
  split
  · apply e_eq _ _ (n 0 * m 1 + m 0 * n 1 + 4 * m 0 * m 1 + 2 * m 0 * j.val)
    push_cast
    ring
  · rfl

theorem P_unitary (n) : P n ∈ unitary Mat2 := by
  apply mem_unitaryGroup_iff'.mpr
  ext i j
  simp only [mul_apply,star_eq_conjTranspose,conjTranspose_apply,P_apply,one_apply,
    mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,_root_.ite_true,(flip_inj _).eq_iff]
  by_cases h : i = j
  · subst j
    simp [ph_conj,ph_neg,-neg_add_rev]
  · simp [h,Ne.symm h]

theorem P_z : P ![1,0] = !![1,0; 0,-1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P, flipBit, e_zero, e_half]

theorem P_x : P ![0,-1] = !![0,1; 1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P, flipBit, e_zero]

/-- Rigidity of a right factor commuting with Pauli shifts. -/
theorem P_commutant {U : Mat2} (h : ∀ n, P n * U = U * P n) :
    U = (U 0 0) • (1 : Mat2) := by
  have q n i j := congrArg (fun A : Mat2 => A i j) (h n)
  have a := q ![1,0] 0 1
  have b := q ![1,0] 1 0
  have c := q ![0,-1] 0 1
  simp [P_z,P_x,mul_apply,Fin.sum_univ_two] at a b c
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination a/2
  · linear_combination -b/2
  · exact c

def half (n : Z) : V := (2:ℝ)⁻¹ • zcast n

theorem R_add_half (τ v n j) :
    R τ (v + half n) j =
      (ph (br (half n) v) : ℂ) * (R τ v ᵥ* P n) j := by
  simp only [vecMul,dotProduct,P,of_apply,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,_root_.ite_true]
  let k : ℤ := (n 1 + j.val) / 2
  rw [R,R,T,T]
  conv_rhs => rw [← (Equiv.addRight k).tsum_eq]
  simp_rw [← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  have hj : 2*(p+k) + ((flipBit (n 1) j).val : ℤ) = 2*p + j.val + n 1 := by
    simp [flipBit,k]; omega
  rw [Equiv.coe_addRight,hj]
  simp [TT,ell_apply,ph_e,← e_add,br,half]
  apply e_eq _ _ (p * n 0)
  push_cast
  ring

theorem R_add (τ v n j) :
    R τ (v + zcast n) j = (ph (br (zcast n) v) : ℂ) * R τ v j := by
  have : half (2 • n) = zcast n := by
    rw [half,zcast_nsmul,Nat.cast_ofNat,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [← this,R_add_half,P_twice,vecMul_one]

theorem R_add_sign (τ v n σ j) :
    R τ (v + sgn σ • zcast n) j =
      (ph (sgn σ * br (zcast n) v) : ℂ) * R τ v j := by
  rw [← smul_br]
  rcases show σ=0 ∨ σ=1 from by omega with h|h <;> subst σ
  · rw [sgn_zero,one_smul,R_add]
  · rw [sgn_one,neg_smul,one_smul,← map_neg,R_add]

theorem M_mul (τ v w U σ j) :
    (M τ v w * U) σ j =
      e (sgn σ * br v w / 2) * (R τ ((2:ℝ)⁻¹ • v + sgn σ • w) ᵥ* U) j := by
  simp only [M,mul_apply,of_apply,mul_assoc,vecMul,dotProduct,Finset.mul_sum]

theorem add_right (τ v w n) :
    M τ v (w + zcast n) = (ph (br (zcast n) w) : ℂ) • M τ v w := by
  ext σ j
  simp only [M,Matrix.smul_apply,of_apply,smul_eq_mul]
  rw [smul_add,← add_assoc,R_add_sign]
  simp only [← mul_assoc,ph_e,← e_add]
  congr 2
  rw [br_add,br_add,br_smul,br_smul,br_swap v (zcast n)]
  fin_cases σ <;> simp <;> ring

theorem add_left (τ v w n) :
    M τ (v + zcast n) w = (ph (br (zcast n) v / 4) : ℂ) •
      (diagonal (fun σ => (ph (sgn σ * br (zcast n) w) : ℂ)) * M τ v w * P n) := by
  ext σ j
  rw [mul_assoc,Matrix.smul_apply,diagonal_mul,M_mul,M,of_apply,
    smul_add,add_right_comm, ← half,R_add_half]
  simp only [smul_eq_mul,← mul_assoc,ph_e,← e_add]
  congr 2
  simp only [add_br,half,smul_br,br_add,br_smul]
  push_cast
  ring

/-- K rows agree when z=0. -/
theorem K_zero (τ w j) : K τ 0 w 1 j = K τ 0 w 0 j := by simp [K,T_neg]

theorem K_add (τ z w n) :
    K τ z (w + zcast n) = (ph (br (zcast n) w) : ℂ) • K τ z w := by
  obtain ⟨v,rfl⟩ := (ell τ).surjective z
  have h := add_right τ v w n
  rw [M_eq,M_eq,smul_comm (ph _ : ℂ)] at h
  exact smul_right_injective _ (e_ne _) h

/-- K rows agree at half lattice w. -/
theorem K_half (τ z n j) :
    K τ z (half n) 1 j = K τ z (half n) 0 j := by
  have hb : br (zcast n) (-(half n)) = 0 := by
    rw [half,←neg_smul,br_smul,br_self,mul_zero]
  have hn : -(half n) + zcast n = half n := by
    unfold half
    module
  have h := K_add τ z (-(half n)) n
  rw [hb,hn,ph_zero,Units.val_one,one_smul] at h
  calc
    _ = K τ z (-(half n)) 1 j := by rw [h]
    _ = _ := by simp [K]

theorem R_shift (τ v n) :
    R τ (v + half n) = (ph (br (half n) v) : ℂ) • (R τ v ᵥ* P n) :=
  funext (fun _ => R_add_half ..)

def L : SL(2,ℤ) →* SL(2,ℝ) := (SpecialLinearGroup.map (Int.castRingHom ℝ)).comp labelSL

theorem L_smul (g) (r : ℝ) (v : V) : L g • (r • v) = r • L g • v :=
  smul_comm ..

theorem half_move (g n) : half (labelSL g • n) = L g • half n := by
  rw [half,half,L_smul,zcast_smul]; rfl

/-- Projective modular covariance data. -/
structure Cov (g : SL(2,ℤ)) where
  c : ℍ → ℂˣ
  U : Mat2
  unitary : U ∈ unitary Mat2
  row (τ v) : R (g • τ) (L g • v) = (c τ : ℂ) • (R τ v ᵥ* U)

namespace Cov

variable {g : SL(2,ℤ)} (p : Cov g)

theorem gate (τ v w) :
    M (g • τ) (L g • v) (L g • w) = (p.c τ : ℂ) • (M τ v w * p.U) := by
  ext σ j
  rw [Matrix.smul_apply,M_mul,M,of_apply,br_move,
    ←L_smul,←L_smul,← smul_add,p.row,Pi.smul_apply]
  simp only [smul_eq_mul]; ring

theorem row_weave (n τ v) :
    R τ v ᵥ* (p.U * P (labelSL g • n)) = R τ v ᵥ* (P n * p.U) := by
  have h := p.row τ (v + half n)
  rw [smul_add,←half_move,R_shift,half_move,br_move,p.row,R_shift,smul_vecMul,
    smul_vecMul,vecMul_vecMul,vecMul_vecMul] at h
  rw [smul_comm] at h
  exact smul_right_injective _ (ph _).ne_zero (smul_right_injective _ (p.c τ).ne_zero h)

theorem weave {τ v w} (h : IsUnit (M τ v w)) (n) :
    P n * p.U = p.U * P (labelSL g • n) := by
  apply h.mul_right_inj.mp
  ext
  rw [M_mul, M_mul, p.row_weave]

theorem unit : IsUnit p.U :=
  ⟨⟨p.U, star p.U, p.unitary.2, p.unitary.1⟩,rfl⟩

theorem modular_of {τ v w} (p : Cov g) (h : IsUnit (M τ v w)) :
    ∃ (c : ℍ → ℂˣ) (U : Mat2), U ∈ _root_.unitary Mat2 ∧
      ((∀ n : Z, ∃ m : Z, labelSL g • n = n + 4 • m) → U = 1) ∧
      ∀ t a b, M (g • t) (L g • a) (L g • b) = (c t : ℂ) • (M t a b * U) := by
  by_cases hd : ∀ n : Z, ∃ m : Z, labelSL g • n = n + 4 • m
  · have hc : p.U = p.U 0 0 • (1 : Mat2) := by
      refine P_commutant (fun n => ?_)
      obtain ⟨m,hm⟩ := hd n
      rw [p.weave h,hm,P_mod]
    have hu : p.U 0 0 ≠ 0 := by
      intro hz
      rw [hz,zero_smul] at hc
      exact p.unit.ne_zero hc
    refine ⟨fun t => p.c t * Units.mk0 _ hu, 1, one_mem _, fun _ => rfl, ?_⟩
    intro t a b
    rw [p.gate,Units.val_mul,Units.val_mk0, mul_smul]
    conv_lhs => rw [hc]
    rw [mul_smul_comm]
  · exact ⟨p.c,p.U,p.unitary,fun h' => (hd h').elim,p.gate⟩

end Cov
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Theta
