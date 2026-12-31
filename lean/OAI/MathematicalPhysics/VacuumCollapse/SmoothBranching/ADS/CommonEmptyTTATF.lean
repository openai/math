module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterCore

/-!
# Angular tracefree projection

Algebra used for the Weyl wall trace in ADS qecho. Three-dimensional
spatial polarizations, projection onto (symmetric) angular tracefree
components normal to a given direction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section

open Matrix

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

def IsATF (n : Fin 3 → F) (A : Matrix (Fin 3) (Fin 3) E) : Prop :=
  IsSTF A ∧ A *ᵥ (algebraMap F E ∘ n) = 0

namespace ATF

def tang (n : Fin 3 → E) : Matrix (Fin 3) (Fin 3) E :=
  1 - vecMulVec n n

end ATF

open ATF

/-- Angular tracefree projection. `n` is to have unit length. -/
def atf (n : Fin 3 → F) (A : Matrix (Fin 3) (Fin 3) E) : Matrix (Fin 3) (Fin 3) E :=
  let P := tang (algebraMap F E ∘ n)
  let B := P * ((2 : E)⁻¹ • (A + Aᵀ)) * P
  B - (B.trace / 2) • P

namespace ATF

theorem tang_mulVec {u : Fin 3 → E} (h : u ⬝ᵥ u = 1) : tang u *ᵥ u = 0 := by
  rw [tang, sub_mulVec, one_mulVec, vecMulVec_mulVec, h, MulOpposite.op_one, one_smul, sub_self]

theorem trace_tang {u : Fin 3 → E} (h : u ⬝ᵥ u = 1) : (tang u).trace = 2 := by
  rw [tang, trace_sub, trace_one, Fintype.card_fin, trace_vecMulVec, h]
  norm_num

theorem transpose_tang (u : Fin 3 → E) : (tang u)ᵀ = tang u := by
  rw [tang, transpose_sub, transpose_one, transpose_vecMulVec]

theorem mul_tang {u : Fin 3 → E} {A : Matrix (Fin 3) (Fin 3) E} (h : A *ᵥ u = 0) :
    A * tang u = A := by
  rw [tang, mul_sub, Matrix.mul_one, mul_vecMulVec, h, zero_vecMulVec, sub_zero]

theorem tang_mul {u : Fin 3 → E} {A : Matrix (Fin 3) (Fin 3) E} (h : Aᵀ *ᵥ u = 0) :
    tang u * A = A := by
  rw [tang, sub_mul, Matrix.one_mul, vecMulVec_mul, ← mulVec_transpose, h, vecMulVec_zero, sub_zero]

theorem tang_mul_tang {u : Fin 3 → E} (h : u ⬝ᵥ u = 1) : tang u * tang u = tang u :=
  mul_tang (tang_mulVec h)

end ATF

theorem atf_add (n : Fin 3 → F) (A B : Matrix (Fin 3) (Fin 3) E) :
    atf n (A+B) = atf n A + atf n B := by
  simp only [atf]
  rw [transpose_add, add_add_add_comm, smul_add, mul_add, add_mul, trace_add, add_div, add_smul]
  abel

theorem atf_smul (n : Fin 3 → F) (c : E) (A : Matrix (Fin 3) (Fin 3) E) :
    atf n (c • A) = c • atf n A := by
  simp only [atf]
  rw [transpose_smul, ← smul_add, smul_comm _ c, Matrix.mul_smul, Matrix.smul_mul,
    trace_smul, smul_eq_mul, mul_div_assoc, mul_smul, smul_sub]

variable [CharZero E] {n : Fin 3 → F} {A : Matrix (Fin 3) (Fin 3) E}

theorem isATF_atf (hn : n ⬝ᵥ n = 1) (A : Matrix (Fin 3) (Fin 3) E) :
    IsATF n (atf n A) := by
  have h : (algebraMap F E ∘ n) ⬝ᵥ (algebraMap F E ∘ n) = 1 := by
    rw [← RingHom.map_dotProduct, hn, map_one]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [atf]
  · rw [transpose_sub, transpose_mul, transpose_mul, transpose_tang, transpose_smul,
      transpose_add, transpose_transpose, add_comm A, Matrix.mul_assoc, transpose_smul,
      transpose_tang]
  · rw [trace_sub, trace_smul, trace_tang h, smul_eq_mul, div_mul_cancel₀ _ (by norm_num),
      sub_self]
  · rw [sub_mulVec, smul_mulVec, ←mulVec_mulVec, tang_mulVec h, mulVec_zero, smul_zero, sub_self]

theorem atf_eq_of_symm (n : Fin 3 → F) (h : Aᵀ = A) :
    atf n A =
      let P := tang (algebraMap F E ∘ n)
      P * A * P - ((P * A * P).trace / 2) • P := by
  simp only [atf]
  rw [h, ← two_smul E A, inv_smul_smul₀ (by norm_num : (2 : E) ≠ 0)]

namespace IsATF

theorem atf_eq (h : IsATF n A) : atf n A = A := by
  have h' : Aᵀ *ᵥ (algebraMap F E ∘ n) = 0 := by rw [h.1.transpose, h.2]
  rw [atf_eq_of_symm n h.1.transpose]
  dsimp only
  rw [tang_mul h', mul_tang h.2, h.1.trace, zero_div, zero_smul, sub_zero]

theorem trace_mul_atf (h : IsATF n A) (B : Matrix (Fin 3) (Fin 3) E) :
    (A * atf n B).trace = (A * B).trace := by
  have h' : Aᵀ *ᵥ (algebraMap F E ∘ n) = 0 := by rw [h.1.transpose, h.2]
  simp only [atf]
  rw [mul_sub, trace_sub, Matrix.mul_smul A, mul_tang h.2, trace_smul, h.1.trace,
    smul_zero, sub_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_tang h.2,
    trace_mul_cycle, tang_mul h', Matrix.mul_smul, trace_smul, mul_add, trace_add]
  nth_rw 2 [← h.1.transpose]
  rw [trace_transpose_mul, ← two_smul E, inv_smul_smul₀ (by norm_num : (2 : E) ≠ 0)]

end IsATF

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
