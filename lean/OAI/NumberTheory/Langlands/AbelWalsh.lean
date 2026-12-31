module

public import OAI.NumberTheory.Langlands.MatIso.MatIsoOps
public import OAI.NumberTheory.Langlands.Walsh.Walsh

/-!
# Walsh isomorphism and gates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace MatIso

variable {ι : Type*} [Finite ι]

/-- Walsh matrix as a coordinate isomorphism. -/
def walsh (ι : Type*) [Finite ι] : MatIso (ι → Bool) (ι → Bool) where
  mat := Walsh.matrix ι
  invMat := Walsh.inverse ι
  mat_inverse := Walsh.matrix_inverse
  inverse_mat := Walsh.inverse_matrix

@[simp] theorem mat_walsh : (walsh ι).mat = Walsh.matrix ι := rfl

@[simp] theorem mat_walsh_symm : (walsh ι).symm.mat = Walsh.inverse ι := rfl

/-- Diagonal signs conjugate to shifts. -/
def walshSign (u : ι → Bool) : MatIso (ι → Bool) (ι → Bool) :=
  walsh ι * ofEquiv (Walsh.shift u) * (walsh ι)⁻¹

theorem walsh_mul_shift (u : ι → Bool) :
    walsh ι * ofEquiv (Walsh.shift u) = walshSign u * walsh ι := by
  simp [walshSign]

theorem mat_walshSign [DecidableEq (ι → Bool)] (u : ι → Bool) :
    (walshSign u).mat = Matrix.diagonal (Walsh.chi u) := by
  let := Fintype.ofFinite (ι → Bool)
  have e : (ofEquiv (Walsh.shift u)).mat =
      Matrix.of (fun i j => if i = Walsh.shift u j then 1 else 0) :=
    Matrix.ext (fun i j => mat_ofEquiv_apply ..)
  rw [walshSign, mat_mul, mat_mul, mat_walsh, e, Walsh.matrix_shift,
    inv_def, mat_walsh_symm, Matrix.mul_assoc, Walsh.matrix_inverse, Matrix.mul_one]

end MatIso

namespace Walsh

variable (ι : Type*)

def shear : Equiv.Perm ((ι → Bool) × (ι → Bool)) where
  toFun x := (x.1, shift x.1 x.2)
  invFun x := (x.1, (shift x.1).symm x.2)
  left_inv _ := Prod.ext rfl (Equiv.symm_apply_apply ..)
  right_inv _ := Prod.ext rfl (Equiv.apply_symm_apply ..)

def opposite : Equiv.Perm ((ι → Bool) × (ι → Bool)) :=
  (Equiv.prodComm ..).trans ((shear ι).trans (Equiv.prodComm ..))

open MatIso

/-- Simultaneous Walsh transform conjugates the two binary shears. -/
theorem shear_walsh [Finite ι] :
    (ofEquiv (shear ι)).trans ((walsh ι).kronecker (walsh ι)) =
      ((walsh ι).kronecker (walsh ι)).trans (ofEquiv (opposite ι)) := by
  apply MatIso.ext
  rw [mat_ofEquiv_trans, mat_trans_ofEquiv]
  ext ⟨a,b⟩ ⟨c,d⟩
  change chi a c * chi b (xor c d) = chi (xor b a) c * chi b d
  rw [chi_xor, xor_chi, mul_comm (chi b c) (chi a c), mul_assoc]

end Walsh

end OAI.NumberTheory.Langlands
