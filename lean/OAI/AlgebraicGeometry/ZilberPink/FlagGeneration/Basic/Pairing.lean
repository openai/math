module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorAlgebra
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-!
Operations on Hodge-polarization pairings. Adapting and reusing
the release libraries (esp. OAI.NumberTheory.Transcendence.MumfordTate.Spec and OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLift).
Note Pairing.Q is Hermitian (so the dual uses inverse *transpose*).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing

open Matrix Groups
open scoped Kronecker

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

def tensor (A : Pairing n) (B : Pairing m) : Pairing (n × m) :=
  OAI.NumberTheory.Transcendence.IteratedPeriods.tensorPairing A B

def dual (A : Pairing n) : Pairing n where
  Q := A.Q⁻¹ᵀ
  herm := A.herm.inv.transpose
  isUnit := (isUnit_transpose _).mpr (mat_inv_unit A.isUnit)
  L := A.L

def sum (A : Pairing n) (B : Pairing m) : Pairing (n ⊕ m) where
  Q := fromBlocks A.Q 0 0 B.Q
  herm := by simp [IsHermitian, fromBlocks_conjTranspose, A.herm.eq, B.herm.eq]

  isUnit := (glSum (A.isUnit.unit, B.isUnit.unit)).isUnit
  L := max A.L B.L

variable (n) in
def unit : Pairing n where
  Q := 1
  herm := isHermitian_one
  isUnit := isUnit_one
  L := 0

variable {A : Pairing n} {B : Pairing m}
variable {S : Mat n} {T : Mat m}

lemma Isom.tensor (h : A.Isom S) (k : B.Isom T) :
    (A.tensor B).Isom (S ⊗ₖ T) :=
  OAI.NumberTheory.Transcendence.IteratedPeriods.tensorPairing_isom h k

lemma dual_transform (A : Pairing n) (S : Mat n) :
    S⁻¹ᵀᴴ * A.dual.Q * S⁻¹ᵀ = (Sᴴ * A.Q * S)⁻¹ᵀ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← conjTranspose_nonsing_inv,
    transpose_mul, transpose_mul]
  rfl

lemma Isom.dual (h : A.Isom S) : A.dual.Isom S⁻¹ᵀ := by
  unfold Isom
  rw [dual_transform, h]
  rfl

lemma Isom.glDual {g : GL n ℂ} (h : A.Isom g.val) : A.dual.Isom (glDual g).val := by
  rw [glDual_val, GeneralLinearGroup.coe_inv]
  exact h.dual

lemma sum_transform (A : Pairing n) (B : Pairing m) (S : Mat n) (T : Mat m) :
    (fromBlocks S 0 0 T)ᴴ * (A.sum B).Q * (fromBlocks S 0 0 T) =
      fromBlocks (Sᴴ * A.Q * S) 0 0 (Tᴴ * B.Q * T) := by
  simp [sum, fromBlocks_conjTranspose, fromBlocks_multiply]

lemma Isom.sum (h : A.Isom S) (k : B.Isom T) :
    (A.sum B).Isom (fromBlocks S 0 0 T) := by
  unfold Isom
  rw [sum_transform, h, k]
  rfl

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing
