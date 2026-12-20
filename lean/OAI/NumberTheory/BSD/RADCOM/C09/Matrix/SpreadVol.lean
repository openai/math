module
public import OAI.NumberTheory.BSD.RADCOM.C09.Center.BaseLaw
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Quaternion Topology Classical

namespace Sky

variable {G : QGroup} {a : ℕ} (S : Sky G a)
variable {J K : Type} [Finite J] [Finite K]

/-- Spread slots `J`; individual slots `K` with background `B`.
The determinant is clipped (`detP`) to handle singular or indefinite spread blocks. -/
def spreadVol (B : Edges K Packet) (D : HMat (J ⊕ K)) : ℝ :=
  D.ul.detP ^ a * S.center B (D.ul.schur D.ur D.lr)

theorem spreadVol_block (B : Edges K Packet)
    (A : HMat J) (X : QMat J K) (C : HMat K) :
    S.spreadVol B (A.block X C) = A.detP ^ a * S.center B (A.schur X C) := by
  simp only [spreadVol, HMat.ul_block, HMat.ur_block, HMat.lr_block]

theorem spreadVol_of_posDef (B : Edges K Packet) {D : HMat (J ⊕ K)}
    (h : D.ul.PosDef) :
    S.spreadVol B D = D.ul.det ^ a * S.center B (D.ul.schur D.ur D.lr) := by
  rw [spreadVol, HMat.detP, ite_eq_left h]

theorem spreadVol_nonneg [S.BaseLaw] (B : Edges K Packet) (D : HMat (J ⊕ K)) :
    0 ≤ S.spreadVol B D :=
  mul_nonneg (pow_nonneg (HMat.detP_nonneg _) _) (S.center_nonneg _ _)

theorem spreadVol_of_not_posDef [S.Basic] (B : Edges K Packet) {D : HMat (J ⊕ K)}
    (h : ¬ D.ul.PosDef) :
    S.spreadVol B D = 0 := by
  rw [spreadVol, HMat.detP, ite_eq_right h, zero_pow (Basic.pos' S).ne', zero_mul]

end Sky

end OAI.NumberTheory.BSD.RADCOM.C09
