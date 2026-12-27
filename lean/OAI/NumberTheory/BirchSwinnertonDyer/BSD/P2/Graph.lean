module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistGeometry
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

/-- Energy of a seam. -/
class RREnergy (S : Type*) [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S] where
  rrEnergy : S → ℝ
  nonneg (s) : 0 ≤ rrEnergy s
  eq_zero {s} : rrEnergy s = 0 ↔ s ∈ nulls S
  rev_eq (s) : rrEnergy (rev s) = rrEnergy s

export RREnergy (rrEnergy)

variable {I P S : Type*}
variable [AddCommGroup S] [PartialOrder S] [SeamFlip S] [Nulls S]

namespace SeamTuple

/-- All seams internal to `s` are null. -/
def NullOn (E : SeamTuple I S) (s : Set I) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, E i j ∈ nulls S

/-- Among seams internal to `s`, all nonnull seams have an endpoint `i`. -/
def StarOn (E : SeamTuple I S) (s : Set I) (i : I) : Prop :=
  E.NullOn (s \ {i})

@[simp] theorem nullOn_univ {E : SeamTuple I S} : E.NullOn Set.univ ↔ E.Null := by
  simp [NullOn, Null]

end SeamTuple

variable [RREnergy S]

attribute [simp] RREnergy.rev_eq RREnergy.eq_zero

@[simp] theorem rrEnergy_zero : rrEnergy (0 : S) = 0 := by simp

theorem SeamTuple.rrEnergy_symm (E : SeamTuple I S) (i j : I) :
    rrEnergy (E i j) = rrEnergy (E j i) := by
  rw [← E.symm, RREnergy.rev_eq]

namespace Twist

/-- The graph Γ of nonnull seams. -/
def graph (D : Twist I P S) : SimpleGraph I where
  Adj i j := D.seam i j ∉ nulls S
  symm := by
    constructor
    intro i j
    rw [← RREnergy.eq_zero, ← RREnergy.eq_zero, D.seam.rrEnergy_symm]
    exact id
  loopless := ⟨fun i => by simp⟩

@[simp] theorem graph_adj {D : Twist I P S} {i j : I} :
    D.graph.Adj i j ↔ D.seam i j ∉ nulls S := Iff.rfl

open scoped Classical

variable [AddCommGroup P] [PartialOrder P] [Mass P ℝ] [Mass S ℝ]

/-- Cases in which the peeling formula applies: forests, or when a succession
of zero-leaf paired deletions reaches a forest. -/
inductive Peels (D : Twist I P S) : Finset I → Prop where
  | acyclic {s : Finset I} : (D.graph.induce s).IsAcyclic → Peels D s
  | leaf {s} {i j} : i ∈ s → j ∈ s → i ≠ j → D.width i = 0 →
      (∀ k ∈ s, k ≠ j → D.seam i k ∈ nulls S) →
      Peels D ((s.erase i).erase j) → Peels D s

/-- Riemann–Roch matrix. -/
def rrMatrix (D : Twist I P S) : Matrix I I ℝ :=
  Matrix.of (fun i j => if i = j then D.width i else √(rrEnergy (D.seam i j)))

@[simp] theorem rrMatrix_diag (D : Twist I P S) (i) : D.rrMatrix i i = D.width i := by
  simp [rrMatrix]

theorem rrMatrix_off (D : Twist I P S) {i j} (h : i ≠ j) :
    D.rrMatrix i j = √(rrEnergy (D.seam i j)) := by simp [rrMatrix, h]

theorem rrMatrix_transpose (D : Twist I P S) : D.rrMatrix.transpose = D.rrMatrix := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases h : i = j
  · subst j; rfl
  · rw [D.rrMatrix_off h, D.rrMatrix_off (Ne.symm h), D.seam.rrEnergy_symm]

/-- Principal minor on the active axes `s`. -/
def rrDet (D : Twist I P S) (s : Finset I) : ℝ :=
  (D.rrMatrix.submatrix (fun x : s => (x : I)) (fun x : s => (x : I))).det

/-- Value for a star with centre `i`. -/
def rrStar (D : Twist I P S) (s : Finset I) (i : I) : ℝ :=
  ∏ j ∈ s, D.width j -
    ∑ j ∈ s.erase i, rrEnergy (D.seam i j) * ∏ k ∈ (s.erase i).erase j, D.width k

end Twist
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
