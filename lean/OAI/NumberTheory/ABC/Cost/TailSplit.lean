module

public import OAI.NumberTheory.Transcendence.MatrixApprox.Defs

/-!
# The common kernel requirement

Part of the transport-data interface (Section 8.1).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)

variable {I X Y F : Type} {n : ℕ}

/-- Stack the matrices vertically (shared input space). -/
def vcat (A : I → Matrix Y X F) : Matrix (I × Y) X F :=
  Matrix.of fun p x => A p.1 p.2 x

/--
The transport discrepancies admit the splitting used in Section 12.1 to estimate
a horizontal flattening rank.

For each channel `j`, all the discrepancies have a common input space. They split into
`E`, bounded in rank *after* stacking the labels (equivalently, the intersection of
the kernels has small codimension), and `E'`, with a stronger rank bound per label.
-/
def HasSplit [Field F] [Fintype X]
    (lam κ B : ℝ) (Δ : I → Fin n → Matrix Y X F) : Prop :=
  ∀ j, ∃ E E' : I → Matrix Y X F,
    (∀ i, Δ i j = E i + E' i) ∧
    LowRank (Real.exp (-lam * B) * Fintype.card X) (vcat E) ∧
    ∀ i, LowRank (Real.exp (-κ * B) * Fintype.card X) (E' i)

end OAI.NumberTheory.ABC.Cost
