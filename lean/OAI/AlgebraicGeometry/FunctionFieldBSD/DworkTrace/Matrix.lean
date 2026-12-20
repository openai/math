module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.WDefs
public import Mathlib.Data.Matrix.Basic

/-!
# Finite window Frobenius matrices
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index

open La

variable {I : Type} {p : ℕ} [Fact p.Prime]

abbrev Coefs (p : ℕ) [Fact p.Prime] (I : Type) := I → I → ℤ → ℤ_[p]

/-- Matrix of applying Frobenius t ↦ t^p, then multiplying by the
Laurent series matrix P, then cutting back to window. -/
def winMat (P : Coefs p I) (M : ℕ) : Matrix (I × win M) (I × win M) ℤ_[p] :=
  Matrix.of fun a b => P a.1 b.1 (a.2.val - p * b.2.val)

def hor [DecidableEq I] (P : Coefs p I) (diag : I → ℕ) (M z : ℕ) :=
  Matrix.diagonal (fun i => (diag i.1 : ℤ_[p])) - z • winMat P M

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index
