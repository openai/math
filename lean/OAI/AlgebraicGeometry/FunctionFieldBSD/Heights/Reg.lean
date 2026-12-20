module

public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
## Regulators

For a biadditive pairing of abelian groups valued in the rationals,
the regulator is the absolute determinant on a pair of ℤ-bases modulo torsion.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Cardinality of the torsion subgroup. -/
def torOrd (X : Type*) [AddCommGroup X] : ℕ :=
  Nat.card (Submodule.torsion ℤ X)

/-- Quotient by torsion. -/
abbrev ModTor (X : Type*) [AddCommGroup X] : Type _ :=
  X ⧸ Submodule.torsion ℤ X

abbrev modTor (X : Type*) [AddCommGroup X] : X →ₗ[ℤ] ModTor X :=
  (Submodule.torsion ℤ X).mkQ

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The tuple x is a basis modulo torsion. -/
def BasisMod {ι : Type*} (x : ι → X) : Prop :=
  ∃ b : Module.Basis ι ℤ (ModTor X), ∀ i, modTor X (x i) = b i

/-- r is the absolute determinant on bases modulo torsion.
Includes the rank-zero case with determinant 1. -/
def IsRegulator (h : X →+ Y →+ ℚ) (r : ℚ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → X) (y : Fin n → Y), BasisMod x ∧ BasisMod y ∧
    r = |(Matrix.of (fun i j => h (x i) (y j))).det|

end OAI.AlgebraicGeometry.FunctionFieldBSD
