module

public import Mathlib.Analysis.Normed.Ring.Ultra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Stability in equal characteristic

Interface for fields of topological transcendence degree one,
and for higher-dimensional pure-value extensions.
-/

@[expose] public section

open IntermediateField

namespace OAI.AlgebraicGeometry.Langlands.Stability

/-- The copy of `k` in `K` lifts the residue field. -/
def Represents (k K : Type*) [Field k] [NormedField K] [Algebra k K] : Prop :=
  (∀ x : k, x ≠ 0 → ‖algebraMap k K x‖ = 1) ∧
    ∀ x : K, ‖x‖ ≤ 1 → ∃ t : k, ‖x - algebraMap k K t‖ < 1

/-- A tuple has independent values modulo base. -/
def Independent (K : Type*) [NormedField K] {L : Type*} [NormedField L]
    {ι : Type*} [Fintype ι] (x : ι → L) : Prop :=
  (∀ i, x i ≠ 0) ∧ ∀ (c : K) (m : ι → ℤ), (∏ i, ‖x i‖ ^ m i) = ‖c‖ → m = 0

/-- A tuple of independent values such that Laurent polynomials are dense. -/
def ValueChart (K : Type*) [NormedField K] {L : Type*} [NormedField L] [Algebra K L]
    {ι : Type*} [Fintype ι] (x : ι → L) : Prop :=
  Independent K x ∧ Dense (Algebra.adjoin K (Set.range x ∪ Set.range fun i => (x i)⁻¹) : Set L)

/-- A trivial-valued residue function field lifts and spans densely. -/
def ConstChart (k K L : Type*) [Field k] [NormedField K] [NormedField L] [Algebra k L]
    [Algebra K L] : Prop :=
  ∃ R : IntermediateField k L, Represents R L ∧ Dense (Submodule.span K (R : Set L) : Set L) ∧
    ∃ t : R, Transcendental k t ∧ FiniteDimensional k⟮t⟯ R

/-- Conclusion needed for curves. First case (`L` residue `k`) includes `L = K`. -/
def CurveThm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime]
    (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
      [IsAlgClosed K] [CharP K p]
    (F L : Type) [NormedField F] [NormedField L]
      [IsUltrametricDist F] [IsUltrametricDist L] [CompleteSpace F] [CompleteSpace L]
      [NormedAlgebra K F] [NormedAlgebra K L] [NormedAlgebra F L]
      [IsScalarTower K F L] [FiniteDimensional F L]
    (k : Type) [Field k] [IsAlgClosed k] [Algebra k K] [Algebra k L] [IsScalarTower k K L],
    Represents k K →
    ∀ x : F, Dense (K⟮x⟯ : Set F) →
      (Represents k L ∧ ∃ y : L, ‖y‖ ≤ 1 ∧ Dense (K⟮y⟯ : Set L)) ∨ ConstChart k K L

/-- Stability for pure value extensions, with lattice index and leading monomials. -/
def ValueThm : Prop :=
  ∀ (p : ℕ) [Fact p.Prime]
    (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
      [IsAlgClosed K] [CharP K p]
    (F L : Type) [NormedField F] [NormedField L]
      [IsUltrametricDist F] [IsUltrametricDist L] [CompleteSpace F] [CompleteSpace L]
      [NormedAlgebra K F] [NormedAlgebra K L] [NormedAlgebra F L]
      [IsScalarTower K F L] [FiniteDimensional F L]
    (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → F),
    ValueChart K x →
      ∃ (y : ι → L) (M : Matrix ι ι ℤ) (c : ι → K), ValueChart K y ∧
        M.det.natAbs = Module.finrank F L ∧
        ∀ i, ‖algebraMap F L (x i) - algebraMap K L (c i) * ∏ j, y j ^ M i j‖ < ‖x i‖

end OAI.AlgebraicGeometry.Langlands.Stability
