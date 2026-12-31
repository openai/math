module

public import OAI.NumberTheory.Langlands.LocalFieldReal
public import OAI.Analysis.Langlands.GaussDefs
public import Mathlib.Analysis.Matrix.Normed

/-!
# Archimedean Gaussian-polynomial tests

The dense subspaces of Schwartz spaces used in Rankin–Selberg theory
at archimedean places (Paper 6).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

open Analysis.Langlands

open scoped SchwartzMap Matrix.Norms.Elementwise
attribute [local instance low] archAlgebra

section

variable {K : Type} [NontriviallyNormedField K]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `Tr(x * conj x)` in the archimedean case. -/
def scalQuad (x : K) : ℝ := absDegree K * ‖x‖ ^ 2

/-- Sum of scalar quadratic forms on tuples. -/
def vecQuad (x : ι → K) : ℝ := ∑ i, scalQuad (x i)

/-- Sum of scalar quadratic forms on matrices. -/
def matQuad (x : Matrix ι κ K) : ℝ := ∑ i, vecQuad (x i)

end

variable (m n : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- Gaussian-polynomials on vectors. -/
def vecGauss : Submodule ℂ 𝓢(Fin n → K, ℂ) := gaussSubmodule vecQuad

/-- Gaussian-polynomials on matrices. -/
def matGauss : Submodule ℂ 𝓢(Matrix (Fin m) (Fin n) K, ℂ) := gaussSubmodule matQuad

end OAI.NumberTheory.Langlands.Arch
