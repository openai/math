module

public import OAI.Analysis.VectorCalculus.Linear

/-! # Matrix conventions

`Mat m n 𝕜` is a continuous linear map. In particular matrix norms are
operator norms. Use inherited `A.comp B`, `A * B` (square), `A.det`,
`A.inverse` (returns zero in the noninvertible case). `transp` is ordinary
transpose (no conjugation). `jac` for a complex vector valued function
extends the derivative in real spatial variables complex linearly.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace VectorCalculus
open scoped FastVector

/-- Euclidean matrix as operator. -/
abbrev Mat (m n : ℕ) (𝕜 : Type := ℝ) [RCLike 𝕜] := V n 𝕜 →L[𝕜] V m 𝕜

section

variable {m n : ℕ} {𝕜 : Type} [RCLike 𝕜]

def mentry (A : Mat m n 𝕜) (i : Fin m) (j : Fin n) : 𝕜 := A (unitVec j) i

/-- Linear correspondence with matrices in Mathlib. -/
def matEquiv : Matrix (Fin m) (Fin n) 𝕜 ≃ₗ[𝕜] Mat m n 𝕜 :=
  Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap

/-- Assemble from entries. -/
def matOf (a : Fin m → Fin n → 𝕜) : Mat m n 𝕜 := matEquiv (Matrix.of a)

/-- Matrix acting by diagonal multiplication. -/
def matDiag (s : Fin n → 𝕜) : Mat n n 𝕜 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 fun i => s i * x i
    map_add' := by intros; ext; simp [mul_add]
    map_smul' := by intros; ext; simp [mul_left_comm]
  }

def transp (A : Mat m n 𝕜) : Mat n m 𝕜 :=
  matOf fun j i => mentry A i j

def mtrace (A : Mat n n 𝕜) : 𝕜 := ∑ i, mentry A i i

def adjug (A : Mat n n 𝕜) : Mat n n 𝕜 :=
  matEquiv (matEquiv.symm A).adjugate

/-- Cofactor, i.e. transpose of adjugate. -/
def cof (A : Mat n n 𝕜) : Mat n n 𝕜 := transp (adjug A)

/-- Outer product (bilinear). -/
def outer (v : V m 𝕜) (w : V n 𝕜) : Mat m n 𝕜 :=
  matOf fun i j => v i * w j

def ofRealMat (𝕜 : Type) [RCLike 𝕜] (A : Mat m n) : Mat m n 𝕜 :=
  matOf fun i j => RCLike.ofReal (mentry A i j)

/-- Jacobian with derivative columns. -/
def jacobian (u : V n → V m 𝕜) (x : V n) : Mat m n 𝕜 :=
  matOf fun i j => partialDeriv j u x i

/-- Rowwise divergence. -/
def matrixDivergence (u : V n → Mat m n 𝕜) (x : V n) : V m 𝕜 :=
  ∑ j, partialDeriv j u x (unitVec j)

variable (𝕜)

def outerCLM : V m 𝕜 →L[𝕜] V n 𝕜 →L[𝕜] Mat m n 𝕜 :=
  let e (d : ℕ) := (EuclideanSpace.equiv (Fin d) 𝕜).toLinearEquiv.toLinearMap
  bilToCLM (((vecMulVecBilin 𝕜 𝕜).compl₁₂ (e m) (e n)).compr₂ matEquiv.toLinearMap)

@[simp] theorem outerCLM_apply (v : V m 𝕜) (w : V n 𝕜) :
    outerCLM 𝕜 v w = outer v w := rfl

end

/-! ## Coefficients of first order differential operators -/

variable {d m : ℕ} {𝕜 : Type} [RCLike 𝕜]

def gradCoeff (i : Fin d) : 𝕜 →L[𝕜] V d 𝕜 :=
  ContinuousLinearMap.toSpanSingleton 𝕜 (unitVec i)

def divgCoeff (i : Fin d) : V d 𝕜 →L[𝕜] 𝕜 :=
  EuclideanSpace.proj i

def curlCoeff (i : Fin 3) : V 3 𝕜 →L[𝕜] V 3 𝕜 :=
  crossCLM 𝕜 (unitVec i)

def jacCoeff (i : Fin d) : V m 𝕜 →L[𝕜] Mat m d 𝕜 :=
  (outerCLM 𝕜).flip (unitVec i)

def matDivCoeff (i : Fin d) : Mat m d 𝕜 →L[𝕜] V m 𝕜 :=
  ContinuousLinearMap.apply 𝕜 _ (unitVec i)

end VectorCalculus

end

end OAI.Analysis
