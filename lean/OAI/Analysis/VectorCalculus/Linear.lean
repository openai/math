module

public import Mathlib.LinearAlgebra.CrossProduct
public import OAI.Analysis.VectorCalculus.ScopedInstances

/-! # Bundled maps for the elementary operations -/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace VectorCalculus
open scoped FastVector

/-- Promote a bilinear map on finite-dimensional spaces to a CLM-valued CLM. -/
def bilToCLM {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] G) : E →L[𝕜] F →L[𝕜] G :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

variable {d : ℕ} (𝕜 : Type) [RCLike 𝕜]

def dotCLM : V d 𝕜 →L[𝕜] V d 𝕜 →L[𝕜] 𝕜 := by
  refine bilToCLM (LinearMap.mk₂ 𝕜 dot ?_ ?_ ?_ ?_)
  · intros; simp [dot, add_mul, Finset.sum_add_distrib]
  · intros; simp [dot, mul_assoc, Finset.mul_sum]
  · intros; simp [dot, mul_add, Finset.sum_add_distrib]
  · intro c _ _; simp [dot, mul_left_comm _ c, Finset.mul_sum]

@[simp] theorem dotCLM_apply (v w : V d 𝕜) : dotCLM 𝕜 v w = dot v w := rfl

def crossCLM : V 3 𝕜 →L[𝕜] V 3 𝕜 →L[𝕜] V 3 𝕜 :=
  let e := (EuclideanSpace.equiv (Fin 3) 𝕜).toLinearEquiv
  bilToCLM ((crossProduct.compl₁₂ e.toLinearMap e.toLinearMap).compr₂ e.symm.toLinearMap)

@[simp] theorem crossCLM_apply (v w : V 3 𝕜) : crossCLM 𝕜 v w = cross v w := rfl

/-- Apply a real-linear scalar conversion componentwise. -/
def mapVec {K K' : Type} [RCLike K] [RCLike K'] (f : K →L[ℝ] K') :
    V d K →L[ℝ] V d K' :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => f.comp ((EuclideanSpace.proj i).restrictScalars ℝ))

@[simp] theorem mapVec_apply {K K' : Type} [RCLike K] [RCLike K'] (f : K →L[ℝ] K')
    (v : V d K) (i : Fin d) : mapVec f v i = f (v i) := rfl

/-- Include real vectors. -/
def ofRealVec : V d →L[ℝ] V d 𝕜 := mapVec RCLike.ofRealCLM

/-- Take real part. -/
def reVec : V d 𝕜 →L[ℝ] V d := mapVec RCLike.reCLM

/-- Take imaginary part. -/
def imVec : V d 𝕜 →L[ℝ] V d := mapVec RCLike.imCLM

@[simp] theorem ofRealVec_apply (v : V d) (i : Fin d) : ofRealVec 𝕜 v i = (v i : 𝕜) := rfl
@[simp] theorem reVec_apply (v : V d 𝕜) (i : Fin d) : reVec 𝕜 v i = RCLike.re (v i) := rfl
@[simp] theorem imVec_apply (v : V d 𝕜) (i : Fin d) : imVec 𝕜 v i = RCLike.im (v i) := rfl

variable {𝕜}

/-- Conjugate a vector. -/
def conjVec : V d 𝕜 →L[ℝ] V d 𝕜 := mapVec RCLike.conjCLE.toContinuousLinearMap

end VectorCalculus

end

end OAI.Analysis
