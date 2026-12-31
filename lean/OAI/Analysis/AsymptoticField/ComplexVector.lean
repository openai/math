module

public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Scalar

/-! # Complexification for Colombeau three-space -/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open scoped Matrix Matrix.Norms.Elementwise
open Matrix

variable [Scale]

/-- Complexify a vector. -/
def cVec : AsymptoticVector3 →ₛₗ[algebraMap 𝓡 𝓒] (Fin 3 → 𝓒) where
  toFun v := fun i => v i
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

/-- Complexify a matrix. -/
def cMat : AsymptoticMatrix3 →+* Matrix (Fin 3) (Fin 3) 𝓒 :=
  (algebraMap 𝓡 𝓒).mapMatrix

variable (A : AsymptoticMatrix3) (v w : AsymptoticVector3)

lemma cVec_apply (i) : cVec v i = v i := rfl

lemma cMat_apply (i j) : cMat A i j = A i j := rfl

lemma cVec_mulVec : cVec (A *ᵥ v) = cMat A *ᵥ cVec v :=
  funext ((algebraMap 𝓡 𝓒).map_mulVec A v)

lemma cVec_dot : cVec v ⬝ᵥ cVec w = (↑(v ⬝ᵥ w) : 𝓒) :=
  ((algebraMap 𝓡 𝓒).map_dotProduct v w).symm

lemma star_cVec : star (cVec v) = cVec v := by
  funext; simp [cVec_apply]

lemma cMat_transpose : cMat Aᵀ = (cMat A)ᵀ := rfl

lemma cMat_adj : cMat A.adjugate = (cMat A).adjugate :=
  RingHom.map_adjugate (algebraMap 𝓡 𝓒) _

lemma det_cMat : (cMat A).det = (A.det : 𝓒) :=
  ((algebraMap 𝓡 𝓒).map_det A).symm

lemma norm_cVec : ‖cVec v‖ = ‖v‖ := by
  rw [Pi.norm_def, Pi.norm_def]
  congr 2
  funext i; ext; simp [cVec_apply]

lemma norm_cMat : ‖cMat A‖ = ‖A‖ := by
  rw [Matrix.norm_def, Matrix.norm_def, Pi.norm_def, Pi.norm_def]
  congr 2
  funext i; ext
  exact norm_cVec _

end AsymptoticField

end

end OAI.Analysis
