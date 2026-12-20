module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Pleasant
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

/-!
# Pleasant functions on quaternionic matrices
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss Topology

namespace OAI.NumberTheory.BSD.RADCOM
public section

open scoped Quaternion
variable {ι κ γ : Type}

@[fun_prop] theorem Gauss.Pleasant.quaternion_re :
    Pleasant (fun x : ℍ ↦ x.re) :=
  linear (E := ℍ) (QuaternionAlgebra.reₗ (-1) 0 (-1))

namespace QMat

@[fun_prop] theorem pleasant_entry (i : ι) (j : κ) :
    Pleasant (fun A : QMat ι κ ↦ A i j) :=
  Pleasant.clm (entryL i j)

@[fun_prop] theorem pleasant_tr [Finite ι] :
    Pleasant (fun A : QMat ι ι ↦ A.tr) :=
  Pleasant.clm trL

@[fun_prop] theorem pleasant_adj :
    Pleasant (fun A : QMat ι κ ↦ A.adj) :=
  Pleasant.of_lipschitz adjₗᵢ.isometry.lipschitzWith

@[fun_prop] theorem pleasant_mul :
    Pleasant (fun p : QMat ι κ × QMat κ γ ↦ p.1 * p.2) :=
  ((Pleasant.clm mulL).comp Pleasant.id.fst).clm_apply Pleasant.id.snd

end QMat

namespace HMat

@[fun_prop] theorem pleasant_mat :
    Pleasant (mat : HMat ι → QMat ι ι) := Pleasant.clm matL

@[fun_prop] theorem pleasant_diagonal (i : ι) :
    Pleasant (fun A : HMat ι ↦ A.diagonal i) :=
  Pleasant.quaternion_re.comp ((QMat.pleasant_entry i i).comp pleasant_mat)

@[fun_prop] theorem pleasant_tr [Finite ι] :
    Pleasant (tr : HMat ι → ℝ) :=
  QMat.pleasant_tr.comp pleasant_mat

@[fun_prop] theorem pleasant_quad :
    Pleasant (fun p : HMat ι × QCol ι ↦ p.1.quad p.2) := by
  unfold quad
  fun_prop

theorem pleasant_of_mat {X : Type*} [PseudoMetricSpace X] [Zero X]
    {f : X → HMat ι} (hc : Continuous f)
    (hf : Pleasant (fun x ↦ (f x).mat)) : Pleasant f :=
  hf.norm.mono_continuous hc (fun x ↦ by simp)

@[fun_prop] theorem pleasant_pull :
    Pleasant (fun p : HMat ι × QMat ι κ ↦ p.1.pull p.2) := by
  apply pleasant_of_mat continuous_pull
  simp only [mat_pull]
  fun_prop

@[fun_prop] theorem pleasant_push :
    Pleasant (fun p : HMat ι × QMat κ ι ↦ p.1.push p.2) := by
  apply pleasant_of_mat continuous_push
  simp only [mat_push]
  fun_prop

@[fun_prop] theorem pleasant_select [Finite κ] (f : κ → ι) :
    Pleasant (fun A : HMat ι ↦ A.select f) := by
  unfold select
  fun_prop

@[fun_prop] theorem pleasant_restr (s : Finset ι) :
    Pleasant (fun A : HMat ι ↦ A.restr s) := pleasant_select _

end HMat

namespace QMat

@[fun_prop] theorem pleasant_sq : Pleasant (sq : QMat ι κ → HMat κ) := by
  apply HMat.pleasant_of_mat continuous_sq
  simp only [HMat.mat_sq]
  fun_prop

@[fun_prop] theorem pleasant_cov : Pleasant (cov : QMat ι κ → HMat ι) := by
  apply HMat.pleasant_of_mat continuous_cov
  simp only [HMat.mat_cov]
  fun_prop

@[fun_prop] theorem pleasant_herm : Pleasant (herm : QMat ι ι → HMat ι) := by
  apply HMat.pleasant_of_mat continuous_herm
  simp only [HMat.mat_herm]
  fun_prop

end QMat

end
end OAI.NumberTheory.BSD.RADCOM
