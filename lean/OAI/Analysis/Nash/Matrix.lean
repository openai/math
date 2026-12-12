module

public import OAI.Analysis.Nash.Operations
public import OAI.NumberTheory.Transcendence.Eff.MatrixSA
public import Mathlib.Analysis.Matrix.Normed

/-!
# Complex Nash matrix germs

Complex matrix-valued germs are Nash if and only if their entries are Nash. The norm is the
elementwise matrix norm.
-/

public section

namespace OAI.Analysis.Nash.NashAt

open OAI.NumberTheory.Transcendence Geo Matrix
open scoped Matrix.Norms.Elementwise Kronecker

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [SACoord X]
  {x : X} {l m n p : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype p]
  {f : X → Matrix m n ℂ}

instance {k : Set ℝ} : SADist k (Matrix m n ℂ) :=
  inferInstanceAs (SADist k (m → n → ℂ))

lemma entries (hf : NashAt x f) (i : m) (j : n) :
    NashAt x (fun y => f y i j) := by
  change NashAt x (fun y i j => f y i j) at hf
  exact (hf.apply i).apply j

lemma matrix (hf : ∀ i j, NashAt x (fun y => f y i j)) : NashAt x f :=
  show NashAt x (fun y i j => f y i j) from pi fun i => pi (hf i)

@[fun_prop] lemma matrix_of {f : X → m → n → ℂ} (hf : ∀ i j, NashAt x (fun y => f y i j)) :
    NashAt x (fun y => Matrix.of (f y)) :=
  matrix hf

@[fun_prop] lemma transpose (hf : NashAt x f) : NashAt x (fun y => (f y)ᵀ) :=
  matrix fun i j => hf.entries j i

@[fun_prop] lemma submatrix (hf : NashAt x f) (a : l → m) (b : p → n) :
    NashAt x (fun y => (f y).submatrix a b) :=
  matrix fun i j => hf.entries (a i) (b j)

@[fun_prop] lemma matrix_mul {g : X → Matrix n p ℂ} (hf : NashAt x f) (hg : NashAt x g) :
    NashAt x (fun y => f y * g y) :=
  matrix fun i j => sum fun k _ => (hf.entries i k).mul (hg.entries k j)

@[fun_prop] lemma mulVec {v : X → n → ℂ} (hf : NashAt x f) (hv : NashAt x v) :
    NashAt x (fun y => f y *ᵥ v y) :=
  pi fun i => sum fun j _ => (hf.entries i j).mul (hv.apply j)

@[fun_prop] lemma kronecker {g : X → Matrix l p ℂ} (hf : NashAt x f) (hg : NashAt x g) :
    NashAt x (fun y => f y ⊗ₖ g y) :=
  matrix fun i j => (hf.entries i.1 j.1).mul (hg.entries i.2 j.2)

@[fun_prop] lemma fromBlocks {g : X → Matrix m p ℂ}
    {h : X → Matrix l n ℂ} {k : X → Matrix l p ℂ}
    (hf : NashAt x f) (hg : NashAt x g) (hh : NashAt x h) (hk : NashAt x k) :
    NashAt x (fun y => fromBlocks (f y) (g y) (h y) (k y)) := by
  apply matrix
  rintro (i|i) (j|j)
  · exact hf.entries i j
  · exact hg.entries i j
  · exact hh.entries i j
  · exact hk.entries i j

variable [DecidableEq n] {f : X → Matrix n n ℂ}

@[fun_prop] lemma det (hf : NashAt x f) : NashAt x (fun y => (f y).det) := by
  simp_rw [det_apply']
  fun_prop (disch := sadef)

@[fun_prop] lemma adjugate (hf : NashAt x f) : NashAt x (fun y => (f y).adjugate) := by
  refine matrix fun i j => ?_
  simp_rw [adjugate_apply]
  refine det (matrix fun k l => ?_)
  simp_rw [updateRow_apply, Pi.single_apply]
  split_ifs <;> fun_prop (disch := sadef)

@[fun_prop] lemma matrix_inv (hf : NashAt x f) (h : IsUnit (f x).det) :
    NashAt x (fun y => (f y)⁻¹) := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (hf.det.inv h.ne_zero).smul hf.adjugate

end OAI.Analysis.Nash.NashAt
