module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Common coordinate calculus definitions

`pd i f x` is the partial derivative at x in coordinate i; for f taking values in
*any* real normed space. In `pds [i,j] f`, i is the outermost (last applied) derivative.

Like `fderiv`, use with a function defined on a neighborhood and differentiable at the
point of interest. For one-sided derivatives there are also versions `pdWithin s`,
`pdsWithin s` for use on sets with `UniqueDiffOn`. These are not the same as `pd`
in general at boundary points.

`jacmat` is the Jacobian matrix (acts on columns).

`tx t x` packages spacetime coordinates (first time then space).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Set

variable {ι κ F : Type*} [DecidableEq ι]
variable [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

def pd (i : ι) (f : (ι → ℝ) → F) (x : ι → ℝ) : F :=
  fderiv ℝ f x (Pi.single i 1)

def pds (l : List ι) (f : (ι → ℝ) → F) : (ι → ℝ) → F :=
  List.rec (motive := fun _ => (ι → ℝ) → F) f (fun i _ => pd i) l

def pdWithin (s : Set (ι → ℝ)) (i : ι) (f : (ι → ℝ) → F) (x : ι → ℝ) : F :=
  fderivWithin ℝ f s x (Pi.single i 1)

def pdsWithin (s : Set (ι → ℝ)) (l : List ι) (f : (ι → ℝ) → F) : (ι → ℝ) → F :=
  List.rec (motive := fun _ => (ι → ℝ) → F) f (fun i _ => pdWithin s i) l

def jacmat (f : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) : Matrix κ ι ℝ :=
  Matrix.of fun j i => pd i f x j

def jacmatWithin (s : Set (ι → ℝ)) (f : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) : Matrix κ ι ℝ :=
  Matrix.of fun j i => pdWithin s i f x j

variable {n : ℕ}

def tx (t : ℝ) (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons t x

def sp (z : Fin (n + 1) → ℝ) : Fin n → ℝ := fun i => z i.succ

def txCLE (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  Fin.consEquivL ℝ (fun _ => ℝ)

variable (s : Set (ι → ℝ)) (i : ι) (l l' : List ι) (f : (ι → ℝ) → F)

@[simp] theorem pds_nil : pds [] f = f := rfl

theorem pds_cons : pds (i :: l) f = pd i (pds l f) := rfl

theorem pds_append : pds (l ++ l') f = pds l (pds l' f) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (pd a) ih

@[simp] theorem pdsWithin_nil : pdsWithin s [] f = f := rfl

theorem pdsWithin_cons : pdsWithin s (i :: l) f = pdWithin s i (pdsWithin s l f) := rfl

theorem pdsWithin_append : pdsWithin s (l ++ l') f = pdsWithin s l (pdsWithin s l' f) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (pdWithin s a) ih

@[simp] theorem pdWithin_univ : pdWithin univ i f = pd i f := by
  funext
  rw [pdWithin, fderivWithin_univ, pd]

@[simp] theorem pdsWithin_univ : pdsWithin univ l f = pds l f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [pdsWithin_cons, pdWithin_univ, ih, pds_cons]

theorem jacmat_apply (g : (ι → ℝ) → κ → ℝ) (x : ι → ℝ) (j : κ) (k : ι) :
    jacmat g x j k = pd k g x j := rfl

theorem jacmatWithin_apply (g : (ι → ℝ) → κ → ℝ) (x : ι → ℝ) (j : κ) (k : ι) :
    jacmatWithin s g x j k = pdWithin s k g x j := rfl

@[simp] theorem jacmatWithin_univ (g : (ι → ℝ) → κ → ℝ) :
    jacmatWithin univ g = jacmat g := by
  funext x
  ext
  rw [jacmatWithin_apply, pdWithin_univ, jacmat_apply]

variable (t : ℝ) (x : Fin n → ℝ) (z : Fin (n + 1) → ℝ)

@[simp] theorem tx_zero : tx t x 0 = t := rfl

@[simp] theorem tx_succ (j : Fin n) : tx t x j.succ = x j := Fin.cons_succ ..

theorem sp_apply (j : Fin n) : sp z j = z j.succ := rfl

@[simp] theorem sp_tx : sp (tx t x) = x := funext (tx_succ t x)

theorem txCLE_apply (p : ℝ × (Fin n → ℝ)) : txCLE n p = tx p.1 p.2 := rfl

theorem txCLE_symm_apply : (txCLE n).symm z = (z 0, sp z) := rfl

@[simp] theorem tx_sp : tx (z 0) (sp z) = z := (txCLE n).apply_symm_apply z

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
