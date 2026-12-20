module
public import OAI.NumberTheory.BSD.AG.VB.Basic

/-!
# Permuting coordinates of a vector bundle
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.VB

open scoped Matrix

variable {X Y : Space}

/-- Permutation of coordinates carrying one bundle's frames to another's. -/
structure FramePerm (E F : VB X) where
  e : E.ι ≃ F.ι
  frame : ∀ p i j, (F.frame p).val (e i) (e j) = (E.frame p).val i j

namespace FramePerm

variable {E E' F F' G : VB X}

@[ext] theorem ext {f g : FramePerm E F} (h : f.e = g.e) : f = g := by
  cases f; cases g; cases h; rfl

def refl (E : VB X) : FramePerm E E := ⟨Equiv.refl _, fun _ _ _ => rfl⟩

variable (f : FramePerm E F)

def symm : FramePerm F E where
  e := f.e.symm
  frame p i j := by rw [← f.frame, f.e.apply_symm_apply, f.e.apply_symm_apply]

def trans (g : FramePerm F G) : FramePerm E G where
  e := f.e.trans g.e
  frame p i j := (g.frame _ _ _).trans (f.frame p i j)

def pull (k : AG.Hom Y X) : FramePerm (E.pull k) (F.pull k) where
  e := f.e
  frame p i j := congrArg k.val (f.frame (k.point p) i j)

def perm : Matrix F.ι E.ι (Val X) := .of fun i j => if f.e.symm i = j then 1 else 0

theorem perm_mul {a : Type} (M : Matrix E.ι a (Val X)) (i j) :
    (f.perm * M) i j = M (f.e.symm i) j := by simp [Matrix.mul_apply, perm]

theorem mul_perm {a : Type} (M : Matrix a F.ι (Val X)) (i j) :
    (M * f.perm) i j = M i (f.e j) := by simp [Matrix.mul_apply, perm, Equiv.symm_apply_eq]

def fiber : E.RawLin F := fun _ =>
  { toFun := fun v j => v (f.e.symm j)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem matrix_fiber : matrix f.fiber = f.perm := by
  refine mat_ext fun p => ?_
  rw [matrix_eval]
  ext i j
  simp [LinearMap.toMatrix'_apply, fiber, perm, Pi.single_apply]

def hom : E ⟶ᵥ F where
  fiber := f.fiber
  regular := by
    rw [matrix_fiber]
    intro p
    have ht : f.perm * (E.frame p).val = (F.frame p).val * f.perm :=
      Matrix.ext fun i j => by
        rw [perm_mul, mul_perm, ← f.frame, f.e.apply_symm_apply]
    rw [IsMatAt, Matrix.mul_assoc, ht, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    intro i j
    rw [perm, Matrix.of_apply]
    split
    · exact AG.RegAt.one
    · exact AG.RegAt.zero

def iso : E ≃ᵥ F where
  hom := f.hom
  inv := f.symm.hom
  inv_hom := Hom.ext fun _ => LinearMap.ext fun v => funext fun j =>
    congrArg v (f.e.symm_apply_apply j)
  hom_inv := Hom.ext fun _ => LinearMap.ext fun v => funext fun j =>
    congrArg v (f.e.apply_symm_apply j)

theorem refl_iso (E : VB X) : (refl E).iso = Iso.refl E := rfl
theorem symm_iso : f.symm.iso = f.iso.symm := rfl
theorem trans_iso (g : FramePerm F G) : (f.trans g).iso = f.iso.trans g.iso := rfl
theorem pull_iso (k : AG.Hom Y X) : (f.pull k).iso = f.iso.pull k := rfl

theorem hom_fiber (p) (v) (j) : f.iso.hom.fiber p v j = v (f.e.symm j) := rfl
theorem inv_fiber (p) (v) (j) : f.iso.inv.fiber p v j = v (f.e j) := rfl

theorem hom_mat : f.iso.hom.mat = f.perm := f.matrix_fiber
theorem inv_mat : f.iso.inv.mat = f.symm.perm := f.symm.matrix_fiber

theorem hom_Γ (s : E.Γ) (j) : (f.iso.hom.Γ s).val j = s.val (f.e.symm j) := by
  change (f.iso.hom.mat *ᵥ s.val) j = _
  simp [hom_mat, perm, Matrix.mulVec, dotProduct]

theorem inv_Γ (s : F.Γ) (j) : (f.iso.inv.Γ s).val j = s.val (f.e j) :=
  f.symm.hom_Γ s j

theorem square (f' : FramePerm E' F') (u : E ⟶ᵥ E') (v : F ⟶ᵥ F')
    (h : ∀ i j, v.mat (f'.e i) (f.e j) = u.mat i j) :
    f'.iso.hom.comp u = v.comp f.iso.hom := by
  apply Hom.mat_injective
  refine Matrix.ext fun i j => ?_
  rw [Hom.comp_mat, Hom.comp_mat, hom_mat, hom_mat, perm_mul, mul_perm, ← h,
    f'.e.apply_symm_apply]

theorem conjugate_mat (f' : FramePerm E' F') (u : E ⟶ᵥ E') (i j) :
    (f'.iso.hom.comp (u.comp f.iso.inv)).mat i j = u.mat (f'.e.symm i) (f.e.symm j) := by
  rw [Hom.comp_mat, Hom.comp_mat, hom_mat, inv_mat, perm_mul, mul_perm]
  rfl

end FramePerm

variable {κ : Type} [Fintype κ] [DecidableEq κ]

@[implicit_reducible] def reindex (E : VB X) (e : E.ι ≃ κ) : VB X where
  ι := κ
  frame p :=
    { val := ((E.frame p).val).submatrix e.symm e.symm
      inv := ((E.frame p).inv).submatrix e.symm e.symm
      val_inv := by rw [Matrix.submatrix_mul_equiv, Units.val_inv]; simp
      inv_val := by rw [Matrix.submatrix_mul_equiv, Units.inv_val]; simp }
  coherence p := by
    filter_upwards [E.coherence p] with q h
    dsimp
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    exact ⟨fun _ _ => h.1 _ _, fun _ _ => h.2 _ _⟩

def reindexPerm (E : VB X) (e : E.ι ≃ κ) : FramePerm E (E.reindex e) where
  e := e
  frame p i j := by
    change (E.frame p).val (e.symm (e i)) (e.symm (e j)) = _
    rw [e.symm_apply_apply, e.symm_apply_apply]

theorem reindex_pull (E : VB X) (e : E.ι ≃ κ) (k : AG.Hom Y X) :
    (E.reindex e).pull k = (E.pull k).reindex e := rfl

end OAI.NumberTheory.BSD.AG.VB
