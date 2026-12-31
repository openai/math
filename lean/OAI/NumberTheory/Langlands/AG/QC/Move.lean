module

public import OAI.NumberTheory.Langlands.AG.QC.Sec

/-!
# Transport along equality of points
-/

@[expose] public section
open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.QC

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k} {M N : QC X}

variable {x x' x'' : X A} {B : CommAlgCat.{0} k} {y y' : X B}

/-- Transport along equality. -/
def move (M : QC X) (e : x = x') : M.obj x → M.obj x' :=
  e ▸ id


@[simp] lemma move_rfl (m : M.obj x) : M.move rfl m = m := rfl

@[simp] lemma move_move (e : x = x') (e' : x' = x'') (m : M.obj x) :
    M.move e' (M.move e m) = M.move (e.trans e') m := by
  cases e; cases e'; rfl

@[simp] lemma move_add (e : x = x') (m n : M.obj x) :
    M.move e (m + n) = M.move e m + M.move e n := by cases e; rfl

@[simp] lemma move_smul (e : x = x') (a : A) (m : M.obj x) :
    M.move e (a • m) = a • M.move e m := by cases e; rfl

@[simp] lemma move_zero (M : QC X) (e : x = x') : M.move e 0 = 0 := by cases e; rfl

/-- Transport equivalence -/
@[simps]
def moveEquiv (M : QC X) (e : x = x') : M.obj x ≃ₗ[A] M.obj x' where
  toFun := M.move e
  invFun := M.move e.symm
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' := move_add e
  map_smul' := move_smul e


@[simp] lemma move_map (φ : A ⟶ B) (h : X.map φ x = y) (e : y = y') (m : M.obj x) :
    M.move e (M.map φ h m) = M.map φ (h.trans e) m := by cases e; rfl

@[simp] lemma map_move (φ : A ⟶ B) (h : X.map φ x' = y) (e : x = x') (m : M.obj x) :
    M.map φ h (M.move e m) = M.map φ (by rw [e,h]) m := by cases e; rfl

lemma map_id_move (h : X.map (𝟙 A) x = x') (m : M.obj x) :
    M.map (𝟙 A) h m = M.move ((X.map_id x).symm.trans h) m := by
  obtain rfl : x = x' := (X.map_id x).symm.trans h
  exact M.map_id _ _

@[simp] lemma Hom.app_move (f : M ⟶ N) (e : x = x') (m : M.obj x) :
    f.app x' (M.move e m) = N.move e (f.app x m) := by cases e; rfl

@[simp] lemma Sec.move_eval (s : M.Sec) (e : x = x') :
    M.move e (s.eval x) = s.eval x' := by cases e; rfl

lemma pull_move (f : X ⟶ Y) (M : QC Y) (e : x = x') (m : M.obj (f.app x)) :
    ((pull f).obj M).move e m = M.move (congrArg f.app e) m := by cases e; rfl

end OAI.NumberTheory.Langlands.AG.QC
