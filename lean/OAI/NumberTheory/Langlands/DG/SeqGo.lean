module

public import OAI.NumberTheory.Langlands.DG.DGSeq

/-!
# Transition maps of sequence and tower diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

variable {D : DGCat} {i j k : ℕ}

section Direct

namespace DGCat.Obj

variable (X : Diag seq D)

/-- Transition map from `i` to `j`. -/
def go (h : i ≤ j) : X.ob i ⟶ X.ob j :=
  Nat.leRec (motive := fun j _ => X.ob i ⟶ X.ob j)
    (𝟙 _) (fun {k} _ f => f ≫ X.step k) h

@[simp] lemma go_id (i) : X.go (le_refl i) = 𝟙 _ :=
  Nat.leRec_self ..

@[reassoc] lemma go_step (h : i ≤ j) : X.go h ≫ X.step j = X.go (Nat.le_succ_of_le h) :=
  (Nat.leRec_succ _ _ h).symm

@[simp] lemma go_succ (i) : X.go (Nat.le_succ i) = X.step i := by
  simpa using (X.go_step (le_refl i)).symm

@[reassoc] lemma go_go (h : i ≤ j) (h' : j ≤ k) : X.go h ≫ X.go h' = X.go (h.trans h') := by
  induction h' with
  | refl => simp
  | @step k hk ih =>
    rw [← X.go_step hk,← Category.assoc,ih,X.go_step]

end DGCat.Obj

namespace seq

variable {X Y : Diag seq D}

@[reassoc] lemma go_naturality (f : X ⟶ Y) (h : i ≤ j) :
    X.go h ≫ atV f j = atV f i ≫ Y.go h := by
  induction h with
  | refl => simp
  | @step j hj ih =>
    rw [← X.go_step hj,Category.assoc,naturality,← Category.assoc,ih,Category.assoc,Y.go_step]

lemma IsConst.go (hc : IsConst X) (h : i ≤ j) : IsIso (X.go h) := by
  induction h with
  | refl => rw [X.go_id]; infer_instance
  | @step j hj ih =>
    have := hc j
    rw [← X.go_step hj]
    infer_instance

end seq

end Direct

section Inverse

namespace DGCat.Obj

variable (X : Diag twr D)

/-- Transition map from `j` to `i`. -/
def down (h : i ≤ j) : X.ob j ⟶ X.ob i :=
  Nat.leRec (motive := fun j _ => X.ob j ⟶ X.ob i)
    (𝟙 _) (fun {k} _ f => X.back k ≫ f) h

@[simp] lemma down_id (i) : X.down (le_refl i) = 𝟙 _ :=
  Nat.leRec_self ..

@[reassoc] lemma back_down (h : i ≤ j) : X.back j ≫ X.down h = X.down (Nat.le_succ_of_le h) :=
  (Nat.leRec_succ _ _ h).symm

@[simp] lemma down_succ (i) : X.down (Nat.le_succ i) = X.back i := by
  simpa using (X.back_down (le_refl i)).symm

@[reassoc] lemma down_down (h : i ≤ j) (h' : j ≤ k) : X.down h' ≫ X.down h = X.down (h.trans h') := by
  induction h' with
  | refl => simp
  | @step k hk ih =>
    rw [← X.back_down hk,Category.assoc,ih,X.back_down]

end DGCat.Obj

namespace twr

variable {X Y : Diag twr D}

@[reassoc] lemma down_naturality (f : X ⟶ Y) (h : i ≤ j) :
    X.down h ≫ atV f i = atV f j ≫ Y.down h := by
  induction h with
  | refl => simp
  | @step j hj ih =>
    rw [← X.back_down hj,Category.assoc,ih,← Category.assoc,naturality,Category.assoc,Y.back_down]

lemma IsConst.down (hc : IsConst X) (h : i ≤ j) : IsIso (X.down h) := by
  induction h with
  | refl => rw [X.down_id]; infer_instance
  | @step j hj ih =>
    have := hc j
    rw [← X.back_down hj]
    infer_instance

end twr

end Inverse

end OAI.NumberTheory.Langlands.DG
