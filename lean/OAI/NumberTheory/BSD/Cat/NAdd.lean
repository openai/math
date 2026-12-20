module

public import OAI.NumberTheory.BSD.Cat.TensorBasic
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Multiadditivity of n-ary tensor products
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

open BSD.Cat Function

variable {C : Stage} [C.Tensor] {ι : Type*}

section Pack
variable {n : ℕ} {X Y : Fin n → C.Obj}

lemma Hom.fold_add (i : Fin n) {z f g : ∀ j, X j ⟶ₒ Y j}
    (hi : z i = f i + g i)
    (h : ∀ j, j ≠ i → f j = z j ∧ g j = z j) :
    Hom.fold z = Hom.fold f + Hom.fold g := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    change z 0 ⊗ₕ Hom.fold (fun j : Fin n => z j.succ) =
      f 0 ⊗ₕ Hom.fold (fun j : Fin n => f j.succ) +
      g 0 ⊗ₕ Hom.fold (fun j : Fin n => g j.succ)
    cases i using Fin.cases with
    | zero =>
      rw [hi, Hom.add_tens]
      rw [show (fun j : Fin n => f j.succ) = (fun j : Fin n => z j.succ) from
        funext fun j => (h _ j.succ_ne_zero).1,
        show (fun j : Fin n => g j.succ) = (fun j : Fin n => z j.succ) from
          funext fun j => (h _ j.succ_ne_zero).2]
    | succ i =>
      rw [(h 0 i.succ_ne_zero.symm).1, (h 0 i.succ_ne_zero.symm).2, ← Hom.tens_add]
      exact congrArg _ (ih i hi fun j hj => h j.succ (by simpa))

lemma Hom.pack_add (i : Fin n) {z f g : ∀ j, X j ⟶ₒ Y j}
    (hi : z i = f i + g i)
    (h : ∀ j, j ≠ i → f j = z j ∧ g j = z j) :
    Hom.pack z = Hom.pack f + Hom.pack g := by
  unfold Hom.pack
  rw [Hom.fold_add i hi h]
  ext
  simp

end Pack

variable {X Y : ι → C.Obj}

section Finite
variable [Finite ι]

lemma Hom.tensor_add (i : ι) {z f g : ∀ j, X j ⟶ₒ Y j}
    (hi : z i = f i + g i)
    (h : ∀ j, j ≠ i → f j = z j ∧ g j = z j) :
    Hom.tensor z = Hom.tensor f + Hom.tensor g := by
  obtain ⟨i, rfl⟩ := (enumFin ι).surjective i
  exact Hom.pack_add i hi fun j hj => h _ ((enumFin ι).injective.ne hj)

lemma Hom.tensor_update_add [DecidableEq ι] (f : ∀ j, X j ⟶ₒ Y j)
    (i : ι) (g h : X i ⟶ₒ Y i) :
    Hom.tensor (update f i (g + h)) =
      Hom.tensor (update f i g) + Hom.tensor (update f i h) :=
  Hom.tensor_add i (by simp) (fun j hj => by simp [hj])

/-- The multilinear tensor-product operation on morphisms. -/
def tensorMulti (X Y : ι → C.Obj) :
    MultilinearMap ℤ (fun i => X i ⟶ₒ Y i) (tensor X ⟶ₒ tensor Y) where
  toFun := Hom.tensor
  map_update_add' f i g h := Hom.tensor_update_add f i g h
  map_update_smul' f i c g :=
    map_zsmul
      (AddMonoidHom.mk' (fun h => Hom.tensor (update f i h)) (Hom.tensor_update_add f i)) c g

@[simp] lemma tensorMulti_apply (f : ∀ j, X j ⟶ₒ Y j) :
    tensorMulti X Y f = Hom.tensor f := rfl

lemma Hom.tensor_zero {f : ∀ j, X j ⟶ₒ Y j}
    (i : ι) (h : f i = 0) : Hom.tensor f = 0 :=
  (tensorMulti X Y).map_coord_zero i h

lemma Hom.tensor_update_sum [DecidableEq ι] {α : Type*}
    (f : ∀ j, X j ⟶ₒ Y j) (i : ι) (t : Finset α) (g : α → X i ⟶ₒ Y i) :
    Hom.tensor (update f i (∑ a ∈ t, g a)) = ∑ a ∈ t, Hom.tensor (update f i (g a)) :=
  (tensorMulti X Y).map_update_sum t i g f

end Finite

variable [Fintype ι]

lemma Hom.tensor_zsmul (c : ι → ℤ) (f : ∀ j, X j ⟶ₒ Y j) :
    Hom.tensor (fun i => c i • f i) = (∏ i, c i) • Hom.tensor f :=
  (tensorMulti X Y).map_smul_univ c f

variable [DecidableEq ι] {α : ι → Type*}

lemma Hom.tensor_sum [∀ i, Fintype (α i)] (f : ∀ i, α i → X i ⟶ₒ Y i) :
    Hom.tensor (fun i => ∑ j, f i j) = ∑ a : ∀ i, α i, Hom.tensor (fun i => f i (a i)) :=
  (tensorMulti X Y).map_sum f

lemma Hom.tensor_sum_finset (f : ∀ i, α i → X i ⟶ₒ Y i) (t : ∀ i, Finset (α i)) :
    Hom.tensor (fun i => ∑ j ∈ t i, f i j) =
      ∑ a ∈ Fintype.piFinset t, Hom.tensor (fun i => f i (a i)) :=
  (tensorMulti X Y).map_sum_finset f t

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
