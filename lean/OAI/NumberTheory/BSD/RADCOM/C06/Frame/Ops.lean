module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Sample
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs

/-!
# Raw frame operations

`Frame.tensor` on right by spectator object.
`Frame.recopy` by copy index permutation; also `Sample.recopy`.

Contravariance: `F.recopy g` at `cloud (g ⁻¹' c)`, when `F` at `cloud c`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SF

open Sheet
open Equiv (Perm swap)

abbrev recopyAxes (g : Perm ℕ) := axisMap (Pos.recopy g)

section

variable (g : Perm ℕ)

@[simp] lemma recopy_rec_symm (x : Pos) : (x.recopy g).recopy g.symm = x := by
  ext <;> simp

@[simp] lemma recopy_symm_rec (x : Pos) : (x.recopy g.symm).recopy g = x :=
  recopy_rec_symm g.symm x

lemma recopyAxes_symm_comp : recopyAxes g.symm ∘ recopyAxes g = id := by
  unfold recopyAxes
  have h : Pos.recopy g.symm ∘ Pos.recopy g = id := funext (recopy_rec_symm g)
  rw [← axisMap_comp, h, axisMap_id]

lemma recopyAxes_comp_symm : recopyAxes g ∘ recopyAxes g.symm = id :=
  recopyAxes_symm_comp g.symm

lemma swap_recopy (x y : Pos) :
    swap (x.recopy g) (y.recopy g) ∘ Pos.recopy g = Pos.recopy g ∘ swap x y := by
  funext z
  simp only [Function.comp_apply, Equiv.swap_apply_def,
    (Pos.recopy_injective g.injective).eq_iff]
  split_ifs <;> rfl

lemma swap_recopyAxes (x y : Pos) :
    swapAxes (x.recopy g) (y.recopy g) ∘ recopyAxes g = recopyAxes g ∘ swapAxes x y := by
  unfold swapAxes recopyAxes
  rw [← axisMap_comp, ← axisMap_comp, swap_recopy]

/-- Recopy at sample level. -/
def Sample.recopy (s : Sample) (g : Perm ℕ) : Sample :=
  fun w => s.v (w.val.ren (recopyAxes g))

@[fun_prop] lemma Sample.continuous_recopy :
    Continuous (fun s : Sample => s.recopy g) :=
  continuous_pi fun _ => Sample.continuous_v _

end

namespace Frame

variable {T : Tower} {C : Sheet} (F : Frame T C)

section recopy
variable (g : Perm ℕ)

/-- Rename copies on the input. -/
def recopy : Frame T C where
  obj W := F.obj (W.ren (recopyAxes g))
  map U V s := F.map (U.ren (recopyAxes g)) (V.ren (recopyAxes g)) (T.ren (recopyAxes g) s)
  sw x y U := F.sw (x.recopy g) (y.recopy g) (U.ren (recopyAxes g))
  map_on _ _ _ := F.map_on ..
  sw_on x y U := by
    have h := F.sw_on (x.recopy g) (y.recopy g) (U.ren (recopyAxes g))
    rw [HMat.ren_ren, swap_recopyAxes, ← HMat.ren_ren] at h
    exact h

@[simp] lemma recopy_obj (U) : (F.recopy g).obj U = F.obj (U.ren (recopyAxes g)) := rfl

@[simp] lemma recopy_map (U V s) :
    (F.recopy g).map U V s =
      F.map (U.ren (recopyAxes g)) (V.ren (recopyAxes g)) (T.ren (recopyAxes g) s) :=
  rfl

@[simp] lemma recopy_sw (x y U) :
    (F.recopy g).sw x y U = F.sw (x.recopy g) (y.recopy g) (U.ren (recopyAxes g)) := rfl

end recopy

section tensor
variable [C.Tensor] (X : C.Ob)

/-- With spectator. -/
def tensor : Frame T C where
  obj U := F.obj U * X
  map U V s := F.map U V s * X.id
  sw x y U := F.sw x y U * X.id
  map_on _ _ _ := ⟨by rw [Tensor.src_mul, src_map]; rfl, by rw [Tensor.tgt_mul, tgt_map]; rfl⟩
  sw_on _ _ _ := ⟨by rw [Tensor.src_mul, src_sw]; rfl, by rw [Tensor.tgt_mul, tgt_sw]; rfl⟩

@[simp] lemma tensor_obj (U) : (F.tensor X).obj U = F.obj U * X := rfl

@[simp] lemma tensor_map (U V s) : (F.tensor X).map U V s = F.map U V s * X.id := rfl

@[simp] lemma tensor_sw (x y U) : (F.tensor X).sw x y U = F.sw x y U * X.id := rfl

lemma tensor_recopy (g) : (F.recopy g).tensor X = (F.tensor X).recopy g := rfl

lemma tensor_one : F.tensor 1 = F := by
  cases F
  simp [tensor, Tensor.id_one]

lemma tensor_tensor (Y) : (F.tensor X).tensor Y = F.tensor (X * Y) := by
  simp [tensor, mul_assoc, Tensor.id_mul]

end tensor

end Frame
end OAI.NumberTheory.BSD.RADCOM.SF
