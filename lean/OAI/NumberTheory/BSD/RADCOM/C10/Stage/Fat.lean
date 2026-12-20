module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# Amplification arrows

In a sheet with tensor, `Fat X Y` consists of an object W (the amplifier)
and an isomorphism X⊗W ≃ Y. We keep this data instead of quotienting by
isomorphisms of W, although isomorphic amplifications (`Sim`) will be
indistinguishable on the terms lifted up along them.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr

variable {C : Sheet} [C.Tensor]

/-- Amplification with isomorphism to target. -/
@[ext] structure Fat (X Y : C.Ob) where
  W : C.Ob
  f : C.Arr
  f_on : f :ₒ X * W ⟶ Y
  f_iso : f.Iso

namespace Fat

variable {X Y Z A : C.Ob}

theorem src (u : Fat X Y) : u.f.src = X * u.W := u.f_on.src
theorem tgt (u : Fat X Y) : u.f.tgt = Y := u.f_on.tgt

attribute [local wt] src tgt f_iso

/-- Identity amplification. -/
def refl (X : C.Ob) : Fat X X where
  W := 1
  f := X.id
  f_on := by wt
  f_iso := by wt

/-- Composite amplification. -/
def trans (u : Fat X Y) (v : Fat Y Z) : Fat X Z where
  W := u.W * v.W
  f := v.f ⊚ u.f * v.W.id
  f_on := by wt
  f_iso := by wt

/-- Raw tensor amplification. -/
def tensor (X W : C.Ob) : Fat X (X * W) where
  W := W
  f := (X * W).id
  f_on := by wt
  f_iso := by wt

theorem refl_W (X : C.Ob) : (refl X).W = 1 := rfl
theorem refl_f (X : C.Ob) : (refl X).f = X.id := rfl

theorem trans_W (u : Fat X Y) (v : Fat Y Z) : (u.trans v).W = u.W * v.W := rfl
theorem trans_f (u : Fat X Y) (v : Fat Y Z) : (u.trans v).f = v.f ⊚ u.f * v.W.id := rfl

theorem tensor_W (X W : C.Ob) : (tensor X W).W = W := rfl
theorem tensor_f (X W : C.Ob) : (tensor X W).f = (X * W).id := rfl

@[simp] theorem refl_trans (u : Fat X Y) : (refl X).trans u = u := by
  apply Fat.ext
  · rw [trans_W, refl_W, one_mul]
  · rwₒ [trans_f, refl_f, ← id_mul, comp_id]

@[simp] theorem trans_refl (u : Fat X Y) : u.trans (.refl Y) = u := by
  apply Fat.ext
  · rw [trans_W, refl_W, mul_one]
  · rwₒ [trans_f, refl_W, refl_f, id_one, mul_one, id_comp]

theorem trans_assoc (u : Fat X Y) (v : Fat Y Z) (w : Fat Z A) :
    (u.trans v).trans w = u.trans (v.trans w) := by
  apply Fat.ext
  · simp only [trans_W, mul_assoc]
  · simp only [trans_f, trans_W]; rwₒ [comp_mul_id, mul_assoc, ← id_mul, comp_assoc]

/-- Isomorphic amplifications. -/
def Sim (u v : Fat X Y) : Prop :=
  ∃ i, (i :ₒ u.W ⟶ v.W) ∧ i.Iso ∧ v.f ⊚ X.id * i = u.f

@[refl] theorem Sim.refl (u : Fat X Y) : u.Sim u :=
  ⟨u.W.id, by wt, by wt, by rwₒ [← id_mul, comp_id]⟩

@[symm] theorem Sim.symm {u v : Fat X Y} (h : u.Sim v) : v.Sim u := by
  rcases h with ⟨i, hi, ii, eq⟩
  refine ⟨i.inv, by wt, by wt, ?_⟩
  rwₒ [← eq, comp_assoc, ← id_mul_comp, ii.comp_inv, ← id_mul, comp_id]

theorem Sim.trans {u v w : Fat X Y} (h : u.Sim v) (k : v.Sim w) : u.Sim w := by
  rcases h with ⟨i, hi, ii, ei⟩
  rcases k with ⟨j, hj, ij, ej⟩
  exact ⟨j ⊚ i, by wt, by wt, by rwₒ [id_mul_comp, ← comp_assoc, ej, ei]⟩

instance : Trans (Sim (X := X) (Y := Y)) Sim Sim := ⟨Sim.trans⟩

/-- Composite isomorphism. -/
theorem Sim.hcomp {u u' : Fat X Y} {v v' : Fat Y Z} (hu : u.Sim u') (hv : v.Sim v') :
    (u.trans v).Sim (u'.trans v') := by
  rcases hu with ⟨i, hi, ii, ei⟩
  rcases hv with ⟨j, hj, ij, ej⟩
  refine ⟨i * j, by rw [trans_W, trans_W]; wt, by wt, ?_⟩
  rwₒ [trans_f, trans_f, comp_assoc, ← mul_assoc, ← comp_mul_comp, ei, id_comp,
    ← ej, comp_assoc, ← comp_mul_comp, id_comp, comp_id]

end Fat
end OAI.NumberTheory.BSD.RADCOM.Sheet
