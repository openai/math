module

public import OAI.NumberTheory.BSD.C02.Cuts
public import OAI.NumberTheory.BSD.Cat.Grid.RectDefs
import OAI.NumberTheory.HeckeWeil.G.CrossGrid

/-!
# Rectangles of cuts

Tensor product rectangle structure (`OAI.NumberTheory.BSD.Rect`) on cuts in
registers of a centered tight conic web.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G
open HeckeWeil.AR Web

variable {F : Frame} {W : Web F} [Lat W] [Conic W] [AllTight W]
variable {A B C : F}

def cutBox (x : Obj (W A)) (y : Obj (W B)) : Obj (W (A ▣ B)) :=
  cylR x B ⊓ cylL A y

def cutCross (x : Obj (W A)) (y : Obj (W B)) : Obj (W (A ▣ B)) :=
  cylR x B ⊔ cylL A y

section
variable (x : Obj (W A)) (y : Obj (W B))

theorem total_obj_one : total (Obj (W A)) = 1 := by
  rw [← len_top, ← len_ind, ind_top]
  simp [Lat.rate_one]

@[simp] theorem len_objAct (g : A ⟶ᵍ B) : len (objAct g x) = len x := by
  rw [← len_ind, ind_objAct, len_act, len_ind]

@[simp] theorem len_cylR : len (cylR x B) = len x := by
  rw [← len_ind, ind_cylR, len_ten, len_ind, len_zero, add_zero]

@[simp] theorem len_cylL : len (cylL A y) = len y := by
  rw [← len_ind, ind_cylL, len_ten, len_ind, len_zero, zero_add]

theorem cadd_cutBox_cutCross :
    cadd (ind (cutBox x y)) (ind (cutCross x y)) = ind x ⊗ᵍ ind y := by
  rw [cutBox, cutCross, ind_inf, ind_sup, cadd_sort,
    ind_cylR, ind_cylL, ← ten_cadd]
  simp [Web.o]

theorem swap_cutBox : objAct (F.swap A B) (cutBox x y) = cutBox y x :=
  ind_inj.mp (by simp [cutBox, ind_inf, inf_comm, Lat.act_inf])

theorem assoc_cylR_cutBox :
    objAct (F.assoc A B C) (cylR (cutBox x y) C) = cutBox x (cylR y C) :=
  ind_inj.mp (by simp [cutBox, ind_inf, Lat.act_inf, Lat.inf_ten, Web.o])

end
variable [TrivialCenter W]
variable (x : Obj (W A)) (y : Obj (W B))

@[simp] theorem len_cutBox : len (cutBox x y) = len x * len y := by
  rw [← len_ind, ← len_ind x, ← len_ind y, cutBox, ind_inf, ind_cylR, ind_cylL]
  exact Screen.len_rect (isInd_ind x) (isInd_ind y)

theorem len_cutCross : len (cutCross x y) = len x + len y - len x * len y := by
  rw [← len_cutBox, ← len_cylR (B := B) x, ← len_cylL (A := A) y, ← len_val,
    cutCross, cutBox]
  ring

attribute [local simp] total_obj_one

variable (W A B)

def cutRect : BSD.Rect (Obj (W A)) (Obj (W B)) (Obj (W (A ▣ B))) where
  left := {
    toFun x := cylR x B
    map_inf' _ _ := ind_inj.mp (by simp [ind_inf, Lat.inf_ten])
    map_sup' _ _ := ind_inj.mp (by simp [ind_sup, Lat.sup_ten])
    map_top' := eq_of_len_eq le_top (by simp)
    map_bot' := (eq_of_len_eq bot_le (by simp)).symm
  }
  right := {
    toFun := cylL A
    map_inf' _ _ := ind_inj.mp (by simp [ind_inf, ten_inf])
    map_sup' _ _ := ind_inj.mp (by simp [ind_sup, ten_sup])
    map_top' := eq_of_len_eq le_top (by simp)
    map_bot' := (eq_of_len_eq bot_le (by simp)).symm
  }
  box := cutBox
  len_box := len_cutBox
  len_bot_left := by simp
  len_bot_right := by simp

end OAI.NumberTheory.HeckeWeil.G
