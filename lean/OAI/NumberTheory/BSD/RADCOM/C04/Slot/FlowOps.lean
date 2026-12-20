module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Stable
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.LawMap
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors

/-!
# Operations on flows
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table

open Arr OAI.NumberTheory.HeckeWeil.AR Coh

variable {W : Coh} {X Y : W.C.Radial} {Q : Set Nat.Primes} {B : Box} {A : W.C.Ob}

theorem speed_plus (X Y : W.C.Radial) : (X ⊞ Y).speed = X.speed + Y.speed := by
  simp only [speed, obj_plus, W.d_plus]
  ring

variable [W.Here]

theorem IsFlow.plus (h : X.IsFlow Q) (k : Y.IsFlow Q) : (X ⊞ Y).IsFlow Q where
  valid := h.valid.plus k.valid
  two := h.two
  rad_self hp u := by rw [rad_plus, h.rad_self hp, k.rad_self hp, id_plus_id, obj_plus]
  rad_comp hp u v w hu hv := by
    simp only [rad_plus]
    rwₒ [plus_comp_plus, h.rad_comp hp hu hv, k.rad_comp hp hu hv]
  rad_comm hp hq _ _ _ _ hu hu' he := by
    simp only [rad_plus]
    rwₒ [plus_comp_plus, plus_comp_plus,
      h.rad_comm hp hq hu hu' he, k.rad_comm hp hq hu hu' he]
  isSharp hp _ _ hu := (h.isSharp hp hu).plus (k.isSharp hp hu)

theorem FlowsIn.plus (h : X.FlowsIn Q B) (k : Y.FlowsIn Q B) : (X ⊞ Y).FlowsIn Q B where
  toIsFlow := h.toIsFlow.plus k.toIsFlow
  sharp hp _ _ hu := (h.sharp hp hu).plus (k.sharp hp hu)

theorem IsFlow.right (h : X.IsFlow Q) (a : W.Bundle A) : (X.right A).IsFlow Q where
  valid := h.valid.map A.tensorRight
  two := h.two
  rad_self hp u := by rw [rad_right, h.rad_self hp, obj_right, Ob.id_mul]
  rad_comp hp _ _ _ hu hv := by
    simp only [rad_right]
    rwₒ [← comp_mul_id, h.rad_comp hp hu hv]
  rad_comm hp hq _ _ _ _ hu hu' he := by
    simp only [rad_right]
    rwₒ [← comp_mul_id, ← comp_mul_id, h.rad_comm hp hq hu hu' he]
  isSharp hp _ _ hu := let ⟨_,_,s⟩ := h.isSharp hp hu; (s.mul_id a).isSharp

theorem FlowsIn.right (h : X.FlowsIn Q B) (a : W.Bundle A) : (X.right A).FlowsIn Q B where
  toIsFlow := h.toIsFlow.right a
  sharp hp _ _ hu := (h.sharp hp hu).mul_id a

theorem IsFlow.speed_right (h : X.IsFlow Q) (A : W.C.Ob) :
    (X.right A).speed = W.r A * X.speed := by
  unfold speed
  rw [obj_right, obj_right, W.d_mul (h.bundle _), W.d_mul (h.bundle _), h.r_eq 1 0]
  ring

theorem IsFlow.left (h : X.IsFlow Q) (a : W.Bundle A) : (X.left A).IsFlow Q where
  valid := h.valid.map A.tensorLeft
  two := h.two
  rad_self hp u := by rw [rad_left, h.rad_self hp, obj_left, Ob.id_mul]
  rad_comp hp _ _ _ hu hv := by
    simp only [rad_left]
    rwₒ [← id_mul_comp, h.rad_comp hp hu hv]
  rad_comm hp hq _ _ _ _ hu hu' he := by
    simp only [rad_left]
    rwₒ [← id_mul_comp, ← id_mul_comp, h.rad_comm hp hq hu hu' he]
  isSharp hp _ _ hu := let ⟨_,_,s⟩ := h.isSharp hp hu; (s.id_mul a).isSharp

theorem FlowsIn.left (h : X.FlowsIn Q B) (a : W.Bundle A) : (X.left A).FlowsIn Q B where
  toIsFlow := h.toIsFlow.left a
  sharp hp _ _ hu := (h.sharp hp hu).id_mul a

theorem IsFlow.speed_left (h : X.IsFlow Q) (A : W.C.Ob) :
    (X.left A).speed = W.r A * X.speed := by
  unfold speed
  rw [obj_left, obj_left, W.d_mul' A (h.bundle _), W.d_mul' A (h.bundle _), h.r_eq 1 0]
  ring

end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
