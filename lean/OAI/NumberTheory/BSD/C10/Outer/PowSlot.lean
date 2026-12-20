module

public import OAI.NumberTheory.BSD.C10.Twins.Operators
public import OAI.NumberTheory.BSD.C08.Slot.Canonical

/-!
# Site slots of a Carrier

The `powSlot` construction equals the standard slot of a subword.
-/

set_option autoImplicit false

@[expose] public section

open OAI.NumberTheory.ShaFiniteness Stage

namespace OAI.NumberTheory.BSD.C10.Carrier

variable {L M : Stage} [L.Tensor] [M.Tensor] (P : Carrier L M)
variable [Slot.Core M] (I J : Idx) (e : I ↪ J)

open Slot

theorem powSlot_eq_inject :
    P.powSlot I J e = inject (fun _ => P.piece) e := by
  apply ext_single
  intro i
  rw [inject_comp_single, powSlot, ← iso_comp_left, powBlock, powBraid, iso_trans,
    comp_assoc, comp_assoc]
  exact (congrArg (iso (Obj.tensorEquiv (fill I J e) (fun _ => P.piece))).comp
      (iso_tensorSum_symm_comp_inl (fun _ : I ⊕ vacancies I J e => P.piece) i)).trans
    (iso_tensorEquiv_comp_single (fill I J e) (fun _ => P.piece) (.inl i))

end OAI.NumberTheory.BSD.C10.Carrier
