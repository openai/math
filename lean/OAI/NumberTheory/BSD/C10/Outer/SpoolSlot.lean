module

public import OAI.NumberTheory.BSD.C10.Outer.SpoolBasic
public import OAI.NumberTheory.BSD.C10.Stage.Slot
public import OAI.NumberTheory.BSD.C10.Outer.PowSlot
public import OAI.NumberTheory.BSD.C08.Slot.CoreProof
public import OAI.NumberTheory.BSD.C08.Slot.TransferOps

/-!
# Slots on raw representatives

Raw slots use `inject` on words of copies of the raw site piece.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10

namespace Spool

variable {C L M : Stage} {ι : Type} [L.Tensor] [M.Tensor]
variable {forget : ι → Ind} {T : Transport (fun _ : Ind => C) L}
variable {P : Carrier L M} {U : Transport (fun _ : ι => C) M}
variable {sq : Square forget (fun _ => .id C) P.F T U}
variable {S : Spool forget T P U}
variable [C.Tensor] [T.Monoidal] {E D : T.External}

def rawSlot [Slot.Core C] (S : Spool forget T P U) (I J : Idx) (d : I ↪ J) (p : E.Slot D) (i : ι) :
    Slot (S.raw I E i) (S.raw J D i) :=
  (Slot.inject (fun _ => S.piece i) d).tens (p.fin (forget i))

private theorem id_root_tens (x y : C.Obj) :
    ((AddFun.id C).root x).tens ((AddFun.id C).root y) = (AddFun.id C).root (x ⊗ₒ y) := by
  change (⟨(Obj.Iso.refl (x ⊗ₒ y)).trans ((Obj.Iso.refl x).tens (.refl y))⟩ :
    (AddFun.id C).Link (x ⊗ₒ y) (x ⊗ₒ y)) = _
  rw [Obj.Iso.refl_tens_refl, Obj.Iso.trans_refl]
  rfl

namespace Compatible

variable [U.Monoidal] (h : S.Compatible sq) (hm : sq.IsMonoidal)
include h hm

theorem rel_external_slot (p : E.Slot D) :
    (S.externalLink E).relSlot (S.externalLink D)
      (fun i => p.fin (forget i)) (P.F.slot p.lim) := by
  have a := hm.tens (h E) (h D)
  simp only [id_root_tens] at a
  exact (a.relHom a p.swap_link (fun _ => (AddFun.id C).root_rel_map _)).mp
    (P.F.root_rel_slot p.lim).swap

variable [C.TensorVol] [C.Strict] [M.TensorVol] [M.Strict]

theorem rel_rawSlot (I J : Idx) (d : I ↪ J) (p : E.Slot D) :
    (S.linkRaw I E).relSlot (S.linkRaw J D) (S.rawSlot I J d p) (P.slot I J d p.lim) := by
  rw [Carrier.slot, Carrier.powSlot_eq_inject]
  have hi := Link.relSlot_inject (S := fun _ : J => S.piece) (s := fun _ => P.piece)
    (fun _ => S.link) d
  exact hi.tens (h.rel_external_slot hm p)

end Compatible
end Spool
end OAI.NumberTheory.BSD.C10
