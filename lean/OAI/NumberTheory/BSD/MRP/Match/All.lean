module

public import OAI.NumberTheory.BSD.MRP.Match.One
public import OAI.NumberTheory.BSD.C08.Slot.NAction
import OAI.NumberTheory.BSD.C08.Slot.Canonical

/-!
# Full matched actions

Acting at all matched pairs is the product of acting at each separately,
including for the multiplexed version where matching varies by sector.
This is where we identify the slot of each matched pair in the tensor
presentation obtained by joining along the matching.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.MRP

open ShaFiniteness Stage Obj Equiv Finset

variable {C : Stage} [C.Tensor] [Slot.Core C] {ι : Type} {S : Type} [Finite S]

namespace Bank
variable (B : Bank C ι)

lemma iso_join_comp_single [Finite ι] (π : Perm ι) (i : ι) :
    (Slot.iso (B.join π)).comp (Slot.single _ i) = B.pairSlot i (π i) := by
  simp [join, pairSlot, ← Slot.tens_comp]

variable [C.TensorVol] [C.Strict]

omit [Slot.Core C] in
lemma act_eq [Finite ι] (π : Perm ι) (f : B.End) :
    B.act π f = (Slot.iso (B.join π)).end (Hom.tensor (fun i => f i (π i))) := by
  rw [act_apply, Iso.conj_apply, Slot.iso_end]

variable [Fintype ι]

lemma act_prod (π : Perm ι) (f : B.End) :
    B.act π f = univ.noncommProd (fun i => B.actPair i (π i) f)
      (fun _ _ _ _ h => B.commute_actPair h (π.injective.ne h) ..) := by
  rw [act_eq, Slot.end_tensor]
  refine noncommProd_congr rfl (fun i _ => ?_) _
  rw [iso_join_comp_single, actPair_apply]

lemma actAll_prod (X : S → C.Obj) (π : S → Perm ι) (f : B.End) :
    B.actAll X π f = univ.noncommProd (fun i => B.actOne X π i f)
      (fun _ _ _ _ h => B.commute_actOne X π h ..) := by
  simp_rw [actAll_apply, act_prod]
  exact mux_noncommProd _ _ (fun s i => B.actPair i (π s i) f) _

end Bank

namespace Enlarge
variable [Finite ι] {B B' : Bank C ι} (e : Enlarge B B')

lemma total_comp_iso_join (π : Perm ι) :
    e.total.comp (Slot.iso (B.join π)) =
      (Slot.iso (B'.join π)).comp (Slot.tensor (fun i => e.pair i (π i))) := by
  apply Slot.ext_single
  intro i
  rw [Slot.comp_assoc, Bank.iso_join_comp_single, total_comp_pairSlot,
    Slot.comp_assoc, Slot.tensor_comp_single, ← Slot.comp_assoc, Bank.iso_join_comp_single]

variable [C.TensorVol] [C.Strict]

lemma total_act (π : Perm ι) (f : B.End) :
    e.total.end (B.act π f) = B'.act π (e.push f) := by
  rw [Bank.act_eq, ← Slot.comp_end, total_comp_iso_join,
    Slot.comp_end, Slot.tensor_end, Bank.act_eq]
  rfl

lemma total_actAll (X : S → C.Obj) (π : S → Perm ι) (f : B.End) :
    ((Slot.id _).tens e.total).end (B.actAll X π f) = B'.actAll X π (e.push f) := by
  simp only [Bank.actAll_apply, slot_mux, total_act]

end Enlarge
end OAI.NumberTheory.BSD.MRP
