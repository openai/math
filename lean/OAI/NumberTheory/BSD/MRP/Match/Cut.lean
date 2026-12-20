module

public import OAI.NumberTheory.BSD.MRP.Match.Defs
public import OAI.NumberTheory.BSD.C08.Slot.Core
import OAI.NumberTheory.BSD.MRP.Match.All
import OAI.NumberTheory.BSD.C08.Slot.NCut
import OAI.NumberTheory.BSD.Cat.Grid.NCut

/-!
# Assembling pair subobjects
-/

public section
namespace OAI.NumberTheory.BSD.MRP
open ShaFiniteness Stage Obj Equiv

variable {C : Stage} [C.Tensor] {ι : Type} [Finite ι]

namespace Bank
variable (B : Bank C ι) (π : Perm ι) (U : ∀ i, (B.pair i (π i)).Cut)

lemma act_range (f : B.End) :
    (B.act π f).range = B.cut π fun i => (f i (π i)).range := by
  rw [act_apply, Iso.conj_range, Hom.range_tensor, cut]

lemma act_map_cut (f : B.End) :
    (B.act π f).map (B.cut π U) = B.cut π fun i => (f i (π i)).map (U i) := by
  rw [act_apply, cut, Iso.conj_map, Hom.map_tensor, cut]

variable [Slot.Core C] [C.TensorVol] [C.TensorFlat] [C.Full]

lemma cut_eq_iInf :
    B.cut π U = ⨅ i, (B.pairSlot i (π i)).cut (U i) := by
  simp_rw [cut, ← Slot.iso_cut, Slot.cut_tensor, iso_join_comp_single]

lemma join_map_crossMany :
    (B.join π).hom.map (Cut.crossMany U) = ⨆ i, (B.pairSlot i (π i)).cut (U i) := by
  simp_rw [← Slot.iso_cut, Slot.cut_crossMany, iso_join_comp_single]

end Bank

variable [Slot.Core C] [C.TensorVol] [C.TensorFlat] [C.Full]

lemma Enlarge.total_cut {B B' : Bank C ι} (e : Enlarge B B') (π : Perm ι)
    (U : ∀ i, (B.pair i (π i)).Cut) :
    e.total.cut (B.cut π U) = B'.cut π fun i => (e.pair i (π i)).cut (U i) := by
  simp_rw [Bank.cut_eq_iInf, Slot.cut_iInf, ← Slot.comp_cut, e.total_comp_pairSlot]

end OAI.NumberTheory.BSD.MRP
