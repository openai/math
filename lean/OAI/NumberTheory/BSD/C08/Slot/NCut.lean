module

public import OAI.NumberTheory.BSD.C08.Slot.Nary
public import OAI.NumberTheory.BSD.Cat.NCyl
import OAI.NumberTheory.BSD.Cat.Grid.Cyl
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.C08.Slot.Canonical

/-!
# Cut actions at tensor slots
-/

public section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot
open Obj

variable {C : Stage} [C.Tensor] [Core C] [C.TensorVol]
variable {ι : Type*} [Finite ι] {A : C.Obj} {X Y : ι → C.Obj}

lemma single_cut [C.Strict] (X : ι → C.Obj) (i : ι) (U : (X i).Cut) :
    (single X i).cut U = cyl X i U := by
  rw [single_eq, of_cut]
  rw [← map_tensorSplit_cyl, Iso.symm_hom_map]

variable [C.Full] [C.TensorFlat] (U : ∀ i, (X i).Cut)

lemma tensor_eq_iInf :
    Cut.tensor U = ⨅ i, (single X i).cut (U i) := by
  simp only [single_cut, Cut.tensor_eq_iInf_cyl]

omit [C.TensorFlat] in
lemma crossMany_eq_iSup :
    Cut.crossMany U = ⨆ i, (single X i).cut (U i) := by
  simp only [single_cut, Cut.crossMany_eq_iSup_cyl]

lemma cut_tensor (p : Slot (Obj.tensor X) A) :
    p.cut (Cut.tensor U) = ⨅ i, (p.comp (single X i)).cut (U i) := by
  simp only [tensor_eq_iInf, cut_iInf, comp_cut]

lemma cut_crossMany (p : Slot (Obj.tensor X) A) :
    p.cut (Cut.crossMany U) = ⨆ i, (p.comp (single X i)).cut (U i) := by
  simp only [crossMany_eq_iSup, cut_iSup, comp_cut]

lemma join_cut_tensor (p : ∀ i, Slot (X i) A) (hp : Joint p) :
    (join p hp).cut (Cut.tensor U) = ⨅ i, (p i).cut (U i) := by
  simp only [cut_tensor, join_comp_single]

lemma join_cut_crossMany (p : ∀ i, Slot (X i) A) (hp : Joint p) :
    (join p hp).cut (Cut.crossMany U) = ⨆ i, (p i).cut (U i) := by
  simp only [cut_crossMany, join_comp_single]

lemma tensor_cut (p : ∀ i, Slot (X i) (Y i)) :
    (tensor p).cut (Cut.tensor U) = Cut.tensor fun i => (p i).cut (U i) := by
  rw [cut_tensor, tensor_eq_iInf]
  simp_rw [tensor_comp_single, comp_cut]

lemma tensor_cut_crossMany (p : ∀ i, Slot (X i) (Y i)) :
    (tensor p).cut (Cut.crossMany U) = Cut.crossMany fun i => (p i).cut (U i) := by
  rw [cut_crossMany, crossMany_eq_iSup]
  simp_rw [tensor_comp_single, comp_cut]

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
