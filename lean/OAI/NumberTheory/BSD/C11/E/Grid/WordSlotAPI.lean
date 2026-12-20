module

public import OAI.NumberTheory.BSD.C11.E.Grid.WordSlot
public import OAI.NumberTheory.BSD.C11.Script.Defs
public import OAI.NumberTheory.BSD.C08.Slot.Core
import OAI.NumberTheory.BSD.C08.Slot.Canonical

/-!
# Slots in words: API
-/

public section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
namespace OAI.NumberTheory.BSD.C11.Word

variable {C : Stage} [C.Tensor] [Slot.Core C] {X A : C.Obj} {α : Type}

lemma joint_slot (w : Word X α) : Slot.Joint w.slot :=
  (Slot.joint_single _).post (Slot.iso w.repr.symm)

lemma ext_slot (w : Word X α) {p q : Slot w.obj A}
    (h : ∀ i, p.comp (w.slot i) = q.comp (w.slot i)) : p = q := by
  have he : p.comp (Slot.iso w.repr.symm) = q.comp (Slot.iso w.repr.symm) :=
    Slot.ext_single fun i => by rw [Slot.comp_assoc, Slot.comp_assoc]; exact h i
  simpa using congrArg (fun r => r.comp (Slot.iso w.repr)) he

lemma eq_recognize (w : Word X α) (i : w.idx) (p : Slot X w.obj)
    (hp : (Slot.iso w.repr).comp p = Slot.single (fun _ => X) i) :
    w.slot i = p := by rw [slot, ← hp, Slot.iso_symm_comp_assoc]

lemma word_slot (s : Shape α) (X : C.Obj) (i : s.idx) :
    (s.word X).slot i = Slot.single (fun _ => X) i := by
  exact eq_recognize _ _ _ (Slot.id_comp _)

lemma one_slot (X : C.Obj) (α : Type) [Fintype α] [DecidableEq α] (i : Unit) :
    (one X α).slot i = Slot.id X := by
  apply eq_recognize
  rw [Slot.comp_id]
  exact Slot.iso_tensorOne_symm _

lemma add_slot_inl (w v : Word X α) (i : w.idx) :
    (w.add v).slot (Sum.inl i) = (Slot.left _ _).comp (w.slot i) := by
  apply eq_recognize
  simp [slot, add, addRepr]

lemma add_slot_inr (w v : Word X α) (i : v.idx) :
    (w.add v).slot (Sum.inr i) = (Slot.right _ _).comp (v.slot i) := by
  apply eq_recognize
  simp [slot, add, addRepr]

lemma bind_slot (w : Word X α) (v : Word w.obj w.axis) (i : v.idx × w.idx) :
    (w.bind v).slot i = (v.slot i.1).comp (w.slot i.2) := by
  apply eq_recognize
  simp [slot, bind, bindRepr]

lemma perm_slot (w v : Word X α) (e : w.idx ≃ v.idx) (i : w.idx) :
    (Slot.iso (w.permObj v e)).comp (w.slot i) = v.slot (e i) := by
  simp [permObj, permRepr, slot]

lemma of_slot
    (X : C.Obj) (α : Type) [Fintype α] [DecidableEq α] (J : Type)
    [Fintype J] [DecidableEq J] [Nonempty J] (i : J) :
    (of X α J).slot i = Slot.single (fun _ => X) i :=
  word_slot (Shape.of α J) X i

end OAI.NumberTheory.BSD.C11.Word
