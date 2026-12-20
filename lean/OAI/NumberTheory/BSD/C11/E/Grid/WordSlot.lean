module

public import OAI.NumberTheory.BSD.C11.Word
public import OAI.NumberTheory.BSD.C08.Slot.JointDefs

/-!
# Slots in words

The representation of a word by the standard tensor gives a slot per position.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
namespace OAI.NumberTheory.BSD.C11.Word

variable {C : Stage} [C.Tensor] {V : C.Obj} {ι : Type}

/-- Point to the i'th letter inside the object representing a word. -/
def slot (w : Word V ι) (i : w.idx) : Slot V w.obj :=
  (Slot.iso w.repr.symm).comp (Slot.single (fun _ => V) i)

@[simp] lemma rebase_slot (w : Word V ι) (κ : Type) [Fintype κ] [DecidableEq κ]
    (i : w.idx) : (w.rebase κ).slot i = w.slot i :=
  rfl

end OAI.NumberTheory.BSD.C11.Word
