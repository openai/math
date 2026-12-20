module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Link
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-! Transport of tensor products across links. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical


namespace Map.LinkedStack

variable {D : Sheet} [C.Tensor] [D.Tensor] {F : C.Map D} [F.Sym]
  [Finite ι] [Finite κ] {s : C.Stack ι} {t : D.Stack ι}
  {p : ι → F.Link} {w : F.Link}
  (h : LinkedStack s t p w)
include h

theorem tensor {s' : C.Stack κ} {t' : D.Stack κ} {p' : κ → F.Link} {w' : F.Link}
    (k : LinkedStack s' t' p' w') :
    LinkedStack (s.tensor s') (t.tensor t') (fun i => p i.1 * p' i.2) (w * w') where
  part_src i := by simp [h.part_src,k.part_src]
  part_tgt i := by simp [h.part_tgt,k.part_tgt]
  src := by simp [h.src,k.src]
  tgt := by simp [h.tgt,k.tgt]
  arr_inc i := by
    rw [Stack.tensor_inc, Link.arr_mul _ _ _ _ (h.inc_on _) (k.inc_on _),
      h.arr_inc, k.arr_inc, Stack.tensor_inc]

theorem tensorRight (l : F.Link) :
    LinkedStack (s.tensorRight l.src) (t.tensorRight l.tgt) (fun i => p i * l) (w * l) where
  part_src i := by simp [h.part_src]
  part_tgt i := by simp [h.part_tgt]
  src := by simp [h.src]
  tgt := by simp [h.tgt]
  arr_inc i := by
    have d : l.src.id :ₒ l.src ⟶ l.src := by simp
    rw [Stack.tensorRight_inc, Link.arr_mul _ _ _ _ (h.inc_on _) d,
      h.arr_inc, Link.arr_id, Stack.tensorRight_inc]

theorem tensorRight_of (l : F.Link) {X Y} (x : l.src = X) (y : l.tgt = Y) :
    LinkedStack (s.tensorRight X) (t.tensorRight Y) (fun i => p i * l) (w * l) := by
  subst X Y
  exact h.tensorRight l

theorem tensorLeft (l : F.Link) :
    LinkedStack (s.tensorLeft l.src) (t.tensorLeft l.tgt) (fun i => l * p i) (l * w) where
  part_src i := by simp [h.part_src]
  part_tgt i := by simp [h.part_tgt]
  src := by simp [h.src]
  tgt := by simp [h.tgt]
  arr_inc i := by
    have d : l.src.id :ₒ l.src ⟶ l.src := by simp
    rw [Stack.tensorLeft_inc, Link.arr_mul _ _ _ _ d (h.inc_on _),
      h.arr_inc, Link.arr_id, Stack.tensorLeft_inc]

theorem tensorLeft_of (l : F.Link) {X Y} (x : l.src = X) (y : l.tgt = Y) :
    LinkedStack (s.tensorLeft X) (t.tensorLeft Y) (fun i => l * p i) (l * w) := by
  subst X Y
  exact h.tensorLeft l

end Map.LinkedStack
end OAI.NumberTheory.BSD.RADCOM.Sheet
