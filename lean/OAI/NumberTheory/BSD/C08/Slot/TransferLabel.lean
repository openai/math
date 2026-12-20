module

public import OAI.NumberTheory.BSD.C08.Slot.Label
public import OAI.NumberTheory.BSD.C08.Slot.Transfer
public import OAI.NumberTheory.BSD.C06.Split.TransportDefs
public import OAI.NumberTheory.BSD.Cat.ScaleDefs
import OAI.NumberTheory.BSD.C06.Split.TransportAction
import OAI.NumberTheory.BSD.C08.Slot.TransferOps
import OAI.NumberTheory.BSD.C08.Slot.Square

/-!
# Label actions through slots: transfer and intertwining
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage

open BSD
variable {α : Type*} [MeasurableSpace α]

namespace AddFun.Link

variable {C D : Stage} [C.Full] [D.Full] [C.Tensor] [D.Tensor] [D.TensorVol]
variable {F : AddFun C D} [F.Monoidal]
variable {X Y : C.Obj} {x y : D.Obj} {l : F.Link X x} {m : F.Link Y y}
variable {p : Slot X Y} {q : Slot x y}

@[xfer]
theorem relSlot.cell (h : l.relSlot m p q) {a b} (ha : l.relCell a b) :
    m.relCell (p.cell a) (q.cell b) := by
  apply relCell.of_proj
  rw [Slot.proj_cell, Slot.proj_cell]
  exact h.end ha.proj

@[xfer]
theorem relSlot.label [C.TensorVol] [F.RExact] [F.Scaling]
    (h : l.relSlot m p q) {a : Label X.Cut α} {b} (ha : l.relLabel a b) :
    m.relLabel (p.label a) (q.label b) := by
  apply relLabel.of_rel
  intro s _
  rw [Slot.cell_label, Slot.cell_label]
  exact h.cell (ha.cell s)

end AddFun.Link

namespace Transport.Link

variable {ι : Type*} {C : ι → Stage} {D : Stage}
variable [∀ i, (C i).Full] [D.Full] [∀ i, (C i).Tensor] [D.Tensor] [D.TensorVol]
variable {P : Transport C D} [P.Monoidal] [P.Exact]
variable {X Y : ∀ i, (C i).Obj} {x y : D.Obj} {l : P.Link X x} {m : P.Link Y y}
variable {p : ∀ i, Slot (X i) (Y i)} {q : Slot x y}

@[xfer]
theorem relSlot.cell (h : l.relSlot m p q) {a b} (ha : l.relCell a b) :
    m.relCell (fun i => (p i).cell (a i)) (q.cell b) := by
  apply relCell.of_proj
  simp only [Slot.proj_cell]
  exact h.end ha.proj

@[xfer]
theorem relSlot.label [TopologicalSpace α] [∀ i, (C i).TensorVol]
    (h : l.relSlot m p q) {a : ∀ i, Label (X i).Cut α} {b} (ha : l.relLabel a b) :
    m.relLabel (fun i => (p i).label (a i)) (q.label b) := by
  refine ha.vertical (q.rel_label b) fun s => ?_
  simp only [Slot.cell_label]
  rw [(h.cell (l.rel_cell _)).eq]
  exact q.rel_cell _

end Transport.Link

namespace Slot.Square

variable {C : Stage} [C.Full] [C.Tensor] [C.TensorVol]
variable {X Y X' Y' : C.Obj}
variable {p : Slot X Y} {p' : Slot X' Y'} {f : X ⟶ₒ X'} {g : Y ⟶ₒ Y'}

theorem intertwines_cell (h : p.Square p' f g) (hf : f ≠ 0)
    {a : Cell X.Cut} {b : Cell X'.Cut} (ha : a.Intertwines f b) :
    (p.cell a).Intertwines g (p'.cell b) := by
  constructor
  · rw [yes_cell, yes_cell]; exact h.map_cut hf ha.1
  · rw [no_cell, no_cell]; exact h.map_cut hf ha.2

theorem intertwines_label (h : p.Square p' f g) (hf : f ≠ 0)
    {a : Label X.Cut α} {b : Label X'.Cut α} (ha : a.Intertwines f b) :
    (p.label a).Intertwines g (p'.label b) := by
  intro s hs
  rw [ev_label, ev_label]
  exact h.map_cut hf (ha s hs)

end Slot.Square

end OAI.NumberTheory.ShaFiniteness.Stage
