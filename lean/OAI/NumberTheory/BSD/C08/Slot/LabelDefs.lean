module

public import OAI.NumberTheory.BSD.C08.Slot.Defs
public import OAI.NumberTheory.BSD.C06.Split.Defs

/-!
# Label actions at slots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot

open BSD

variable {C : Stage} [C.Full] [C.Tensor]
variable {α : Type*} [MeasurableSpace α] {X Y : C.Obj}

/-- Cylinder of a label along a slot. -/
def label (p : Slot X Y) (x : Label X.Cut α) : Label Y.Cut α :=
  x.push' p.cut ((facLink p.fac).labelValuesNonempty x)

/-- Cylinder of a cell along a slot. -/
def cell (p : Slot X Y) (b : Cell X.Cut) : Cell Y.Cut :=
  .split (p.cut b.yes) (p.cut b.no)

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
