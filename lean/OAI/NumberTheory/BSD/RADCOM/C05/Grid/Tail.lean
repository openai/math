module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Split
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Laws

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.PadGrid

variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Length] [C.Tensor]

/-- Properties of the trailing system. In particular this ensures types for
trailing arrows, as needed when working with `Split`. -/
structure Tail (Y : PadGrid T C) (k : Kinds) (rw : Bool) (p : Finset ℕ) : Prop where
  split : Y.Split (0 : Shape k) rw p Y
  isGrid {a} : a ⊆ p → (Y.grid a).IsGrid (k.coord a) rw 1

end OAI.NumberTheory.BSD.RADCOM.C05.PadGrid
