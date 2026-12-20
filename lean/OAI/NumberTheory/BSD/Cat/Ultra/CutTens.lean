module

public import OAI.NumberTheory.BSD.Cat.Grid.CutDefs
public import OAI.NumberTheory.BSD.Cat.Ultra.Exact
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal

/-!
# Transport of cut boxes and crosses
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link

variable {ι : Type*} {C : ι → Stage} {D : Stage}
variable [∀ i, (C i).Tensor] [D.Tensor]
variable {P : Transport C D} [P.Exact] [P.Monoidal]
variable {X Y : ∀ i, (C i).Obj} {x y : D.Obj}
variable {l : P.Link X x} {m : P.Link Y y}
variable {U : ∀ i, (X i).Cut} {V : ∀ i, (Y i).Cut} {u : x.Cut} {v : y.Cut}

@[xfer] theorem relCut.tens (hu : l.relCut U u) (hv : m.relCut V v) :
    (l.tens m).relCut (fun i => U i ⊗ₛ V i) (u ⊗ₛ v) :=
  ((l.rel_incl hu).tens (m.rel_incl hv)).range

@[xfer] theorem relCut.cross (hu : l.relCut U u) (hv : m.relCut V v) :
    (l.tens m).relCut (fun i => (U i).cross (V i)) (u.cross v) :=
  (hu.tens m.rel_top).sup (l.rel_top.tens hv)

variable (l m U V)

theorem cut_tens :
    (l.tens m).cut (fun i => U i ⊗ₛ V i) = l.cut U ⊗ₛ m.cut V :=
  (l.rel_cut U).tens (m.rel_cut V)

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
