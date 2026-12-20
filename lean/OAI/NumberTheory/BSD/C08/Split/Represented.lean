module
public import OAI.NumberTheory.BSD.C06.Split.Wire
public import OAI.NumberTheory.BSD.C06.Split.TransportDefs
public import OAI.NumberTheory.BSD.C08.Split.EdgeTest
public import OAI.NumberTheory.BSD.C08.Slot.LabelDefs
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal

/-!
# Representation goals

Intermediate statements for realizing a cocycle as a weak limit of
actual cocycles after adding a spectator. The spectator itself does
not need representatives.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.C08.Split
open ShaFiniteness Stage

variable {K : Type} [Group K] [MetricSpace K] [MeasurableSpace K]
variable {D D' : Stage} [D.Full] [D.Tensor] [D'.Full] [D'.Tensor]
variable {I : Type} (Q : Transport (fun _ : I => D) D') [Q.Exact] [Q.Monoidal]
variable {x : D'.Obj}

/-- A limit of exactly commuting edge tests, after adding spectators.
Vertex and edge volumes one. -/
def TestRepresented (z : Label (x ⊗ₒ x).Cut K) : Prop :=
  ∃ (V W : I → D.Obj) (v w : D'.Obj) (m : Q.Link V v) (n : Q.Link W w) (p : Slot x v)
    (R : ∀ i, Label ((V i ⊗ₒ V i) ⊗ₒ W i).Cut K),
    (∀ i, (V i).vol = 1) ∧ (∀ i, (W i).vol = 1) ∧ (∀ i, IsEdgeTest (R i)) ∧
    ((m.tens m).tens n).relLabel R (((Slot.left _ _).comp (p.tens p)).label z)

/-- A limit of exact cocycles after a positive spectator.
(With tensor volume, this implicitly requires `x` to be positive.) -/
def Represented (z : Label (x ⊗ₒ x).Cut K) : Prop :=
  ∃ (Y : I → D.Obj) (y : D'.Obj) (m : Q.Link Y y) (p : Slot x y)
    (Z : ∀ i, Label (Y i ⊗ₒ Y i).Cut K),
    0 < y.vol ∧ (∀ i, (Z i).IsCocycle) ∧
    (m.tens m).relLabel Z ((p.tens p).label z)

end OAI.NumberTheory.BSD.C08.Split
