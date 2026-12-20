module

public import OAI.NumberTheory.BSD.Cat.Ultra.Defs
public import OAI.NumberTheory.BSD.Prob.Label.UltraDefs

/-!
# Labels through a transport

The `relLabel` relation does not use an ultrafilter. For compact metrizable
Borel targets (or Polish Borel with tightness), every family has a related limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
open BSD

variable {ι : Type*} {C : ι → Stage} {D : Stage}
variable [∀ i, (C i).Full] [D.Full] {P : Transport C D} [P.Exact]
variable {X : ∀ i, (C i).Obj} {x : D.Obj} (l : P.Link X x)

def cell (p : ∀ i, Cell (X i).Cut) : Cell x.Cut :=
  .split (l.cut fun i => (p i).yes) (l.cut fun i => (p i).no)

def relCell (p : ∀ i, Cell (X i).Cut) (q : Cell x.Cut) : Prop :=
  l.cell p = q

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α]

def relLabel (u : ∀ i, Label (X i).Cut α) (v : Label x.Cut α) : Prop :=
  Label.RelUltra l.cut u v

def tight (u : ∀ i, Label (X i).Cut α) : Prop :=
  Label.Tight l.cut u

def label [Nonempty α] (u : ∀ i, Label (X i).Cut α) : Label x.Cut α :=
  Label.ultra l.cut u

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
