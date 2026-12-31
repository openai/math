module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Dye
public import OAI.NumberTheory.Langlands.LatticeModifications.Socket.Spectator
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Hold

/-!
# Matched hulls

Three cloud positions, already oriented for coefficients, sharing
wires for literal coordinates. `A` has the single-stage wires; `D` and `E`
both have the corresponding spool wires. We use this abstraction to keep
spool-window proofs independent of rig and timbral syntax.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]

/-- Cloud over given raw wires and store. -/
structure Surface (N : Ac.{0}) [Tensor N] (S : Store.{0}) where
  C : Ac.{0}
  [abel : Abel C]
  [measured : Measured C]
  [depths : Depths C]
  [directed : DirectedStore S]
  W : Wires N C
  [rich : W.Rich]
  R : W.Running S
  handles : R.HasHandles
  [q : QLinear C]

attribute [instance] Surface.q

@[instance_reducible]
def Surface.cloud {N} [Tensor N] {S} (s : Surface N S) : Cloud :=
  {s with N, S}

instance {N} [Tensor N] {S} (s : Surface N S) :
    QLinear s.cloud.C := s.q

def surfaced (A : Cloud) [QLinear A.C] : Surface A.N A.S := {A with}

/-- Three apertures in a twin. All minus oriented; `pos` indexes the spools. -/
structure Hull where
  I : Type
  U : UFrame I
  pos : Cloud
  actual : Surface pos.N.op pos.S
  derm : Surface (U.Spool (fun _ => pos)).op (U.store (fun _ => pos.S))
  endpoint : Surface (U.Spool (fun _ => pos)).op (U.store (fun _ => pos.S))

namespace Hull

variable (q : Hull) (w : Height)

abbrev d := q.derm.cloud
abbrev a := q.actual.cloud
abbrev e := q.endpoint.cloud

abbrev D := q.d.armor
abbrev A := q.a.armor
abbrev E := q.e.armor

abbrev N₀ := q.d.N
abbrev N := q.D.B.N
abbrev NA := q.A.B.N
abbrev NE := q.E.B.N

abbrev peek (i : q.I) : AF q.N₀ q.a.N :=
  (q.U.pass (fun _ => q.pos) i).op

abbrev each (X : q.N) (i : q.I) : q.NA := q.peek i X

abbrev inD := q.d.armorInner.incl
abbrev inE := q.e.armorInner.incl
abbrev inA (i : q.I) := (q.peek i).seq q.a.armorInner.incl.toAF

variable (X Y : q.N)

/-- Family of actual arrows on spool wires. -/
abbrev Fam := ∀ i, q.A.B.Arr (q.each X i) (q.each Y i)

abbrev dv := (q.D.eye w).eval X
abbrev av (i : q.I) := (q.A.eye w).eval (q.each X i)
abbrev ev := (q.E.eye w).eval X

abbrev Bags := ∀ i, Sb (q.av w X i)
abbrev Lines := ∀ i, Mor (q.av w X i) (q.av w Y i)
abbrev HE := Mor (q.ev w X) (q.ev w Y)

section
variable {X Y : q.N₀} (f : Mor X Y)

abbrev rawD : q.D.B.Arr X Y := q.D.B.F.map (q.inD.map f)
abbrev rawA : q.Fam X Y := fun i => q.A.B.F.map ((q.inA i).map f)
abbrev rawE : q.HE w X Y := (q.E.eye w).eval.map (q.inE.map f)
end

end Hull
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
