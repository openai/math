module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Keel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Stream

/-!
# Endpoint boat
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

open scoped Ac
open LatticeModifications LatticeModifications.Place Coat Display Yard Cloud

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {m : Actual B p}
variable (t : Timbral m)
variable (v : t.Valid) (a : Band (chart p)) (c : Cabin) (z : a.Ends c.J)

abbrev keel (m : Actual B p) (c : Cabin) : Keel where
  I := c.J
  U := c.V
  pos := m.A
  actualQ := m.toPodium.minusQ
  epQ := cabin_minusQ m c

def derm : (keel m c).Sheet :=
  letI := (t.root a c).minusQ
  surfaced (t.actor a c).op

@[instance_reducible]
def boat : Boat where
  toHull := (keel m c).hull (t.derm a c)
  dye := t.dye v a c
  ep := (t.epProbe v a c z).readout
  shines := (t.epProbe v a c z).shines
  scale_one := t.epProbe_scale v a c z
  whisk Z := (((v.valid a).holds c.V).ep_whisk z (Ac.Obj.unop Z)).op
    (((v.valid a).holds c.V).ep_scalar z)
  move M := (((v.valid a).holds c.V).ep_move z M).op
    (((v.valid a).holds c.V).ep_scalar z)
  ferry := (keel m c).ferry (t.derm a c)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
