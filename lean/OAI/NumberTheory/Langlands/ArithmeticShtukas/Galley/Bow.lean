module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Salt
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Layout
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Lading
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Press.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.Armor.ArmorLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Coinage

/-!
# Fixed-frame bow

At a given preparation. Common low data for all slot choices (face,
layout). Gives a bare lot and its seed graph in spectator syntax.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open LatticeModifications Supply PIT Emission
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]

structure Bow (x : Brine K S U) where
  gear (i) : Graded (x.B i).N Grade
  kit : I → Kit
  scale : I → Scale

namespace Bow

variable {x : Brine K S U} (z : Bow x)

@[instance_reducible] def M : Machine I where
  bench := x.B
  R := z.gear

@[instance_reducible] def v : Viewer z.M :=
  ⟨fun i => (x.salt i).armor.lamp (), fun _ => ()⟩

@[instance_reducible] def rod (i : I) : Rod K Grade :=
  ⟨x.B i, _, (z.v.lamp i).eye, (x.salt i).wire, z.gear i⟩

abbrev Lad (F) := Lading U z.kit F

variable (F : Face) (L : Layout S)

@[instance_reducible] def st : PIT.Station I where
  U := U
  K := z.kit
  s := z.scale
  F := F
  batch := 5
  starts i := (z.kit i).Struck F 3
  trim := RoleSpare U

@[instance_reducible] def wharf : Wharf z.M where
  st := z.st F
  roles _ := L.rolesTest
  region _ := L.regionTest

@[instance_reducible] def hedge : Hedge z.M where
  st := z.st F
  roles _ := L.rolesSeed
  region _ := L.regionSeed

abbrev edict : Edict z.M Idle F := bare (z.wharf F L) z.v

abbrev grove := (z.hedge F L).grove

@[instance_reducible] def lot : Lot K I where
  M := z.M
  v := z.v
  wires i := (x.salt i).wire
  hedge := z.hedge F L

abbrev seeds := (z.lot F L).seeds (D := Idle) (fun _ => True)

abbrev Y := z.Lad F L.rolesSeed
abbrev Cell := Press.Cell x.Spool (z.Y F L)

@[instance_reducible] def grain {F} {r}
    (y : z.Lad F r) (V : x.Spool) : Grain z.M.N :=
  ⟨y.w, y.width, V.1⟩

@[instance_reducible] def name (c : z.Cell F L) : (z.seeds F L).Obj :=
  (⟨z.grain c.y c.X, c.y.usage, c.y.has, c.X.2⟩, 0)

@[instance_reducible] def decode (a : (z.seeds F L).Obj) : z.Cell F L :=
  ⟨⟨_, _, a.1.2.usage, a.1.2.width⟩, ⟨_, a.1.2.bound⟩⟩

def nameEquiv : z.Cell F L ≃ (z.seeds F L).Obj where
  toFun := z.name F L
  invFun := z.decode F L
  left_inv _ := rfl
  right_inv a := Prod.ext rfl (show (0 : Idle) = a.2 from Subsingleton.elim ..)

/-- Keeps the right-factor idle edges so graph retitling applies. -/
@[instance_reducible] def plate : Press.Plate x.Spool (z.Y F L) where
  edge u v := (z.seeds F L).edge (z.name F L u) (z.name F L v)

abbrev Arrow (u v : z.Cell F L) :=
  (z.hedge F L).Arrow (z.grain u.y u.X) (z.grain v.y v.X)

def write {u v} (f : z.Arrow F L u v) : (z.plate F L).edge u v :=
  @DG.Graph.BoxEdge.horizontal (z.grove F L).graph (relief (fun _ : Idle => True))
    (z.name F L u).1 (z.name F L v).1 f (0 : Idle)

end Bow

/-- Packaging a theme's years against common rank inventories. -/
structure Port (x : Brine K S U) (T : Theme I) where
  gear (i) : (T i).Record → Graded (x.B i).N Grade
  stampAux (i) : ℚ → (x.B i).N

namespace Port
variable {x : Brine K S U} {T : Theme I} (p : Port x T)

@[instance_reducible] def years (L : Layout S) : Years K T := fun i => {
  bench := x.B i
  gear := p.gear i
  rolesSeed := L.rolesSeed
  rolesTest := L.rolesTest
  regionSeed := L.regionSeed
  regionTest := L.regionTest
  stampAux := p.stampAux i
  lamp := (x.salt i).armor.lamp ()
  wires := (x.salt i).wire
}

/-- Slot low data at a preparation. -/
@[instance_reducible] def bow (m : T.Records) : Bow x where
  gear i := p.gear i (m i)
  kit := m.kit
  scale := m.scale

theorem station (m : T.Records) (F : Face) :
    (p.bow m).st F = m.station U F := rfl

theorem rod (m : T.Records) (L : Layout S) :
    (p.bow m).rod = (p.years L).rod m := rfl

end Port
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

