module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Hold.Manifest
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat

/-!
# Keel: a hull built over a brew
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard

open scoped Ac
open LatticeModifications Coat Cloud

variable [Wires.ExtensionKit.{0,0}]
variable [Serre.Available.{0}] [Brew]

structure Keel where
  I : Type
  U : UFrame I
  pos : Cloud
  [central : pos.Central]
  [actualQ : QLinear pos.op.C]
  [epQ : QLinear (U.brew (fun _ => pos)).op.C]

attribute [instance] Keel.central

namespace Keel

variable (s : Keel)

abbrev hold (w : Height) : Hold :=
  { s with A := s.pos, w }

def actual : Surface s.pos.N.op s.pos.S :=
  letI := s.actualQ
  surfaced s.pos.op

abbrev Sheet :=
  Surface (s.U.Spool (fun _ => s.pos)).op (s.U.store (fun _ => s.pos.S))

def endpoint : s.Sheet :=
  letI := s.epQ
  surfaced (s.U.brew (fun _ => s.pos)).op

@[instance_reducible]
def hull (derm : s.Sheet) : Hull :=
  { s with actual := s.actual, derm := derm, endpoint := s.endpoint }

@[instance_reducible]
def ferry (derm : s.Sheet) (w : Height) : (s.hull derm).Ferry w :=
  let b := s.hold w
  letI : QLinear b.A.op.C := s.actualQ
  letI : QLinear b.B.op.C := s.epQ
  {
    ship := b.ship
    load := b.load
    top := b.ship_top
    bot := b.ship_bot
    sup := b.ship_sup
    inf := b.ship_inf
    mono := b.ship_le_ae
    size := b.rk_ship
    supports X p hp := b.supports_ship X p (fun _ => ⊥) (.of_forall hp)
    push := b.ship_push
    pull := b.ship_pull
    lcyl := b.ship_lcyl
    congr := b.load_eq_ae
    zero := b.load_zero
    id := b.load_aid
    add := b.load_add
    seq := b.load_seq
    raw := b.load_map
    wr := b.load_wr
    wl X Y f Z := b.load_wl X Y Z f
  }

end Keel
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
