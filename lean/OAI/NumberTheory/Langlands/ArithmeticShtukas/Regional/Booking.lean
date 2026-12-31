module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Signal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Race
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Probe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Road

/-!
# Glade and pass bookings

All climate choices explicit. If hot, for any fitting climate the booking is enabled.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections

open LatticeModifications Supply Gig Latitude Clearance
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Pallas g)
variable {I J : Type} {V : UFrame J}

namespace Pass

variable (p : Pass g W.T.K I)
variable (hq : p.v.d.p ∉ g.S₀)
variable (U : UFrame I)
variable (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (t : AlleyTerrain (W.scope p.v.d hq))

abbrev signal : Signal W where
  q := p.v.d
  hq := hq
  δ := p.d
  D := p.D
  card := p.card
  hi := p.hi
  t := t

/-- R stationary booking. -/
abbrev book : Booking W (fun _ => W.rsys) U U :=
  (p.signal W hq t).visit U (fun _ => W.visitEmb _ hq)
    (p.v.hover x (W.scope p.v.d hq)).base

end Pass

namespace Glade
variable {U : UFrame I}

variable (a : Glade g W.T.K)
variable (S : Finset Nat.Primes) (r : Stage g.d.N)
variable (τ : Hall.Fold W.T r.Axis)
variable (hq : a.d.p ∉ g.S₀)
variable (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (b : U.Branch V) (k : J → r.Packet → ℤ)
variable (t : AlleyTerrain (W.scope a.d hq))

abbrev signal : Signal W where
  q := a.d
  hq := hq
  δ := 0
  D := a.D
  card := a.card
  hi := a.hi
  t := t

/-- G probe booking. -/
abbrev book : Booking W (fun _ => W.gsys S r) U V :=
  (a.signal W hq t).drive b (probeTerrain _ x b k)
    (W.probe S r τ _ hq ((Excursion.straight g r I a.d).drives b k))

end Glade

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
