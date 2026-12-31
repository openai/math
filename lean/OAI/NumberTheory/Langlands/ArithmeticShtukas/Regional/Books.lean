module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Probe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Road
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.SlotPrice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WorldCore

/-!
# Local weather assumptions for Era bookings

Lower qualifiers, at a single appointment.
* Does not include seat qualifiers.
* G does not include Variegated nor S₀ subset S; Fresh required.
* Era bookings (later) use the near and probe appointments as here.
* URI weather low also uses these.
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
variable (L : Daylight g.setup) (c : County g W.T.K I)
variable (s : Sign) (fc : Col → g.clock.Color)

structure Books : Prop where
  hot : p.Hot (slotPrice g L W.scope) U c x s fc
  fits : Terrain.Fits x.shape t
  climate : Terrain.Climate U x.shape (p.v.hover x (W.scope _ hq)).base t

end Pass

namespace Glade
variable {U : UFrame I}

variable (a : Glade g W.T.K)
variable (S : Finset Nat.Primes) (r : Stage g.d.N)

variable (hq : a.d.p ∉ g.S₀)
variable (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (b : U.Branch V) (k : J → r.Packet → ℤ)
variable (t : AlleyTerrain (W.scope a.d hq))
variable (L : Daylight g.setup)
variable (s : Sign) (fc : Col → g.clock.Color)

structure Books : Prop where
  hot : a.Hot (slotPrice g L W.scope) S r U x s fc
  fresh : Lags.Fresh b k
  fits : Terrain.Fits x.shape t
  climate : Terrain.Climate V x.shape (probeTerrain (W.scope _ hq) x b k) t

end Glade

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
