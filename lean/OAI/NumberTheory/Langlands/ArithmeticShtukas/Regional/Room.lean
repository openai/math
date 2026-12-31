module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Seats
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Pass

/-!
# Room holders

Qualifications for a regional room holder, before Booking.
These criteria, plus Booking, are the intended local inputs for
the horizontal angle activation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Gig
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  (W : Hanger g)
variable {I J : Type} {U : UFrame I} {V : UFrame J}

section

variable (c : County g W.T.K I) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (d : Deck U) (m : (W.Rgov.script.theme I).Records)
variable (s : Sign) (j : ℚ)

structure RRoom : Prop where
  eligible : c.Eligible U x
  under : d.Under x.shape
  ok : (W.Rgov.rPatch c x).OK d m
  covers : d.Covers s.pair.face
  pos : 0 < j

end

section

variable (S : Finset Nat.Primes) (r : Stage g.d.N) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
variable (d : Deck U) (m : ((W.G S r).script.theme I).Records)
variable (s : Sign) (j : ℚ)

structure GRoom : Prop where
  subset : g.S₀ ⊆ S
  variegated : g.Variegated r U x
  under : d.Under x.shape
  ok : ((W.G S r).gPatch x).OK d m
  covers : d.Covers s.pair.face
  pos : 0 < j

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
