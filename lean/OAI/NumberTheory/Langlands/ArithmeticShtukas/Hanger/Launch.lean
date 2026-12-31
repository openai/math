module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.ArcRY.Passage.Berth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Manager
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Reception
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.TicketPad
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Amber

/-!
# Launching a disk campaign from a generic pad
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

open ArcRY

namespace Hanger

open ArithmeticIntersections

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    (W : Hanger g) [W.Reception]

section

variable {S : Finset Nat.Primes} [(W.T.levelLock S).CanFold]
    {d : Donor W.T.K} (hd : d.p ∉ g.S₀) (hs : d.p ∉ S)
    {s : Stage g.d.N} {y : s.Packet}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    (X : Spark g) (r : Passage d.p y U V)

abbrev arcHatch : r.Launchers (W.scope d hd) X (W.t d hd) (W.gsys S s) :=
  fun C j => W.hatch d hd S hs y (r.k j)
    (r.isle g (W.scope d hd) X.colors j).v.a C

end

/-- Launching unary preparations. Use on the post-passage along
the stage branch if needed. -/
structure ArcLaunch : Prop where
  active {S : Finset Nat.Primes} [(W.T.levelLock S).CanFold]
    (hS : g.S₀ ⊆ S) {d : Donor W.T.K} (hd : d.p ∉ g.S₀) (hs : d.p ∉ S)
    {s : Stage g.d.N} {y : s.Packet}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {X : Spark g} {r : Passage d.p y U V}
    (amber : (W.t d hd).Amber (W.scope d hd) (fun _ => g.slot (W.scope d hd)))
    (hx : X.Short) (hr : r.Weaves)
    {a : (W.G S s).Pad U} (ha : (W.G S s).GApt (X.ramp I) a) :
      ∃ n, r.Active (W.scope d hd) X a (W.arcHatch hd hs X r) n

end Hanger
end OAI.NumberTheory.Langlands.ArithmeticShtukas
