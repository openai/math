module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.RProgram
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lane
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.YearReady

/-!
Parquet straight era eligibility. Government law used by R/G appointment builders.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret

open ArithmeticIntersections

open _root_.Filter _root_.Topology LatticeModifications Supply PIT Anchor Stereo
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [VelocityKit.{0}] [Serre.Available.{0}]
    {S : Finset Nat.Primes} {s : Stage g.d.N}
    {W : Pallas g} {D : Daylight g.setup} {I : Type}
    {U : UFrame I} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {b : Pins}

structure CardG (W : Pallas g) (S : Finset Nat.Primes) (s : Stage g.d.N) (I : Type) where
  d : Donor W.T.K
  hd : d.p ∉ g.S₀
  hs : d.p ∉ S
  root : (W.scope d hd).RootDay (g.slot (W.scope d hd))
  speed : g.clock.Panel → ℝ
  run : Mission.Run (fun _ : I => W.parquet S s) (W.o d hd) (W.scope d hd)
    (fun _ => g.slot (W.scope d hd))

namespace CardG
variable (a : CardG W S s I)

abbrev straight := Excursion.straight g s I a.d

abbrev plan (b : Pins) :
    Program g.setup (B := W.bg) (fun _ : I => W.parquet S s) s.Packet b :=
  ⟨W.o _ a.hd, W.scope _ a.hd, a.straight.rig _ 1, g.slotNest_ready _, a.root, a.speed, a.run⟩

abbrev Lane (U : UFrame I) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) : Prop :=
  Hall.Lane W U a.straight a.hd a.hs (.id (W.parquet S s)) x a.run
end CardG

structure StartsG (D : Daylight g.setup)
    {w : Foundry W.bg g.setup} {shop : w.Shop}
    (b : Pins) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) (E : U.Epoch)
    (C : Career shop U (fun _ => W.parquet S s)) (wide : Qty → Prop)
    (a : CardG W S s I) (μ : Qty → ℝ) : Prop where
  lane : a.Lane U x
  velocity : Velocity (a.plan b) U
  pay : C.Funded (a.plan b).meeting D E (a.plan b).n wide μ

def GovernsG (D : Daylight g.setup) (W : Pallas g) : Prop :=
  ∀ {S : Finset Nat.Primes} {s : Stage g.d.N}
    {I : Type} {U : UFrame I} {w : Foundry W.bg g.setup} {shop : w.Shop}
    {b : Pins} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I} {E : U.Epoch}
    {C : Career shop U (fun _ => W.parquet S s)} {wide : Qty → Prop}
    {a a' : CardG W S s I} {μ μ'},
    g.S₀ ⊆ S →
    C.f ⊆ x.shape → b.x ∈ x.shape → b.y ∈ x.shape → C.Runs →
    StartsG D b x E C wide a μ → StartsG D b x E C wide a' μ' →
      Joint C (a.plan b).meeting (a'.plan b).meeting wide μ μ'

/-- Hero episode year CM law. -/
structure Government (D : Daylight g.setup) (W : Pallas g) : Prop where
  regular (S : W.FarFleet) : S.Prepared W.good W.f.tuner → GovernsR D S
  generic : GovernsG D W


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret
