module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lane
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Race

/-!
# Source of lanes

Closure assumption for Causeway.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections

open LatticeModifications Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {S : Finset Nat.Primes} {s : Stage g.d.N}
    {I : Type} (W : Pallas g) (U : UFrame I)

namespace Hall

/-- Lag missions certify lanes at folded colors. -/
structure WingLane (W : Pallas g) (S : Finset Nat.Primes) (s : Stage g.d.N)
    (τ : Fold W.T s.Axis) : Prop where
  lane {I : Type} {U : UFrame I}
      (e : Excursion g W.T.K s I) (hd : e.d.p ∉ g.S₀) (hs : e.d.p ∉ S) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) :
    e.Eligible S U x →
    Lane W U e hd hs (.id (W.parquet S s)) x
      (fun i => spin W S s τ e.d hd (e.pre i) (x.colors i))

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas
