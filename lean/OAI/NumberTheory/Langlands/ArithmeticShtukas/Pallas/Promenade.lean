module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Wood
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lane
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Sap
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Charter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mild

/-!
# The horizontal purchase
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

namespace Pallas

open Hall Tender

variable [VelocityKit.{0}]

structure Promenade : Prop where
  rb (q) : (W.tree.bureau q).RCharter
  rripe {I : Type} {U : UFrame I} {c : County g W.T.K I} {x}
      (h : c.Mild U x) : Ripe (W.tree.purse c x) U x.shape
  rpass {I : Type} {U : UFrame I} {c : County g W.T.K I}
      (h : c.Stable U) {x A z b} :
    Pass (W.tree.purse c x) U A z b ↔ W.tree.Wins U c x A z b
  gb {S : Finset Nat.Primes} (hS : g.S₀ ⊆ S) {s : Stage g.d.N}
      (τ : Hall.Fold W.T s.Axis) (q) : ((W.grove S s τ).bureau q).GCharter s
  gripe {S : Finset Nat.Primes} (hS : g.S₀ ⊆ S) {s : Stage g.d.N}
      (τ : Hall.Fold W.T s.Axis)
      {I : Type} {U : UFrame I} {x} (hx : g.Variegated s U x) :
    Ripe ((W.grove S s τ).purse x) U x.shape
  gpass {S : Finset Nat.Primes} (hS : g.S₀ ⊆ S) {s : Stage g.d.N}
      (τ : Hall.Fold W.T s.Axis) {I : Type} {U : UFrame I}
      {e : Excursion g W.T.K s I} {hd : e.d.p ∉ g.S₀} {hs : e.d.p ∉ S}
      {x r} (h : Lane W U e hd hs (.id (W.parquet S s)) x r)
      {A z} (rate : Rate U x.shape A z) {b} :
    Pass ((W.grove S s τ).purse x) U A z b ↔ Pass (hike r) U A z b
  give {S : Finset Nat.Primes} (hS : g.S₀ ⊆ S) {s : Stage g.d.N}
      (τ : Hall.Fold W.T s.Axis)
      {I : Type} {U : UFrame I} {T : WireSys W.bg.N} [T.Complete] [T.Independent]
      {e : Excursion g W.T.K s I} {hd : e.d.p ∉ g.S₀} {hs : e.d.p ∉ S}
      {μ : (W.parquet S s).Spec T} {x r} (h : Lane W U e hd hs μ x r)
      {A z} (rate : Rate U x.shape A z) {b} :
    Pass ((W.grove S s τ).purse x) U A z b →
    Pass (hike r) U A z (fun i => μ.sp (b i))

end Pallas
end OAI.NumberTheory.Langlands.ArithmeticShtukas
