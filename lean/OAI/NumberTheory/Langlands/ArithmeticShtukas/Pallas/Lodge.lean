module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lane
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.Skyline
public import OAI.NumberTheory.Langlands.LatticeModifications.Camp

/-!
# Lodging at straight lanes

A common lobby even across all donors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections

open LatticeModifications _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {S : Finset Nat.Primes} {s : Stage g.d.N}
    {I : Type} (W : Pallas g) (U : UFrame I)

namespace Pallas

open Hall

section
variable {T : WireSys W.bg.N}
    (e : Excursion g W.T.K s I) (hd : e.d.p ∉ g.S₀) (hs : e.d.p ∉ S)
    (μ : (W.parquet S s).Spec T)
    (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
    (r : Mission.Run (fun _ : I => T) (W.o e.d hd) (W.scope e.d hd)
      (fun _ => g.slot (W.scope e.d hd)))

abbrev lookout (w : I → s.Packet → Idele g.E) :
    Camp g.setup (B := W.bg) (fun _ : I => T) s.Packet where
  o := W.o _ hd
  l := W.scope _ hd
  rig := e.rig _ w
  ready := g.slotNest_ready _
  run := r
  limit := e.skyline _ x U

end

variable [VelocityKit.{0}]

structure Stroll : Prop where
  shares (S : Finset Nat.Primes) (hS : g.S₀ ⊆ S) (s : Stage g.d.N)
      {I : Type} (U : UFrame I)
      (d : Donor W.T.K) (hd : d.p ∉ g.S₀) (hs : d.p ∉ S)
      (d' : Donor W.T.K) (hd' : d'.p ∉ g.S₀) (hs' : d'.p ∉ S) :
    (g.stageMaple s).Shares S U.f
      ((Excursion.straight g s I d).rig (W.scope d hd) 1)
      ((Excursion.straight g s I d').rig (W.scope d' hd') 1)
  lodge (S : Finset Nat.Primes) (hS : g.S₀ ⊆ S) (s : Stage g.d.N)
      {I : Type} (U : UFrame I) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) (hx : g.Variegated s U x) :
    ∃ L : I → Lobby g.setup W.bg (W.parquet S s) x.shape W.f.tuner,
    ∀ (d : Donor W.T.K) (hd : d.p ∉ g.S₀) (hs : d.p ∉ S) (r),
      Lane W U (Excursion.straight g s I d) hd hs (.id (W.parquet S s)) x r →
      (W.lookout U (Excursion.straight g s I d) hd x r 1).Pitch W.good U x.shape
        S (g.stageMaple s) L

end Pallas
end OAI.NumberTheory.Langlands.ArithmeticShtukas
