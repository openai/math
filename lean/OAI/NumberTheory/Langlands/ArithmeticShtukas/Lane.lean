module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Exposure
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Placed

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WorldCore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.Rig
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch

/-!
# Horizontal lane

Ingredients here are per year, before Era weather.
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

variable (S s) in
/-- Locked G wire system. -/
abbrev Pallas.parquet := (W.T.levelLock S).prod s.Axis

namespace Hall

variable {T : WireSys W.bg.N}
    (e : Excursion g W.T.K s I) (hd : e.d.p ∉ g.S₀) (hs : e.d.p ∉ S)
    (μ : (W.parquet S s).Spec T)
    (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
    (r : Mission.Run (fun _ : I => T) (W.o e.d hd) (W.scope e.d hd)
      (fun _ => g.slot (W.scope e.d hd)))

structure Lane : Prop where
  eligible : e.Eligible S U x
  good : ∀ᶠ i in U.f, (r i).Valid ∧ ∃ θ, ∃ tag : (r i).I → _,
    (W.mic e.d hd S hs).r.Placed μ (e.curr i) (r i).U (r i).crossing θ ∧
    (∀ d : ℝ, ∀ᶠ j in (r i).U.f, TagSynch d (tag j) (g.lids e.d.p)) ∧
    ∀ᶠ j in (r i).U.f,
      (r i).terrain j = g.plain (W.scope e.d hd) (tag j) ((e.hues x).colors i) ∧
      (e.rig (W.scope e.d hd) 1).Contact (g.stageMaple s) i false (θ j) (tag j)

end Hall
end OAI.NumberTheory.Langlands.ArithmeticShtukas
