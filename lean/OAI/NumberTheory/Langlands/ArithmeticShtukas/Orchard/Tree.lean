module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Port
public import OAI.NumberTheory.Langlands.LatticeModifications.Quote
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bureau
public import OAI.NumberTheory.Langlands.LatticeModifications.Regulator

/-!
# Regular horizontal agenda

At a visit, require winning the actual terrain test on the literal
specialization of the cut. Conjoin tests over the visits. Combined
with a common scale prescription, this gives a bureau.

We only use invariant specialization data from good donors. No
width, epoch or terrain crossing data needed to define the recipe.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Orchard

variable [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {W : WireSys B.N}

open Tender

variable (g K) in
abbrev Index := {d : Donor K // d.p ∉ g.S₀}

variable (g K B W) in
/-- Actual territories with regular specialization. -/
structure Tree where
  o : Index g K → Outpost B
  scope (d) : g.setup.Scope (o d).p
  turn (d) : W.Emb (o d).sys

namespace Tree

variable (t : Tree g K B W)

/-- Compatibility with geography. -/
structure Located : Prop where
  prime (d) : (t.o d).p = d.1.p
  theta (d) : (t.scope d).theta = g.frob d.1.F

/-- Pull actual tests back to regular cuts. -/
def check (d : Index g K) {y} (T : Terrain (t.scope d) y) :
    Quote g.setup W :=
  fun A n m => Terrain.tender (t.o d) T A n (t.turn d m)

/-- Quote at a visit. Ignore visits at bad donors. -/
def assay (v : Visit g K) (X : Col → g.clock.Color) :
    Quote g.setup W :=
  fun A n m => ∀ (h : v.d.p ∉ g.S₀),
    t.check ⟨v.d, h⟩ (g.bankVisit _ v X) A n m

/-- Quote at one year. -/
def harvest (a : Acre g K) (X : Col → g.clock.Color) :
    Quote g.setup W :=
  fun A n m => ∀ v ∈ a.visits, t.assay v X A n m

abbrev purse (c : County g K I) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) :
    Purse g.setup (fun _ : I => W) :=
  fun i => t.harvest (c.acre i) (x.colors i)

abbrev sched (a : Acre g K) (X : Col → g.clock.Color) :
    Schedule g.clock := ⟨fun _ => false, X, fun _ => a.r, 0⟩

/-- Regular horizontal recipe. -/
def bureau (q : Fuel) : Bureau g (Acre g K) (B.script g.setup W) where
  request a _ X :=
    ⟨agenda (t.harvest a X), q.regulator (sched a X)⟩

variable {c : County g K I}

/-- The actual test pulled back at one port. -/
abbrev port (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) (w : c.Port) (h : w.d.p ∉ g.S₀) :
    Purse g.setup (fun _ : I => W) :=
  fun i => t.check ⟨w.d, h⟩ (w.terrains _ x i)

/-- Pass actual tests at all ports. -/
def Wins (U : UFrame I) (c : County g K I) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I)
    (A : Badges) (z) (m : Bid g.setup (fun _ : I => W) (lot A z)) :=
  ∀ (w : c.Port) (h), Pass (t.port x w h) U A z m

/-- Single-slot solvability. -/
def Fertile (U : UFrame I) (c : County g K I) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) :=
  ∀ A z, Rate U x.shape A z → ∃ m, t.Wins U c x A z m

end Tree
end Orchard
end OAI.NumberTheory.Langlands.ArithmeticShtukas
