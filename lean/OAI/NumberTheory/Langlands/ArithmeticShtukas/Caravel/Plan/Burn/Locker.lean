module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Combe
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Burn
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Ports

/-! # Setting aside the reserve after the burn -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel

open _root_.CategoryTheory


open LatticeModifications Emission Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}]

open Filter Topology Confluence Bench
open scoped Ac

variable {x : Plan s} {q : Budget} {j : x.Battery} {P B : x.Cargo}

namespace Plan

namespace Burn
variable (c : Burn q j P B)

abbrev row (i : x.tide.Rows) :=
  c.spark ⟨i.1, i.2.1⟩ i.2.2.1

abbrev atLate (k : x.tide.Late) :=
  c.row (x.tide.fold k).1

abbrev portLine : P.Line B :=
  fun k => (c.atLate k).liveL

abbrev starboard (w : j.Lights) : P.Line B :=
  fun k => (c.atLate k).liveR (w k)

structure Locker where
  pocket (i : x.tide.Rows) : Combe (c.row i)

theorem locker (h : s.D.S.Bank (berth s x.seed)) : Nonempty c.Locker :=
  ⟨⟨fun i => (combe (c.row i) h).some⟩⟩

namespace Locker
variable {c} (l : c.Locker)

abbrev post (k : x.tide.Late) :=
  l.pocket (x.tide.fold k).1

abbrev area : Thread.Coast x.late.waters := fun k => (l.post k).shore

theorem reserve : Reserve x.late x.tide.late l.area :=
  ⟨.of_forall (fun k => (l.post k).le),
    .of_forall (fun k => (l.post k).bank),
    .of_forall (fun k => (l.post k).gap)⟩

def Loaded (w : j.Lights) : Prop :=
  ∀ k, (w k).Held (l.post k).shore

theorem port : Thread.Supported l.area c.portLine :=
  Eventually.of_forall fun k => (l.post k).heldL

theorem starboard {w : j.Lights} (h : l.Loaded w) :
    Thread.Supported l.area (c.starboard w) :=
  Eventually.of_forall fun k => (l.post k).heldR (h k)

end Locker
end Burn
end Plan
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel
