module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Plan
public import OAI.NumberTheory.Langlands.Lee

/-! # The locks: years with duration, repeated V rep, Moon action -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory LatticeModifications Emission Supply Diagonal Caravel PIT Filter Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]

/-- Permanent V kit. -/
structure Yard (s : Stage σ S) [QLinear s.D.C] where
  g : Script
  seed : S.Region
  V : Duration → Vessel s g
  p : Course

abbrev Yard.region (y : Yard s) : s.D.S.Region := s.U.cls (fun _ => y.seed)

/-- A V epoch. -/
structure Lock (y : Yard s) where
  I : Type
  U : UFrame I
  w : I → Duration

variable {y : Yard s}

namespace Lock
variable (L : Lock y)

abbrev town : Theme L.I := fun _ => y.g
abbrev Officers := L.town.Records
abbrev years : Years K L.town := fun i => (y.V (L.w i)).year y.seed (L.w i)
abbrev pier (m : L.Officers) : Pier K L.town := y.p.pier L.years L.U m
abbrev Wire := thread L.U L.years.waters
abbrev Line (X Y : L.Wire) := (Thread.raft L.U L.years.waters L.years.portside).edge X Y
abbrev hilum (P : K) : L.Wire :=
  ⟨fun _ => wires s P, s.D.W.rank (s.root P), .of_forall fun _ => le_rfl⟩
end Lock

/-- The chosen skiff. -/
structure Pilot {L : Lock y} (m : L.Officers) where
  v : Skiff L.I Idle
  live : (L.pier m).Live v

variable {L : Lock y} {m : L.Officers} (c : Pilot m)

abbrev Pilot.seat (X : L.Wire) : (L.pier m).C.Obj := c.live.obj X
abbrev Pilot.drive {X Y : L.Wire} (f : L.Line X Y) : c.seat X ⟶ c.seat Y :=
  c.live.run.map f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
