module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Venue

/-!
# Derby: plain and pin dock
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG

open LatticeModifications Supply Galley

abbrev Zone (F : Face) := { z : ↑F → ℂ // ∀ i, 1 ≤ (z i).im }

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Bow x} {w : Bow y}
  {F : Face} {L : Layout S}

/-- One slot: a pair of docks (plain, pin) on the same permissions.
An enhanced horizontal arrow is part of the data. -/
structure Derby (z : Bow x) (w : Bow y) (F : Face) (L : Layout S) where
  a : Dock z F L
  o : Dock w F L
  η : Enh a.D o.D

namespace Derby

variable (d : Derby z w F L)

abbrev pier : Hall.Pier := ⟨d.a.D, d.o.D, d.η⟩

end Derby

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
