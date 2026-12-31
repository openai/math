module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ShrinkLaw

/-!
# Resizing a station (shrinking)
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Supply PIT Emission _root_.CategoryTheory Reservoir

abbrev Cinch {ι : Type} (A : ι → Cloud) [∀ i, QLinear (A i).C] [Wires.ExtensionKit.{0,0}] :=
  ∀ i, Galley.Layout (A i).bench.S

abbrev Tuck {ι : Type} (A : ι → Cloud) [∀ i, QLinear (A i).C] [Wires.ExtensionKit.{0,0}] :=
  ∀ i, (A i).bench.S.Move

namespace Auric

variable {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι} {A : ι → Cloud}
    {U : UFrame ι} [∀ i, QLinear (A i).C] [Wires.ExtensionKit.{0,0}]
variable (x : Auric K S A U) (a : Cinch A) (ν : Tuck A)

/-- Resize. -/
abbrev cinch : Auric K S A U := { x with
  x := { x.x with
    rolesSeed i := (a i).rolesSeed
    rolesTest i := (a i).rolesTest
    regionSeed i := (a i).regionSeed
    regionTest i := (a i).regionTest } }

/-- Current layout. -/
abbrev now : Cinch A := fun i =>
  ⟨x.x.rolesSeed i, x.x.rolesTest i, x.x.regionSeed i, x.x.regionTest i⟩

/-- Shrinking configuration. -/
structure Slots : Prop where
  valid : ∀ᶠ i in U.f, (a i).Valid
  smaller (w) : (x.x.years w).Shrinkage U a x.now
  fits (w) : (x.x.years w).FitsBack U a x.now ν

variable {x a ν}

lemma Bright.cinch (h : x.Bright) (v : ∀ᶠ i in U.f, (a i).Valid) :
    (x.cinch a).Bright := by
  obtain ⟨⟨p, s, b⟩, pos⟩ := h
  refine ⟨⟨p, s, fun w => ?_⟩, pos⟩
  obtain ⟨d, bw⟩ := b w
  exact ⟨d, bw.resize a v⟩

lemma Slots.shrinks (u : x.Slots a ν) (h : x.Bright) :
    ∃ p : x.x.Helms, ∃ s, ∀ w, (x.x.years w).Shrinks U a x.now p s x.F x.m ν := by
  obtain ⟨p, s, b⟩ := h.ship
  refine ⟨p, s, fun w => ?_⟩
  obtain ⟨_, bw⟩ := b w
  exact ⟨u.smaller w, (bw.resize a u.valid).grown, bw.grown, u.fits w⟩

variable (x a ν) [Serre.Available.{0}]

abbrev enlarge (w : Width) : ((x.cinch a).port w).C ⟶ (x.port w).C :=
  (x.x.years w).enlarge U a x.now .direct x.F x.m

abbrev shrink (w : Width) : (x.port w).C ⟶ ((x.cinch a).port w).C :=
  (x.x.years w).shrink U a x.now .direct x.F x.m ν
