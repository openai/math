module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Bow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Workspace
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeCore

/-!
# Bare slot room for the pinning comparison

A room packages years and mode-free syntax for a scene at any face
and layout. No sampler, arithmetic appointment, price choice or
coloring yet.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}

structure Room (K : Ac.{0}) [Tensor K] (r : S.Routes) where
  I : Type
  U : UFrame I
  T : Theme I
  br : Brine K S U
  port : Port br T
  recd : T.Records
  btn : (port.years (big r)).Buttons

namespace Room

variable (a : Room K r)

abbrev bow := a.port.bow a.recd

abbrev years := a.port.years

/-- Mother years in the regular layout. -/
abbrev raw := a.years (big r)

abbrev street : a.raw.Streets := fun _ => r
abbrev plan (L : Layout S) : a.raw.Layouts := fun _ => L

end Room

/-- Locked year specialization (plain to pin). -/
structure Link (a o : Room K r) where
  b : a.U.Branch o.U
  k : Shift a.raw b o.raw

namespace Link

variable {a o : Room K r} (e : Link a o)

abbrev shift (L) : Shift (a.years L) e.b (o.years L) :=
  e.k.resize (a.plan L) (o.plan L)

abbrev scope : Scope a.bow.rod e.b o.bow.rod :=
  e.k.calendar.scope a.recd o.recd

end Link

/-- Layouts selected for comparisons share seed lanes across the shift. -/
structure Allowed (r : S.Routes) (L : Layout S) : Prop where
  valid : L.Valid
  seedLane : ∃ l, Set.Infinite l ∧ L.regionSeed = r.place l

omit [Serre.Available]
lemma allow_big : Allowed r (big r) := ⟨big_valid r, _, Lane.seed_infinite, rfl⟩
lemma allow_small : Allowed r (small r) := ⟨small_valid r, _, Lane.seed_infinite, rfl⟩
lemma allow_cache : Allowed r (cache r) := ⟨cache_valid r, _, Lane.cacheSeed_infinite, rfl⟩
lemma allow_joint : Allowed r (joint r) := ⟨joint_valid r, _, Lane.gap_infinite, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
