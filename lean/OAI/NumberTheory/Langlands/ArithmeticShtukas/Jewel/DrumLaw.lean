module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stroke

/-!
# Through the vertical campaign

Criterion: `Gala`. `Pulse` holds propagation tools
for the Wax application. Main outputs `.quiet`, `.badge`.
The latter on receipt of a loss pledge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Drum

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Emission Supply PIT
open Tempest VHS Caravel
open _root_.CategoryTheory Filter _root_.Topology
open scoped Ac

section
open Diagonal

/-- Sampling of the fee through swell rows. -/
def Samples {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    [Wires.ExtensionKit.{0, 0}] {σ : SpoolData K} {S : Store.{0}}
    {s : Diagonal.Stage σ S} [QLinear s.D.C]
    {y : Yard s} {q : Quay y} (t : Typhoon q)
    (u : q.Fee) (v : (t.outer.pier t.swift).Rate) : Prop :=
  let d := bareDepot K y.p.c
  let R := d.crowd t.outer.years q.swell y.p.F t.swift
  ∃ r : R.book.C.Obj → ℝ,
    IsCharge (C := R.book.C.triCat) r ∧
    (∀ X : R.bup.pre.Obj,
      Tendsto (fun b : q.Rows => u (t.d b.2) (X.1 b)) q.rows.f (𝓝 (r (R.bup.ob X)))) ∧
    ∀ X, r ((d.scan t.outer.years q.swell y.p.F t.swift).obj X) = v X

end

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend]
    [VelocityKit.{0}] [Reamp.{0}]
    {g : Config F} {W : Hanger g} {S : Finset Nat.Primes}
    {h : Stage g.d.N} {hs : h.size < g.d.N}
    {c : Cumulus W S h hs}

variable (d : Drum c)

abbrev depot (_d : Drum c) := bareDepot W.bg.N.op .direct
abbrev Cone (_d : Drum c) := ℂ →L[ℝ] ℝ

/-- A property invariant under rising to a bigger deck. -/
def Keeps (L : Lock d.yard)
    (P : Deck L.U → (m : L.Officers) → (L.pier m).Rate → Prop) : Prop :=
  ∀ ⦃e m e' n⦄, Rise d.b d.G e m e' n →
    ∀ u v, (L.pier m).Valid u → (L.pier n).Valid v →
    (∀ X, v ((d.depot.incl L.U L.years d.face m n).obj X) = u X) →
    (P e m u ↔ P e' n v)

/-- Tools for propagation in the Wax argument. -/
structure Pulse : Prop where
  /-- Spread fees are charges along a vertical trajectory. -/
  valid {L : Lock d.yard} (f : d.Cone) {i : Node d.G L.U}
    (hi : Stem d.b d.G i) :
    (L.pier i.data).Valid (d.fee f L.w i)
  /-- Rise invariance generates calendar invariance. -/
  mirror {L : Lock d.yard} (f : d.Cone)
    {P} (keeps : d.Keeps L P)
    {i j : Node d.G L.U} (hi : Stem d.b d.G i) (hj : Stem d.b d.G j)
    (le : i.tempo ≤ j.tempo) :
    P (d.deck i) i.data (d.fee f L.w i) ↔ P (d.deck j) j.data (d.fee f L.w j)
  scan {I : Type} {U : UFrame I} (f : d.Cone) {i : Node d.G U} (hi : Stem d.b d.G i)
    (t : Typhoon (d.quay i)) :
    Samples t (d.income f i) (d.fee f t.outer.w (d.swift i))
  cohort (r : Regatta) (hr : r.Brisk) {i : Node d.G r.y} (hi : Stem d.b d.G i) :
    (d.chart r i).Cohort (d.helm r)
  live (r : Regatta) {i : Node d.G r.y} {a} (ha : d.Flies r i a) :
    (d.chart r i).Live a

variable {I : Type} {U : UFrame I}

/-- Placement licence. -/
def Cabinet (i : Node d.G U) : Prop :=
  ∃ k, ∀ w (a : Pilot ((d.quay i).captain w)), a.v.width = d.ζ →
    ((d.quay i).pier w).price.Ioc (-(1/8)) (1/8) (a.seat (tUnit _)) ∧
    ((d.quay i).pier w).price.mass (a.seat (tUnit _)) ≤ k

/-- Era campaign conclusions. -/
structure Gala : Prop extends d.Pulse where
  quiet {I : Type} {U : UFrame I} {i : Node d.G U} : Stem d.b d.G i → d.Quiet i
  badge {I : Type} {U : UFrame I} {i : Node d.G U} :
    Stem d.b d.G i → d.Cabinet i →
      ∀ (A : (d.quay i).Test), d.Pledge i A →
        ∀ f, (d.quay i).Badge (d.income f i) A

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Drum

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Tempest

class DrumLaw : Prop where
  gala {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend]
    [VelocityKit.{0}] [Reamp.{0}]
    {g : Config F} {W : Hanger g} {S : Finset Nat.Primes}
    {h : Stage g.d.N} {hs : h.size < g.d.N}
    {c : Cumulus W S h hs}
    {d : Drum c} : d.Offer → d.Gala

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
