module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Stage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Amber
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Brunch

/-!
# Sunday in a D year
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)

open Supply
variable [VelocityKit.{0}]
open Lander Costume
variable [QLinear B.N] {g : Foundry B S} (s : g.Shop) {H : Fleet B.rates p}
variable {I : Type} (U : UFrame I) (f : Face) (x : I → Host l y)


/-- Schedules of a D era. -/
abbrev agendaRates : I → Schedule S.clock := fun i => (x i).1.base.sched

/-- A fixed plan for a year-side end excursion.
One end per year; no upper-height coherence is required. -/
structure FairEnd (z : Vesper.Ends (Host.env x)) (v : I → Venue l y) : Prop where
  balmy : Host.Balmy U f x (Terrain.Fits f)
  stays : Vesper.Stays U f (Host.env x) z v
  season : Terrain.Season U f (Vesper.floors (Host.env x) v)

def Sunshine (d : Deck U) : Prop :=
  ∃ z v, FairEnd U f x z v ∧
    ∀ a ∈ d, ∀ᶠ i in U.f, FairEnd (a.tempo.regime.lo.inn i) f x z v

/-- Ambient inputs for years at any deck. -/
structure DayRights (l : S.Scope p) (y : ℕ → S.QuakeShape) (H : Fleet B.rates p) : Prop where
  mood : m.Warranty s l H
  house : mood.plate.House (B.fuel S)
  cafe : mood.plate.Cafe (B.fuel S)
  general : mood.plate.win.General
  pos : 0 < S.clock.totalDim
  amber : t.Amber l y

structure Sunday (d : Deck U) (w : I → ℝ) : Prop where
  ready (i) : (t.castYear s x i).Ready
  fueled : (t.patch x).Fueled U (B.fuel S) (agendaRates x)
  can : Agenda.Can (t.patch x).agenda d

  lights : Lights (B.fuel S) (t.castYear s x) (t.winViews s x w) d (t.patch x)
  sunlit : Sunlit (B.fuel S) (t.castYear s x) (t.winViews s x w) d (t.patch x) (agendaRates x)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open LatticeModifications LatticeModifications.Place Display Supply Timbral Filter

class SundayKit : Prop where
  holiday [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
    [GenericKit.{0}] [VelocityKit.{0}]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {B : Backdrop} [QLinear B.N] {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {m : Actual B p} {t : Timbral m} {g : Foundry B S} {s : g.Shop} {H : Fleet B.rates p}
    {I : Type} {U : UFrame I} {f : Face} {x : I → Host l y} {d : Deck U} {w : I → ℝ} :
    t.DayRights s l y H → Sunshine U f x d → f.slots.card ≤ 1 → d.Under f →
    (∀ᶠ i in U.f, 1 ≤ w i) → t.Sunday s U x d w

end OAI.NumberTheory.Langlands.ArithmeticShtukas

