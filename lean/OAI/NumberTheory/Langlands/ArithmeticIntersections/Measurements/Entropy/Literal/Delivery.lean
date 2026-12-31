module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Certified
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Budget

/-!
# K packet delivery

We can deliver K packets for ticket specifications.
Even with a balance guarantee: a projected lane has a cold
forward-copy bound at most the port energy divided by number of lanes.
In actual transactions we don't need that guarantee (nor ask it
of purchased packets).

Use them to build portfolios one recipe at a time. We mix different
order-resolution plates in an auxiliary state: at cross-sample (i,j,g)
use a resolution determined by g. This is only to avoid tracking
many simultaneous spectral invariants through ordinary sector algebra.
Actual K packets and recipes have all the required spectral properties
at every resolution.

This module gives the auxiliary delivery ABI: how a finished portfolio
commands actual K packets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Literal

variable {lens : Unit} [Observer lens]

open Thin Desk Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

/-- Ticket specification. -/
structure Lot where
  o : Pole
  energy : ℝ
  C : Cone
  X : Type
  allowed : Set (Set X)
  P : Palette
  Test : Type
  code : Test → X → 𝓞 P.F
  a : Test → ℝ
  b : Test → ℝ
  m : Test → ℕ

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L] [Nonempty L]

structure Lot.Marks (t : Lot) (s : Raster V L) (y : L → t.X) : Prop where
  valid : Set.range y ∈ t.allowed
  typed (w : View V) : w.Typed s t.o t.C (info y)
  tag (w : View V) (i : t.Test) :
    w.Tag s t.P t.o (t.a i) (t.b i) (t.m i) (t.code i ∘ y)

def Lot.actor (t : Lot) (b : Clock) (y : L → t.X) : Actor L :=
  ⟨⟨b,t.o⟩,info y,t.energy⟩

/-- One-lane copy cost upper bound (we use all d ≥ 0). -/
def Bundle.CopyBound (u : Bundle V) (x : Code u.file.L) (o : Pole) (e : ℝ) :=
  ∀ {ρ}, u.file.A.Realizes ρ → ∀ {d : ℝ}, 0 ≤ d → ∀ {z : ℝ}, d*e < z →
    ∀ᶠ σ in through,
      (u.file.pad ρ σ ⊔ axis x (u.port.y (σ ∘ ρ) + d*o.sign)).rate -
        (u.file.pad ρ σ).rate < z

/-- A packet filling a ticket. -/
structure Fill (P : File V → Prop) (rigid : Bool) (t : Lot) where
  n : ℕ
  u : Bundle V
  lane : Fin n → u.file.L → t.X
  pos : 0 < n
  legal : Generated P u.file
  ready : u.Ready rigid t.o (n * t.energy)
  joint : u.port.code = ⨆ i, info (lane i)
  marks : ∀ ρ, u.file.A.Realizes ρ → ∀ i, t.Marks (u.page ρ) (lane i)
  share (i) : u.CopyBound (info (lane i)) t.o t.energy

/-- Ghost-mix of raster states. -/
def mix (s : ℕ → Raster V L) : Raster V L :=
  fun σ p i => s i.2.2 σ p i


variable {I : Type} [Fintype I] {u : I → Bundle V}

namespace Step

/-- Recipe armed for promotion of a family of tickets.
In addition to the marking and live-drift conditions on
the mixed raster, the last tick is available for promotion. -/
structure Armed {J : Type} [Fintype J] (s : Step u) (t : J → Lot) (k : ℝ) where
  slot : s.tail.C → ℕ
  last : s.tail.C
  ρ : ℕ → s.frame.C → ℕ
  real (g) : s.frame.Realizes (ρ g)
  extra (g c) : ρ g (s.extra c) = slot c
  upper (g c) : ρ g c ≤ slot last
  complete (r) : s.frame.Realizes r →
    ∃ g, ∀ i j, ρ g i < ρ g j ↔ r i < r j
  A : Stack V s.L
  cover : plate A = mix (fun g => s.file.pad (ρ g))
  badge : ∃ d H, s.file.cap ≤ H ∧ Badge A d H k
  d : J → Dial s.tail.C
  y : ∀ j, s.L → (t j).X
  ok (j) : info (y j) ≤ ⨆ i, (u i).port.code.pull (s.pr i)
  marks (j) : (t j).Marks (focus A (Dial.clock slot (d j))) (y j)
  C : Stack V s.L
  motions :
    let R := roll fun j => (t j).actor (Dial.clock slot (d j)) (y j)
    Live C A R ∧ Dry C R (slot last)

end Step

/-- Delivery condition for using K heights in our packet model. -/
structure Delivers (P : File V → Prop) (rigid : Bool) (h : Bundle V → ℝ) : Prop where
  hatch {L : Type} [Finite L] [Nonempty L] (t : Lot) {y : L → t.X} {s : ℕ → Raster V L}
    (fin : (Set.range s).Finite)
    (m : ∀ g, t.Marks (s g) y) : t.Marks (mix s) y
  pay {I : Type} [Fintype I] {u : I → Bundle V} (s : Step u)
    (legal : ∀ i, Generated P (u i).file)
    {J : Type} [Fintype J] (t : J → Lot) {k} (armed : s.Armed t k)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a : ∀ j, Fill P rigid (t j),
      ∑ j, h (a j).u / (a j).n ≤ k + (∑ i, (h (u i) - (u i).file.phi)) + ε

/-- Feeding a ready packet into a portfolio,
allowing to split its lanes if balanced. -/
def AdmitsBundles (P : File V → Prop) (rigid : Bool) : Prop :=
  ∀ u : Bundle V, Generated P u.file →
    ∀ o e, u.Ready rigid o e →
    ∀ (ρ : ℕ → u.file.A.C → ℕ), (∀ g, u.file.A.Realizes (ρ g)) →
    (Set.range ρ).Finite →
    ∀ k, u.file.phi < k →
    ∃ A : Stack V u.file.L,
      plate A = mix (fun g => u.page (ρ g)) ∧
      (∃ d, Badge A d u.file.cap k) ∧
      Ready A {⟨⟨0,o⟩,u.port.code,e⟩} ∧
      ∀ (n : ℕ) (x : Fin n → Code u.file.L) (f : ℝ),
        u.port.code = ⨆ i, x i →
        (∀ i, u.CopyBound (x i) o f) → e = n*f →
        Ready A (roll fun i => ⟨⟨0,o⟩,x i,f⟩)

/-- Tag/type stability conclusion used here. -/
def Reflects (V : Venue) : Prop :=
  ∀ {a b : Bundle V} {r n}, a.Registers r n →
    ∀ f, Function.Surjective f → a.Shadow b f →
      a.port.code.pull f = b.port.code → b.Registers r n

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
