module

public import OAI.NumberTheory.Langlands.BlochKato.SR.SRPorts
public import OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum
public import OAI.Probability.Langlands.Cov.Hot
public import OAI.NumberTheory.Langlands.UltraRealization.Recovery
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Layers, pulses and books

Paper 9 SR (§32). A layer records recovery of deck data by stages.
Here we specify just a few observables at a stage (a `Device`).
Later the stages used will have to be equipped with Legendre calculus
and HS energy.

`Pane`: a way of specifying local laws. Instead of the countable-test
joint limits in SR, one can use ultrafilters on the disjoint union
of phase spaces.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter _root_.MeasureTheory
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Eventually above every strict lower bound (`liminf` bound). -/
def Lower {A : Type*} (l : Filter A) (f : A → ℝ) (x : ℝ) : Prop :=
  ∀ a : ℝ, a < x → ∀ᶠ i in l, a ≤ f i

/-- Observables at a stage. -/
structure Device (R : Spectrum ι) where
  X : Type
  [metric : PseudoMetricSpace X]
  [cat : CAT0 X]
  [complete : CompleteSpace X]
  d : DegreePair X
  /-- Conversion. Multiply distances by this; multiply degrees by its square.
  The remaining fields are in the new units. -/
  scale : ℝ
  scale_pos : 0 < scale
  /-- Intercept *before* a thermal edit. -/
  χ : ℝ
  /-- Phase space (`μ` need only be finite on a pitch band). -/
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  label : Ω → R.Time
  /-- Local solar distance at age `f`, divided by `f`. -/
  solar : Age R.G → X → X → Ω → ℝ

  /-- An available thermal edit on `g`:
  * `N` target squared norm divided by g² on g>0; uniform error ≤ ε.
  * `χ'` lower bound on the edited intercept.
  * `b x y` local J, **at y minus at x**, divided by g, on g>0.

  No conditions on this predicate here. -/
  Hot (g : Age R.G) (N : R.Time → ℝ) (ε χ' : ℝ) (b : X → X → Ω → ℝ) : Prop

attribute [instance] Device.metric Device.cat Device.complete Device.meas

/-- Layer of stages providing the degrees of a deck.
CI on `U` and recovery conditions will be specified later. -/
structure Layer (R : Spectrum ι) (D : Deck) where
  I : Type
  U : UFrame I
  s : I → Device R
  rep : ∀ i, D.X → (s i).X

namespace Layer

variable {R : Spectrum ι} {D : Deck} (L : Layer R D)

/-- A place over an age tile. -/
structure Spot (f : Age R.G) where
  U : UFrame (Σ i, (L.s i).Ω)
  z : R.Time
  pos : 0 < f z
  tendsto : Tendsto (fun i ↦ (L.s i.1).label i.2) U.f (𝓝 z)
  /-- Respects a.e., and respects the outer ultrafilter. -/
  lift (p : ∀ i, (L.s i).Ω → Prop) :
    (∀ᶠ i in L.U.f, ∀ᵐ r ∂(L.s i).μ, p i r) →
    ∀ᶠ i in U.f, p i.1 i.2

/-- A conservative family of places. -/
structure Pane (f : Age R.G) where
  sees : L.Spot f → Prop
  /-- To get an asymptotic lower bound on an integral, we can test
  the integrand locally. Here only required for O(f) integrands. -/
  detect (g : ∀ i, (L.s i).Ω → ℝ) (C : ℝ) :
    (∀ᶠ i in L.U.f, Integrable (g i) (L.s i).μ ∧
      ∀ᵐ r ∂(L.s i).μ, |g i r| ≤ C * f ((L.s i).label r)) →
    (∀ spot, sees spot → Lower spot.U.f (fun i ↦ g i.1 i.2) 0) →
    Lower L.U.f (fun i ↦ ∫ r, g i r ∂(L.s i).μ) 0

variable {L} {f : Age R.G}

/-- Thermal availability on (typically) a scalar multiple g of f;
also a local law for J increments.
`test z x y t` says at label z to demand a lower bound t on
the (normalized) J increment from x to y. -/
def Pane.Hot (P : L.Pane f) (g : Age R.G) (N : R.Time → ℝ) (reserve : ℝ)
    (test : R.Time → D.X → D.X → ℝ → Prop) : Prop :=
  ∃ (ε χ : L.I → ℝ) (b : ∀ i, (L.s i).X → (L.s i).X → (L.s i).Ω → ℝ),
    (∀ᶠ i in L.U.f, (L.s i).Hot g N (ε i) (χ i) (b i)) ∧
    Tendsto ε L.U.f (𝓝 0) ∧ Lower L.U.f χ reserve ∧
    ∀ spot, P.sees spot → ∀ x y t, test spot.z x y t →
      Lower spot.U.f (fun i ↦ b i.1 (L.rep i.1 x) (L.rep i.1 y) i.2) t

/-- Local solar distance preserves a pair. -/
def Pane.Preserves (P : L.Pane f) (g : Age R.G) (x y : D.X) : Prop :=
  ∀ spot, P.sees spot →
    Tendsto
      (fun i ↦ (L.s i.1).solar g (L.rep i.1 x) (L.rep i.1 y) i.2)
      spot.U.f (𝓝 (dist x y))

end Layer
end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Pulses

Interface: thermal availability and local laws for SR §42 and §45.
Uses the `Pane` formulation of local laws.

Heat along row A (surjective), or cool along column B (injective).
We ask for the J increment between opposite times on that ray.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open scoped _root_.Matrix


variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι)

/-- Heat reading. -/
def Spectrum.row (z : R.Time) : Matrix ι (FullIx ι) ℂ :=
  Matrix.fromCols (Matrix.fromCols ((Age.rt z)⁻¹ • R.U z.2) 1) 0

variable (ι) in
def secondCol : Matrix (FullIx ι) ι ℂ :=
  Matrix.fromRows (Matrix.fromRows 0 1) 0

variable (ι) in
def auxCol : Matrix (FullIx ι) ι ℂ :=
  Matrix.fromRows 0 (Matrix.fromRows 1 0)

variable (ι) in
def graphCol (minus : Bool) : Matrix (FullIx ι) (PairIx ι) ℂ :=
  Matrix.fromRows 1 (if minus then -1 else 1)

variable {R} {G : Ground}

namespace Ports

open Probability.Langlands

variable (p : Ports ι G) {L : Layer R p.D} {f : Age R.G}

/-- Pulse to heat on the f pane, with loss factor K. Thermal times constant.
The test requests the expected increments of normalized J when moving
along the heat row. -/
def HotHeat (pane : L.Pane f) (K : ℝ) : Prop :=
  ∀ c t B : ℝ, 0 < c → 0 ≤ t → (∀ z, (t • c • f).sig z ≤ B) →
  pane.Hot (c • f) (fun _ ↦ t^2) (R.cost (t • c • f) - K * B^2)
    (fun z x y a ↦ ∃ o Q,
      x = p.ins o (Cov.hot Q (R.row z) (-t))⁻¹ ∧
      y = p.ins o (Cov.hot Q (R.row z) t)⁻¹ ∧
      a = 2 * t ^ 2)

/-- Pulse to cool B (squared speed m), variable times. -/
def HotCool (pane : L.Pane f) {β : Type} [Fintype β]
    (B : Matrix (FullIx ι) β ℂ) (m : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c →
  ∀ t : R.Time → ℝ, 0 ≤ t → Continuous t →
  ∀ j : Age R.G, (∀ z, j z = t z * (c * f z)) →
  pane.Hot (c • f) (fun z ↦ m * t z ^ 2) (m * R.cost j)
    (fun z x y a ↦ ∃ o Q,
      x = p.ins o (Cov.cold Q B (-t z))⁻¹ ∧
      y = p.ins o (Cov.cold Q B (t z))⁻¹ ∧
      a = 2 * m * t z ^ 2)

/-- Pane requirements for transfer (§42). -/
structure Radiant (pane : L.Pane f) (K : ℝ) : Prop where
  heat : p.HotHeat pane K
  cool : p.HotCool pane (secondCol ι) 1
  aux : p.HotCool pane (auxCol ι) 1
  graph (minus : Bool) : p.HotCool pane (graphCol ι minus) 2
  solar (c : ℝ) : 0 < c → ∀ o P Q, pane.Preserves (c • f) (p.ins o P) (p.ins o Q)

/-- Pulses available for any narrow tile. -/
def Lit (L : Layer R p.D) (K : ℝ) : Prop :=
  ∀ f, R.Tile f → R.Narrow f → ∃ pane : L.Pane f, p.Radiant pane K

end Ports

/-- Pulses for the recurrence (§45–46). n large, δ small depending on k.
Pane asks that the J increment is as expected up to exponential error
on comparing the times `j`,`j'` and log radii `r`,`r'` on the train. -/
def Strip.Train.Lit {T : Strip} {p : Ports ι G} {n : ℝ}
    (tr : T.Train p n) (L : Layer R T.D) (k δ θ : ℝ) : Prop :=
  ∀ ξ, n ≤ ξ → ξ ≤ k * n →
  ∀ f, R.Tile f → R.PureColor f →
  (∀ z, f z ≠ 0 → |z.1.toAdd + ξ| ≤ Real.exp (-δ*n)) →
  (∀ z, Age.u z * f z ≤ θ) →
  ∃ pane : L.Pane f,
  pane.Hot ((2:ℝ) • f) (fun _ ↦ T.M) (T.M * R.cost ((2:ℝ) • f))
    (fun _ x y c ↦ ∃ (j j' : ℕ) (r r' : ℝ), (j:ℝ) ≤ n^3 ∧ (j':ℝ) ≤ n^3 ∧
      16*n ≤ r ∧ r ≤ 2*k*n ∧ 16*n ≤ r' ∧ r' ≤ 2*k*n ∧
      x = tr.a j r ∧ y = tr.a j' r' ∧
      c = T.M * (r - r') - Real.exp (-ξ - 10*n))

end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Book of experiments for the central upper bound

Geometry, recovery and pulses together. Relative to a class of
devices; later we ask for Legendre calculus, etc.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

namespace Layer
variable {D : Deck} (L : Layer R D)

/-- Rep recovers distances (rescaled units). -/
def Iso : Prop :=
  ∀ x y : D.X,
    Tendsto (fun i ↦ (L.s i).scale * dist (L.rep i x) (L.rep i y)) L.U.f (𝓝 (dist x y))

def realization (h : L.Iso) : UltraRealization L.U D.X (fun i ↦ (L.s i).X) where
  scale i := (L.s i).scale
  rep x i := L.rep i x
  pos i := (L.s i).scale_pos
  tendsto_dist := h

/-- Recovery of degree data from a class of stages. -/
structure Uses (A : Device R → Prop) : Prop where
  iso : L.Iso
  recover : ∃ ch cv,
    (L.realization iso).RecoversPair D.d (fun i ↦ (L.s i).d) ch cv
  baseline : Lower L.U.f (fun i ↦ (L.s i).χ) 0
  good (i) : A (L.s i)
  ci : L.U.CI

end Layer

variable {G : Ground}

/-- One side of a campaign needs a pair of layers, one on a strip. -/
structure Ports.Prepared (p : Ports ι G) (A : Device R → Prop) (k δ K : ℝ) : Prop where
  transfer : ∃ L : Layer R p.D, L.Uses A ∧ p.Lit L K
  recurrence : ∃ (T : Strip) (L : Layer R T.D) (θ : ℝ), L.Uses A ∧ 0 < θ ∧
    ∀ᶠ n in atTop, ∃ tr : T.Train p n, tr.Lit L k δ θ

structure Game.Campaign (g : Game ι) (A : Device R → Prop) (k δ K π : ℝ) : Prop where
  challenge : g.Challenge K π
  left : g.p.Prepared A k δ K
  right : g.q.Prepared A k δ K

/-- Book in support of the upper bound with target ρ. Asks for
arbitrarily large k, arbitrarily small δ after choosing k. -/
def Book (A : Device R → Prop) (ρ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ᶠ k : ℕ in atTop,
    ∀ ε : ℝ, 0 < ε → ∃ (δ : ℝ) (g : Game ι),
      0 < δ ∧ δ ≤ ε ∧ g.Campaign A k δ K (ρ - 1/(k:ℝ))

end OAI.NumberTheory.Langlands.BlochKato.SR
