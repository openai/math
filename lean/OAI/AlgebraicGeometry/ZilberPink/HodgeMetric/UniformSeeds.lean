module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SeedBoundary
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.AffineCharts
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Matrix
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-!
# Uniformity: conditions on seeds

Keep a BoundaryPair fixed, including the NearbyMark and a VariationBase of calibration
loops. Allow a varying PeriodVariation and BoundaryVariation, with affordability conditions.
The Betti affordability focuses on monodromy, not the polarizations.
We ask for a one-sided comparison upper bound on semialgebraic
placements, and only that at one boundary location, the limiting
period matrix doesn't totally collapse.

Credits throughout as PeriodVariation. Uses GrowthBounds prices.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}

open Geo FlagGeneration.GrowthBounds
open OAI.NumberTheory.Transcendence.Groups (FI)

/-- Semialgebraically localized markings. -/
structure Placement (H : Hall) where
  X : Type
  [coord : SACoord X]
  [top : TopologicalSpace X]
  [space : SASpace Set.univ X]
  f : X → H.Mark
  cont : Continuous f
  sa : Coefficients.SemialgebraicMark f

attribute [instance] Placement.coord Placement.top Placement.space

/-- Confined to finitely many placements. -/
def Window {H : Hall} (S : Set H.Mark) : Prop :=
  ∃ t : Finset (Placement H), ∀ y ∈ S, ∃ p ∈ t, y ∈ Set.range p.f

variable {n : ℕ → FI}
variable (V : ∀ m, PeriodVariation B (n m))

/-- One-sided bound on comparison on the smooth part. -/
def Moderate : Prop :=
  ∀ p : Placement B.U, ∃ t : GrowthTerm, ∀ m (x : p.X),
    ‖((V m).P (p.f x)).val‖ ≤
      charge B (B.open.coord (B.U.loc (p.f x))) ^ t.eval m

def ShiftPrices : Prop :=
  ∀ x y e, BoundExists fun t =>
    ∀ m, WithinBound ⟨m,.two⟩ ((V m).shift x y e).val t

def VariationBounds : Prop :=
  BoundExists fun t =>
    ∀ m, WithinBound ⟨m,.two⟩
      (Fintype.card (n m), (V m).w, (V m).pairing.L, (V m).J, (V m).ω) t

variable [Tangent.Current]
variable {b : NearbyMark B}
variable {V}

def Audited (c : ∀ m, BoundaryVariation b (V m)) : Prop :=
  ∃ (y : B.D.Mark) (t : GrowthTerm), ∀ m, Nonempty (n m) → 1 ≤ 2 ^ t.eval m * ‖((c m).P y).val‖

structure UniformPeriod (G : VariationBase B) (c : ∀ m, BoundaryVariation b (V m)) : Prop where
  good (m) : (V m).Good
  generates (m) : G.Generates (V m).toArithmeticSystem
  shift : ShiftPrices V
  prices : VariationBounds V
  upper : Moderate V
  audit : Audited c

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
