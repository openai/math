module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.BettiTransport

/-!
# Vertical monodromy in the Betti realization

Conventions follow the release, especially PeriodBounds.MarkedSystems.Polarizations.BettiTransport
and PeriodBounds.MarkedSystems.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

section Loop

/-- Path vertical for a given map. -/
def FixedBase {X Y : Type*} [TopologicalSpace X] (f : X → Y)
    {x y : X} (p : Path x y) : Prop :=
  ∀ i, f (p i) = f x

/-- Exactness at the middle fundamental group, at each point. -/
def LoopExact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) : Prop :=
  ∀ (x : X) (p : Path x x),
    (p.map f.continuous).Homotopic (.refl _) → ∃ q, p.Homotopic q ∧ FixedBase f q

end Loop

variable {T H : Hall} {n : Type} [DecidableEq n] [Fintype n]

/-- Complex transport along a loop. -/
def loopMatrix (V : ArithmeticSystem 2 T n) (x : T.Mark) (p : Path (T.loc x) (T.loc x)) : Matrix n n ℂ :=
  (V.betti x x (.mk p)).val.map (algebraMap ℚ ℂ)

/-- Matrices around vertical loops span. -/
def FullVerticalSpan (f : Hom T H) (V : ArithmeticSystem 2 T n) : Prop :=
  ∀ x, Submodule.span ℂ (loopMatrix V x '' {p | FixedBase f.pt p}) = ⊤

/-- No vertical invariant vectors. -/
def NoVerticalInvariants (f : Hom T H) (V : ArithmeticSystem 2 T n) : Prop :=
  ∀ x v, (∀ p, FixedBase f.pt p → loopMatrix V x p *ᵥ v = v) → v = 0
