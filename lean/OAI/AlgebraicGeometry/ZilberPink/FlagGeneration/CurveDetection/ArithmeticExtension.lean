module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalMonodromy
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Matrix
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Magnitude
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-!
# Arithmetic extensions with bounds for transport

For twisted-coefficient period comparisons.
Credit as CurveDetection notes and throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Groups (FI)
open GrowthBounds

variable {T H : Hall} {n k : Type}
  [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]

/-- Block-extension form. -/
def BlockExtension (V : ArithmeticSystem 2 T n) (Y : ArithmeticSystem 2 T k) (L : ArithmeticSystem 2 T (n ⊕ k)) : Prop :=
  ∀ s t p, ∃ b, (L.tr s t p).val =
    Matrix.fromBlocks (V.tr s t p).val b 0 (Y.tr s t p).val

structure Payload (f : Pass T H) (V : ArithmeticSystem 2 T n)
    (X : ArithmeticSystem 2 H k) (L : ArithmeticSystem 2 T (n ⊕ k)) : Prop where
  integral : X.Integral
  bettiIntegral : X.BettiIntegral
  tandem : BlockExtension V (X.pull f) L
  noVerticalInvariants : NoVerticalInvariants f.toHom L

/-- Like `Metric.UniformPeriod` shift prices. -/
def Tariff (n : ℕ → FI) (V : ∀ m, ArithmeticSystem 2 T (n m)) : Prop :=
  ∀ x y e, BoundExists fun t =>
    ∀ m, WithinBound ⟨m,.two⟩ ((V m).shift x y e).val t
