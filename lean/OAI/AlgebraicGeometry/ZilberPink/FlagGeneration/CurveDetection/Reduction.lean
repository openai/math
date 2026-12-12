module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Criterion
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientFamily
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.TwistedFamily

/-!
# Three steps in the construction of detectors
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

variable [Tangent.Current]

def CoefficientStep : Prop :=
  ∀ {S : Hall} {k : Type} [DecidableEq k] [Fintype k] {V : Panel 2 S k},
    Anchor V → CoefficientFamily V

def TwistStep : Prop :=
  ∀ {S : Hall} {k : Type} [DecidableEq k] [Fintype k] {V : Panel 2 S k},
    CoefficientFamily V → ∃ d : S.A, d ≠ 0 ∧
      ∀ (S' : Hall) (f : Pass S' S), IsUnit (f.ψ d) → TwistedFamily (V.pull f)

def LimitStep : Prop :=
  ∀ {S : Hall} {k : Type} [DecidableEq k] [Fintype k] {V : Panel 2 S k},
    TwistedFamily V → GeometricDetection.DetectorFamily V

lemma criterion_of_stages (e : CoefficientStep) (f : TwistStep) (g : LimitStep) : CurveCriterion where
  detectorFamily a := by
    obtain ⟨d,hd,k⟩ := f (e a)
    exact ⟨d,hd,fun S p h => g (k S p h)⟩
