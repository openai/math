module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Degeneration
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.Matrix
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GrowthBounds.FunctionAlgebras
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations

/-!
# Uniform bounds for limit quotients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Groups (FI)
open Tangent GrowthBounds Coefficients
open scoped Real

variable [Current] {S D U : Hall} {k : Type} [DecidableEq k] [Fintype k]

/-- A series of links satisfying price conditions at any streak. -/
def LimitQuotients (e : Edge D.A U.A) (n : ℕ → FI) (L : ∀ m, Coeff U (n m))
    (j : Hom S D) (V : Panel 2 S k) : Prop :=
  ∃ f : ∀ m, Link e (L m) j V,
    (BoundExists fun t => ∀ m, WithinBound ⟨m,.two⟩ (f m).dR t) ∧
    ∀ s a, BoundExists fun t => ∀ m, WithinBound ⟨m,.two⟩ ((f m).β s a) t

def circle : ℂ := 2 * π * Complex.I

structure TateNormalization (z : U.A) (L L' : Coeff U k) : Prop where
  grade (i) : L'.grade i = L.grade i - 1
  tr (x y p) :
    (L'.tr x y p).val = ((U.chi 2 p).val : ℚ_[2]) • (L.tr x y p).val
  cmp (x) :
    circle • (L'.P x).val = (U.eval x z) • (L.P x).val

/-- Economical links, with Tate twist and normalizing scalar z. -/
def GateAmplification (e : Edge D.A U.A) (z : U.A) (n : ℕ → FI) (L' : ∀ m, Coeff U (n m))
    (j : Hom S D) (V : Panel 2 S k) : Prop :=
  ∃ L, (∀ m, TateNormalization z (L m) (L' m)) ∧ LimitQuotients e n L j V
