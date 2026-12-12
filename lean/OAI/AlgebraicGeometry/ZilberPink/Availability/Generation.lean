module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Symbol
public import OAI.AlgebraicGeometry.ZilberPink.Availability.GenerationRules.Core
public import OAI.AlgebraicGeometry.ZilberPink.Availability.WeightGauge

/-!
# Generation interface: the build condition
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Period Nonstandard PeriodBounds MarkedSystems FormalFlags FlagInterpolation

open Transport
open scoped LaurentSeries

variable [Tangent.Current]
variable [M : World] [Arith M] [AutWorld M] [TwoAdic M]

variable (S : Scale)

def mill : InductionSystem S.diagram S.dust where
  ThermalInput {i} _ _ X F D := ∃ _ : FrameIx i, ∃ x, S.Symbol X F D 0 x ∧ S.Powered x

/-- Generation at scale and expression. -/
structure Run (X : InternalSystem) (x : Head X) (j : S.Pick → Jump X)
    (e : ★TensorExpr) [Finite (X.track e).E] (m : ℕ)
    (d w : (X.track e).E → ℤ) : Prop where
  focus : ∃ D, (mill S).LReal (target X e S.twist j) (FlagInterpolation.std d) D ∧
    (∀ p, Both (Cost S.k m) (D p)) ∧
    ∀ p, LowJump X S.k (j p) →
      Matches S.dust (rootK S.k) (FlagInterpolation.std (-w)) (D p)
  high (F) : High X e S.K.subtype (tplace X x) d F →
    (mill S).CR (target X e S.twist j) F

def Build (X : InternalSystem) : Prop :=
  ∃ c : ℕ, ∀ (S : Scale) x j, Stage S X x j →
    ∀ (e : ★TensorExpr) [Finite (X.track e).E] (n : ℕ) d w,
      Standard ☆(stock e) →
      (n : ★ℕ) = ☆(cost e) →
      MarkGrades X e d w →
      Run S X x j e (c * n) d w

end OAI.AlgebraicGeometry.ZilberPink.Availability
