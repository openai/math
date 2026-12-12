module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcInput

/-!
# Arc certification: payoff

`ArcCertification` is the proof obligation on availability
for use in generation.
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
section
variable [M : World] [Arith M] [AutWorld M] [TwoAdic M]

open HodgeMetric FlagGeneration.GeometricDetection

namespace EstimateFamily

variable {n : Ix} [Finite n.E] (X : EstimateFamily n)
variable (S : Scale) (j : S.Pick → X.Step)

def gauge (p : S.Pick) : GL n.E (★ℝ) :=
  asGL ℝ _ ✧(X.gaugeAt ⬡(X.landing (j p)) ⬡(S.C * S.k))

def duo (p : S.Pick) : GL (n.E × n.E) (★ℝ) :=
  glTens (X.gauge S j p,glDual (X.gauge S j p))

/-- Agreement with a formal arc, and painted specialization. -/
structure Reads (p : S.Pick) (a : X.Slope) (W : FormalTransport S.K n.E) : Prop where
  painted : (X.snap S j).GradingCompatibility p W.F.sp
  center : push ((X.snap S j).P p).val (W.F.sp.vecScale (S.twist p)) = X.flag (X.landing (j p))
  reel (l : S.Pool p) : l.d.DescendsToFractionField W.F
  straight {z} : InSmallDisc S.Soft z → X.straight (X.landing (j p)) a z
  continuous {z} : InSmallDisc S.Soft z → X.continuous (X.landing (j p)) a z
  view (l : S.Pool p) {z} (h : InSmallDisc S.Soft z) :
    push ((X.snap S j).P p).val (l.view W.F h) = X.flag (X.visit (X.landing (j p)) a z)

structure ArcCertified (d : ℕ) : Prop where
  reads {a W} : X.ArcInput S j a W → ∀ p, X.Reads S j p (X.direction S p a) W
  measured {a W b V} : X.ArcInput S j a W → X.ArcInput S j b V →
    (mill S).LReal ((X.snap S j).tensor (X.snap S j).dual)
      (W.F.tensor (FlagGeneration.dualF V.F)) (X.duo S j)
  cost (p) : Both (Cost S.k ((2 * d : ℕ) : ℝ)) (X.duo S j p)
  sharp : X.Sharp → ∃ W : ModuleFlag ℚ n.E, W.Good ∧
    (∀ y, W.vecScale (Rat.castHom (★ℂ)) = X.weight y) ∧
    ∀ p, X.ReturnEstimates S (X.landing (j p)) →
      Matches S.dust (rootK S.k) (W.tensor (FlagGeneration.dualF W)) (X.duo S j p)

end EstimateFamily

structure DiscChoices (S : Scale) : Prop where
  pick : Nonempty S.Pick
  radius : ∃ r : ★ℝ, 0 < r ∧ ∀ z, cnorm z < r → InSmallDisc S.Soft z
  pool (p) : Nonempty (S.Pool p)
  millRules : (mill S).Rules
  localComparison [IndexWorld M] : LocalComparison S.twist
  perform {n : Ix} [Finite n.E] {X : EstimateFamily n} {d x j} :
    X.Cert S d x j → X.ArcCertified S j d

end

abbrev ArcCertification : Prop :=
  ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] (S : Scale), S.Good → DiscChoices S

end OAI.AlgebraicGeometry.ZilberPink.Availability
