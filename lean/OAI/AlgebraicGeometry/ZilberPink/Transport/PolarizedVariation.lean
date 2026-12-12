module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryRays
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.BettiTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Flags
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskLimits
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.PolarizationTwist

/-!
VariationBase: fixed geometry (over BoundaryPair). PolarizedFamily: polarized variation on it.
Conventions and code
based on the release, esp. *Arithmetic estimates* / PeriodBounds.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport
open Tangent
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open scoped unitInterval
open Matrix

variable {E : IntermediateField ℚ ℂ} {ι : Type} [FiniteDimensional ℚ E] [Finite ι]
variable {B : BoundaryPair E ι}

structure VariationBase (B : BoundaryPair E ι) where
  cp : B.U.Mark
  center : Option ι → E
  coord : B.open.coord (B.U.loc cp) = (algebraMap E ℂ) ∘ center
  loops : Finset (Path.Homotopic.Quotient (B.U.loc cp) (B.U.loc cp))

variable {n : Type} [DecidableEq n] [Fintype n]

def VariationBase.Generates (G : VariationBase B) (V : ArithmeticSystem 2 B.U n) : Prop :=
  Algebra.adjoin ℂ {M | ∃ p ∈ G.loops,
    (V.betti G.cp G.cp p).val.map (algebraMap ℚ ℂ) = M} = ⊤

/-- Flag and polarization in the current frame. Matrix of dyadic
transport from some home frame (direction: home → here). -/
@[ext]
structure Smooth (n : Type) [DecidableEq n] [Fintype n] where
  F : FlagInterpolation.Tape ℂ n
  B : OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing n
  m : GL n ℚ_[2]

structure PolarizedFamily (B : BoundaryPair E ι) (n : Type) [DecidableEq n] [Fintype n]
    extends ArithmeticSystem 2 B.U n where
  F : B.U.Mark → FlagInterpolation.Tape ℂ n
  pair : OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing n

namespace PolarizedFamily
variable (V : PolarizedFamily B n)

structure Good (G : VariationBase B) : Prop where
  integral : V.Integral
  bettiIntegral : V.BettiIntegral
  isom (x y e) : V.pair.Isom ((V.shift x y e).val.map (algebraMap ℚ ℂ))
  flag (x y e) : V.F y = FlagInterpolation.push ((V.shift x y e).val.map (algebraMap ℚ ℂ)) (V.F x)
  positive (x) : V.pair.Positive (V.F x)
  horizontal (f : ℂ → B.U.Mark) (z : ℂ) : ContinuousAt f z →
    (∀ a, AnalyticAt ℂ (fun w => B.U.loc (f w) a) z) →
    OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal (V.F ∘ f) z
  generates : G.Generates V.toArithmeticSystem

variable [Tangent.Current]

def value {a : Arc B} {φ : ℂ →+* ℂ} {s τ : ℂ}
    (f : a.RayLift φ s τ) : Smooth n :=
  ⟨V.F f.mark,V.pair,V.tr a.home f.mark f.route⟩

/-- Realizability of a sample, at the pick φ and phase s,τ. -/
def Hit (a : Arc B) (φ : ℂ →+* ℂ) (s τ : ℂ) (x : Smooth n) : Prop :=
  ∃ f : a.RayLift φ s τ, x = V.value f

end PolarizedFamily
end OAI.AlgebraicGeometry.ZilberPink.Transport
