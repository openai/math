module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CuspBound

/-!
# Approximate nilpotent orbit hypothesis

Intermediate statement in the proof of Deligne projector bounds
for moving cusps. It abstracts out just
the limiting MHS, polarization, nilpotent, weight, and the
needed smooth approximations at every height on the ray.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open OAI.NumberTheory.Transcendence.MumfordTate.Spec FlagGeneration.GrowthBounds

def OrbitControl (H : Groups.MHS n) (w : ℤ) (N : Matrix n n ℚ)
    (R : Pairing n) (K : ℕ) (t : ℝ) : Prop :=
  ∃ (F : Filtration n) (g : GL n ℂ) (D : GL n ℝ),
    ‖g.val - 1‖ ≤ Real.exp (-t/2) ∧
    F = push (g.val * NormedSpace.exp (logRay t • N.map (algebraMap ℚ ℂ))) H.F ∧
    OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal R w F ∧
    both D ≤ t ^ K ∧
    ∀ e (S : GL n ℂ), OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame R F e S.val →
      both ((GeneralLinearGroup.map (algebraMap ℝ ℂ) D)⁻¹ * S) ≤ K

structure NearOrbitData where
  w : ℤ
  N : Matrix n n ℚ
  R : Pairing n
  K : ℕ

variable (p : NearOrbitData (n := n))

def NearOrbitData.nc : Mat n := p.N.map (algebraMap ℚ ℂ)

structure NearOrbitData.Good (d : ℕ) (H : Groups.MHS n) (k : ℝ) : Prop where
  rank : Fintype.card n ≤ d
  weight : p.w.natAbs ≤ d
  level : p.R.L ≤ d
  cost : p.K ≤ d
  ge : 2 ≤ p.K
  polar : max ‖p.R.Q‖ ‖p.R.Q⁻¹‖ ≤ p.K
  sign : p.R.Qᵀ = ((-1 : ℂ)^p.w) • p.R.Q
  nil : IsNilpotent p.N
  light : HeightBound.withinBound .two p.K p.N
  iso : p.R.Isom (NormedSpace.exp p.nc)
  W (j) : H.W j = mw p.nc (j-p.w)
  fits : FlagInterpolation.Fits p.R.L H.F
  lowers : Lowers p.nc H.F
  ray : ∀ t, k ≤ t → OrbitControl H p.w p.N p.R p.K t

def NearOrbit (d : ℕ) (H : Groups.MHS n) (k : ℝ) : Prop :=
  ∃ (z : NearOrbitData (n := n)), z.Good d H k

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
