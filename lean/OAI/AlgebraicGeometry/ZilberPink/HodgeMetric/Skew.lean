module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SmoothSample
import all OAI.NumberTheory.Transcendence.MumfordTate.Spec.VMonodromy
import OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyLogarithm

/-!
# Infinitesimal compatibility
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

lemma skew_of_exp (R : Pairing n) {N : Mat n} (h : IsNilpotent N)
    (e : R.Isom (NormedSpace.exp N)) :
    R.Skew N := by
  let u := (Matrix.isUnit_exp N).unit
  have l : Groups.nilLog u = N := OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.unipotentLog_exp h
  rw [← l]
  exact Pairing.skew_log (u := u) e (OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.exp_unip h)

open scoped Matrix.Norms.Operator

lemma transpose_exp_preserves (R : Pairing n) {N : Mat n} (h : R.Skew N)
    (e : Nᴴ = Nᵀ) (τ : ℂ) :
    (NormedSpace.exp (τ • N))ᵀ * R.Q * NormedSpace.exp (τ • N) = R.Q := by
  have d : SemiconjBy R.Q N (-Nᵀ) := by
    rw [← e, SemiconjBy, Matrix.neg_mul]
    exact eq_neg_of_add_eq_zero_right h
  have t := (d.smul_right τ).exp_neg_mul_mul_exp_eq_self
  rw [smul_neg, neg_neg] at t
  rw [← Matrix.exp_transpose, transpose_smul]
  exact t

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
