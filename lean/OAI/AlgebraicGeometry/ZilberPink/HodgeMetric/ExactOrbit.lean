module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.GramMatrix
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.NumberTheory.Transcendence.IteratedPeriods.NilpotentOrbitLimits

/-!
# Recover exact nilpotent orbit at the last step
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Operator

variable {n : Type} [DecidableEq n] [Fintype n]

open OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

@[expose] def shift (N : Mat n) (y : ℝ) : GL n ℂ :=
  (Matrix.isUnit_exp (((y : ℂ) * Complex.I) • N)).unit

@[expose] def line (N : Mat n) (A : GL n ℂ) (y : ℝ) : GL n ℂ :=
  shift N y * A

lemma line_cont (N : Mat n) (A : GL n ℂ) :
    Continuous (fun y => (line N A y).val) := by
  change Continuous (fun y : ℝ => NormedSpace.exp (((y:ℂ)*Complex.I) • N) * A.val)
  fun_prop

variable {d : n → ℤ} {P : Pairing n}
variable {N : Mat n} {A : GL n ℂ} {w : ℤ}

lemma open_line : IsOpen {y | P.Positive (harp d (line N A y)).fil} :=
  isOpen_positive (line_cont ..)

lemma exact_line (nil : IsNilpotent N) (skew : P.Skew N) (rat : Groups.IsRationalPoint ℚ N)
    (low : Lowers N (FlagInterpolation.push A.val (FlagInterpolation.std d)))
    {r : ℝ} (p : OAI.NumberTheory.Transcendence.IteratedPeriods.Antipodal P w (harp d (line N A r)).fil)
    (u : ∀ y, r ≤ y → ∀ j, IsUnit ((harp d (line N A y)).gram P j)) :
    ∃ H : Groups.MHS n,
      H.F = FlagInterpolation.push A.val (FlagInterpolation.std d) ∧ H.W = fun j => mw N (j-w) := by
  refine (SingleOrbit.of (c := r) nil skew rat low ?_).mhs RayControl.assemblyStep
  intro y hy
  let z := (y:ℂ)*Complex.I - (r:ℂ)*Complex.I
  have e (t) : (harp d (line N A t)).fil =
      push (NormedSpace.exp (((t:ℂ)*Complex.I) • N)) (FlagInterpolation.push A.val (FlagInterpolation.std d)) := by
    rw [harp_fil,line,Units.val_mul,FlagInterpolation.push_mul]; rfl
  have pos := propagate (line_cont ..) p.1 u y hy.le
  rw [e] at p pos
  rw [← sub_add_cancel ((y:ℂ)*Complex.I) ((r:ℂ)*Complex.I), add_smul,
    Matrix.exp_add_of_commute _ _ (((Commute.refl N).smul_left z).smul_right _),
    push_mul] at pos ⊢
  exact p.push_exp skew (OAI.NumberTheory.Transcendence.IteratedPeriods.entrywiseConj_eq_of_rational rat) z pos

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
