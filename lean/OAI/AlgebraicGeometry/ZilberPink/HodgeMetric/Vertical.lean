module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.TwoSlices
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Turn
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskLimits
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.PolarizationTwist

/-!
# The associated vertical disk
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

open scoped Real
open OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

/-- Complex turn. -/
@[expose] def tc (b : NearbyMark B) (V : PeriodVariation B n) : Mat n :=
  (turn b V.toArithmeticSystem).val.map (algebraMap ℚ ℂ)

variable (b : NearbyMark B)

lemma PeriodVariation.Good.turn_integral {V : PeriodVariation B n} (hv : V.Good) :
    ∃ M : Matrix n n ℤ, M.map (Int.castRingHom ℚ) = (turn b V.toArithmeticSystem).val := by
  obtain ⟨g,h⟩ := hv.bettiIntegral _ _ (b.turn_loc _ _ (b.bound_home B.D.zero) 1)
  exact ⟨g.val,congrArg Units.val h⟩

lemma PeriodVariation.Good.vertical {V : PeriodVariation B n} (hv : V.Good) (y : B.D.Mark) :
    ∃ r, IsPolarizedPeriodDisk V.vine.pair V.w (tc b V) r (V.F ∘ b.seat y) := by
  let r := Real.log (2*b.rad y) / (-2 * π)
  have deep {z : ℂ} (h : r < z.im) : ‖Puiseux.q z‖ < 2*b.rad y := by
    have p : 0 < 2*b.rad y := by have := b.pos y; positivity
    rw [Puiseux.norm_q,← Real.lt_log_iff_exp_lt p,mul_comm]
    exact (div_lt_iff_of_neg (show -2*π < 0 by linarith [Real.pi_pos])).mp h
  refine ⟨r,?_,normedPair_isom _ (hv.isom _ _ (b.turn_loc _ _ (b.bound_home B.D.zero) 1)),fun z _ => hv.vine_anti _,
    ?_,fun z h => hv.horizontal_slice (b.slice_q (deep h))⟩
  · obtain ⟨M,e⟩ := hv.turn_integral b
    refine ⟨M,?_⟩
    rw [tc,← e]; ext; simp
  · intro z h
    have e := hv.flag_step _ _ (b.turn_loc _ _ (deep h).le 1)
    rw [b.turn_shift _ _ _ _ (deep h).le,zpow_one,Int.cast_one] at e
    exact e

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
