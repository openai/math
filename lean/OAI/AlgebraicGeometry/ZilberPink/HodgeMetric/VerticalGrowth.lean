module

import all OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskLimitProof
import all OAI.NumberTheory.Transcendence.IteratedPeriods.HodgeLengthEstimates
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Vertical
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LogRay
import OAI.NumberTheory.Transcendence.IteratedPeriods.NilpotentOrbitLimits
import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodMapLimits


public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.IteratedPeriods OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy Asymptotics Filter
open scoped Real

private lemma reverse {P : Pairing n} {F G} (p : P.Positive F) (q : P.Positive G)
    (le : ∀ x, P.lengthSq G x ≤ 2 * P.lengthSq F x) (x) :
    P.lengthSq F x ≤ 2 * P.lengthSq G x := by
  let y := P.C F *ᵥ x
  have e : P.lengthSq F y = P.lengthSq F x := by
    unfold Pairing.lengthSq y
    rw [adjoint_dot,mulVec_mulVec,mulVec_mulVec,Pairing.H,mul_assoc, mul_assoc, p.C_sq,mul_one,p.C_self]
  have h : (P.lengthSq F x)^2 ≤ P.lengthSq G x * (2 * P.lengthSq F x) :=
    le_trans (by simpa only [Pairing.lengthSq,Pairing.H,y,mulVec_mulVec] using norm_polarization_sq_le q x y)
      (mul_le_mul_of_nonneg_left ((le y).trans_eq (by rw [e])) (norm_nonneg _))
  have : 0 ≤ P.lengthSq G x := norm_nonneg _
  nlinarith

lemma BoundaryVariation.carat [Tangent.Current] {b : NearbyMark B} {V : PeriodVariation B n} (c : BoundaryVariation b V)
    (hv : V.Good) (y : B.D.Mark) {a : ℤ} {x} (hx : x ∈ mw c.nc a) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in atTop,
      V.vine.pair.lengthSq (V.F (b.seat y (logRay t))) x ≤ K * t ^ a := by
  obtain ⟨r,h⟩ := hv.vertical b y
  obtain ⟨C,g⟩ := exists_uniformPeriodBound _ V.w h.quasiUnipotent
  have nil : IsNilpotent c.nc := c.nil.map (algebraMap ℚ ℂ).mapMatrix
  have e : c.nc = logarithm (tc b V) := by
    simpa using eq_smul_logarithm zero_lt_one nil (T := tc b V) (by rw [pow_one]; exact c.exp)
  rw [e] at hx
  have w := (shiftedNilpotentOrbit g h 0).criterion a x
  rw [monodromyShift_zero] at w
  obtain ⟨D,le⟩ := isBigO_iff.mp (w.mp hx)
  have high := tendsto_id.atTop_div_const (show (0:ℝ) < 2 * π by positivity)
  refine ⟨2*D / (2*π)^a,?_⟩
  filter_upwards [high.eventually le, high.eventually (eventually_gt_atTop (r+C)), eventually_gt_atTop 0]
    with t ht hgt tp
  obtain ⟨p,cmp⟩ := g.orbit_bounds h (logRay t) (by rwa [logRay_im])
  refine (reverse (hv.vine_anti _).1 p cmp x).trans ?_
  rw [logRay_def]
  simp only [id_eq,Real.norm_eq_abs,abs_of_pos (show 0 < t ^ a / (2 * π)^a by positivity),
    div_zpow] at ht
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht) zero_le_two).trans_eq (by ring)

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
