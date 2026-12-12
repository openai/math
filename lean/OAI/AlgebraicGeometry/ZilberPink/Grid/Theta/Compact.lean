module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Digit
import all OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.HeatControl
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.HeatControl
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs

/-!
Transfer from one fixed compact by using the heated field itself for the reference in
the three-field estimate and absorbing. Proof adapted from PeriodBounds.SweepEstimates.HeatControl
(especially brine, gentle).

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Theta
open OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy SurfaceEnergy.Heat StateSpace Filter SweepEstimates SweepEstimates.Steam
open scoped Topology NNReal UpperHalfPlane Alphabet
open MeasureTheory Touchdown Nozzle

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Boiler.holds
open scoped SweepEstimates.Boiler
variable (R : LevelThreeModel) {I : Type} [Finite I]
local notation "area" => R.g.area.real Set.univ

/-- One-field bootstrap to get cheap long-time heat estimates from
coupons on one absolute compactum. -/
theorem absorb :
    ∃ K : Set ℍ, IsCompact K ∧ ∃ P : ℝ, 0 < P ∧
    ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry]
      {f : ℍ → ComplexState A .unit I} (_ : AdmissibleBalancedField R f) {E J t : ℝ},
      0 ≤ E → 0 ≤ J → P ≤ t →
      (∀ᶠ n in atTop, ∃ p : CuspComparison.JointEstimates R (coast R) A I n,
        p.cost ≤ J ∧ ∀ z ∈ K, dist (p.enter (band f n z)) (p.field z)^2 ≤ E) →
      (∀ z, dist (simmer f t z) (f z)^2 ≤ P * (t * J + E)) ∧
        t * StateSpace.price R.p (simmer f t) ≤ P * (t * J + E) := by
  have ha := Steam.area_pos R
  obtain ⟨K, hK, C, hC, triple⟩ := TailMetricEstimates.triple.{1} R.fleet R.fits (area / 64) (by positivity)
  let P := 64*C + 64
  have hp : 0 < P := by unfold P; positivity
  refine ⟨K, hK, max P (P / area), lt_max_of_lt_left hp, ?_⟩
  intro A _ _ _ f hf E J t hE hJ ht offers
  have h := (le_max_left ..).trans ht
  have ht0 := hp.trans_le h
  let D := debt R t f
  have hD : 0 ≤ D := (sq_nonneg _).trans (le_max_left ..)

  have hs := hf.simmers ht0.le
  have dz z : dist (simmer f t z) (f z)^2 ≤ D / area := by
    rw [le_div_iff₀ ha, ← d₂_sq_const _ (coast R).reg.surj
      (fun x => hs.balanced.fixed hf.balanced x z)]
    exact le_max_left ..
  have hn : 0 ≤ t * J + E := by positivity
  suffices debt_le : D ≤ D / 2 + P / 2 * (t * J + E) by
    have d : D ≤ P * (t * J + E) := by linarith only [debt_le]
    constructor
    · intro z
      refine ((dz z).trans (div_le_div_of_nonneg_right d ha.le)).trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) hn
    exact ((le_max_right ..).trans d).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hn)
  obtain ⟨jl,dl⟩ := HeatPricing.limits _ R.fleet R.fits hf.house ht0.le
  refine settle ht0.le (d₂_nonneg ..) (offers.mono ?_) jl dl
  rintro n ⟨p,j,close⟩
  refine pay R hf ht0.le p (steam ?_ ?_)
  · have o := p.tame
    obtain ⟨B,v,m⟩ := (schedule R _).primitive o
    have post {x : ℍ → ComplexState A .unit I} (hx : AdmissibleBalancedField R x) :=
      laden R (hx.house.restrict (coast R) (.radius n)).1 o.maps o.finite p.wet p.iso p.intertwine
    refine (triple v o.maps m o.finite (admissible R (post hs).1)
      (admissible R (post hf).1) (admissible R o)

      (Real.sqrt_nonneg (D / area)) (Real.sqrt_nonneg E)
      (fun z => (enter R p _ _ z).trans (Real.le_sqrt_of_sq_le (dz z)))
      (fun z hz => Real.le_sqrt_of_sq_le (close z hz))).trans ?_
    erw [Real.sq_sqrt (by positivity), Real.sq_sqrt hE,
      show area / 64 * (D / area) = D / 64 by field_simp]
    have T : 64*C ≤ t := by unfold P at h; linarith only [h]
    have cheap := (hs.house.restrict (coast R) (.radius n)).2
    have tj := j.trans (le_mul_of_one_le_left hJ (show 1 ≤ t by unfold P at h; linarith))
    refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add
        ((((schedule R _).eq (post hs).1 v m).ge.trans (post hs).2.le).trans cheap)
        (((schedule R _).eq o v m).ge.trans tj)) (le_refl _)) hC.le)) ?_
    have cost : 64*C * StateSpace.price R.p (simmer f t) ≤ D :=
      (mul_le_mul_of_nonneg_right T measureReal_nonneg).trans (le_max_right ..)
    unfold P
    linarith only [cost, hn, mul_nonneg hC.le hn]
  · refine (mul_le_mul_of_nonneg_left j ht0.le).trans ?_
    unfold P
    linarith only [hD, hE, hn, mul_nonneg hC.le hn]

end OAI.AlgebraicGeometry.ZilberPink.Grid.Theta
