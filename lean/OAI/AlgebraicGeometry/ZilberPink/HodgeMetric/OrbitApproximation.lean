module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.ApproximateOrbit
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Estimates
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.PolarShifts
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LogRay

/-!
# Extract approximate nilpotent orbit data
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

variable [Rules] [Tangent.Current]
variable {b : NearbyMark B} {V : PeriodVariation B n}
open FlagGeneration.GrowthBounds

theorem CuspEstimate.nearOrbit {S : Set B.D.Mark} {c : BoundaryVariation b V} {q K d : ℕ}
    (h : CuspEstimate S c q K) (hv : V.Good)
    (hd : Fintype.card n ≤ d) (hw : V.w.natAbs ≤ d) (hl : V.pairing.L ≤ d) (hk : K ≤ d)
    (g e) (hg : V.Adapts g e) (pg : HeightBound.withinBound .two q g)
    (y : B.D.Mark) (hy : y ∈ S) (u : ℝ) (hu : 1 ≤ u) (hb : bulk B y ≤ Real.exp u)
    (unit : IsUnit (g.map (faceVal B y)))
    (inv : ‖(g.map (faceVal B y))⁻¹‖ ≤ Real.exp u)
    (pol : ‖(V.J.map (faceVal B y))⁻¹‖ ≤ Real.exp u)
    {k : ℝ} (kv : K * u ≤ k) :
    NearOrbit d (c.fiber y) k := by
  refine ⟨⟨V.w,c.N,V.vine.pair,K⟩, hd,hw,hl,hk,h.ge,h.polar,hv.vine_sign,c.nil,h.light,?_,
    c.W y,c.fiber_fits hv y,c.lowers y,?_⟩
  · unfold NearOrbitData.nc
    dsimp only
    rw [c.exp]
    exact normedPair_isom _ (hv.isom _ _ _)
  · intro t ht
    have ho := h.neighborhood g e hg pg y hy 0 u hu hb (by simp; positivity) unit inv pol
      0 (by rw [norm_zero]; positivity)
    rw [leg_zero] at ho
    obtain ⟨-,⟨p,hp,hF⟩,hs⟩ := ho.2.2.2.2.2.2 t (logRay t) (kv.trans ht)
      (norm_q_logRay t) (by rw [logRay_re,abs_zero]; norm_num)
    exact ⟨_,p,_,hp,hF,hv.vine_anti _,h.gauge_bound y hy u t hu hb (kv.trans ht),hs⟩

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
