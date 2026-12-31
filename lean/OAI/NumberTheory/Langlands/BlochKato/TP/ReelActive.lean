module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Sunpower
public import OAI.NumberTheory.Langlands.BlochKato.TP.PreludeActive
import OAI.NumberTheory.Langlands.MotionRational

/-! # The TP analytic input -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open _root_.Filter Reel GlobalLanglandsGroup GaloisReciprocity Wind TimeGroup

variable [PeriodRings] [LocalWDData] [GeoAPI] [_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [Stabilizers K] [PrimeDistribution K] [HasLoc K] [LocPlaced K]
    [Weak K] [LiftAPI K]
    (H : HilbRep (TimeGroup K)) [CentralMultiplicity H]

theorem active : Active H := by
  intro p _ ι V D _ _ h s w d
  obtain ⟨U,b,t⟩ := light_exists H h s w d
  have cf : Tendsto place cofinite cofinite := FinPlace.ratEquiv.symm.injective.tendsto_cofinite
  have eq (q) : (place q).q = q.val := by simp [place]
  refine ⟨U,b,?_,?_⟩
  · filter_upwards [cf.eventually (slice_trace (satake K (.id ℚ) ι h))]
      with q slice y hy z hz j hj
    refine (t ((ZF.rational K (.id ℚ)).symm z)).trans (slice j _ ⟨?_, y, hy, hz⟩)
    rw [eq]
    exact (Real.log_exp z.1.toAdd).symm.trans ((congrArg Real.log hj).trans (Real.log_pow _ _))
  · obtain ⟨r,i⟩ := integral_trace (radiance h s w)
    refine ⟨r, (cf.eventually i).mono fun q e => ?_⟩
    rwa [← eq]

end OAI.NumberTheory.Langlands.BlochKato.TP
