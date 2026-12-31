module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# FTC for continuous integrands

Specializations of Mathlib's `intervalIntegral.integral_hasDeriv*` to avoid
separate integrability or measurability hypotheses in applications.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E} {I : Set ℝ} {a b : ℝ}

theorem Extensions.ContinuousOn.integral_hasDerivWithinAt (hf : ContinuousOn f I)
    (ho : OrdConnected I) (ha : a ∈ I) (hb : b ∈ I) :
    HasDerivWithinAt (fun x => ∫ t in a..x, f t) (f b) I b := by
  have : TendstoIxxClass Ioc (𝓟 I) (𝓟 I) :=
    tendstoIxxClass_principal.mpr fun _ hx _ hy => Ioc_subset_Icc_self.trans (ho.out hx hy)
  have : intervalIntegral.FTCFilter b (𝓝[I] b) (𝓝[I] b) := {
    pure_le := pure_le_nhdsWithin hb
    le_nhds := inf_le_left
    meas_gen := ho.measurableSet.nhdsWithin_isMeasurablyGenerated b
  }
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hf.mono (ho.uIcc_subset ha hb)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter_nhdsWithin ho.measurableSet b) (hf b hb)

theorem Extensions.IntervalIntegrable.integral_hasDerivAt
    (hf : IntervalIntegrable f volume a b)
    (hb : ∀ᶠ t in 𝓝 b, ContinuousAt f t) :
    HasDerivAt (fun x => ∫ t in a..x, f t) (f b) b := by
  obtain ⟨s, hs, ho, hm⟩ := mem_nhds_iff.mp hb
  exact intervalIntegral.integral_hasDerivAt_right hf
    (ContinuousAt.stronglyMeasurableAtFilter ho (fun _ ht => hs ht) b hm) hb.self_of_nhds

theorem Extensions.Continuous.integral_hasDerivAt (hf : Continuous f) (a b : ℝ) :
    HasDerivAt (fun x => ∫ t in a..x, f t) (f b) b :=
  (hf.integral_hasStrictDerivAt a b).hasDerivAt

open Extensions

/-- With regularity (even order zero) along the segment. -/
theorem integral_hasDerivAt {n : WithTop ℕ∞}
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ n f t) :
    HasDerivAt (fun x => ∫ t in a..x, f t) (f b) b := by
  have hc : ContinuousOn f (uIcc a b) := continuousOn_of_forall_continuousAt
    fun t ht => (hf t ht).continuousAt
  have hb := ((hf b right_mem_uIcc).of_le (show 0 ≤ n from zero_le)).eventually (by decide)
  exact hc.intervalIntegrable.integral_hasDerivAt (hb.mono fun _ h => h.continuousAt)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
