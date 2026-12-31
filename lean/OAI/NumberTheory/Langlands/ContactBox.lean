module

public import OAI.NumberTheory.Langlands.FullArchContact.ArchContact
public import OAI.NumberTheory.Langlands.LocalBasic
public import OAI.NumberTheory.Langlands.FiniteContactTail.FiniteTail
public import OAI.NumberTheory.Langlands.ContactAverage
public import OAI.NumberTheory.Langlands.TimeGroup.BoxTail
public import OAI.NumberTheory.Langlands.Place.RatEquiv
import OAI.NumberTheory.Langlands.LocalWeil.ArchBox
import OAI.NumberTheory.Langlands.ProlongExists
import OAI.NumberTheory.Langlands.MotionRational

/-! Contact tails under the local laws. -/

public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory TimeGroup Filter _root_.NumberField
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

lemma PlacePt.contact_apply (x : PlacePt K) {s : Set (TimeGroup K)} (hs : MeasurableSet s)
    (hc : ∀ z w, z*w*z⁻¹ ∈ s ↔ w ∈ s) :
    x.contact s = contactAt K x.rational s := by
  rw [← x.contactAvg_eq, PlacePt.contactAvg, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one hs]
  refine (lintegral_conjAvg_class _ (measurable_const.indicator hs) ?_).symm
  intro z w
  by_cases hw : w ∈ s
  · erw [Set.indicator_of_mem ((hc z w).mpr hw), Set.indicator_of_mem hw]
  · erw [Set.indicator_of_notMem (mt (hc z w).mp hw), Set.indicator_of_notMem hw]

private lemma contact_le {v : Place ℚ} (P : Prolong K (.id ℚ) v)
    {s} (hs : MeasurableSet s) (hc : ∀ z w, z*w*z⁻¹ ∈ s ↔ w ∈ s) :
    contactAt K v s ≤ P.fieldContact (ZF.subtype K _ ⁻¹' s) := by
  have hv : P.pt.rational = v := P.place
  rw [P.fieldContact_eq, Measure.smul_apply,
    (ZF.subtype_isOpenEmbedding ..).measurableEmbedding.comap_apply,
    Set.image_preimage_eq _ (ZF.subtype_surjective _ _), P.pt.contact_apply hs hc, hv,
    nsmul_eq_mul]
  exact le_mul_of_one_le_left' (by exact_mod_cast absDegree_pos _)

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  (p : K →ₜ* G) (T : ℝ)

lemma tsum_contact_kernelTail [FiniteContactTail K] :
    ∑' v : FinPlace ℚ, contactAt K v (kernelTail p T) < ∞ := by
  let f := p.comp (KF.subtype K (.id ℚ))
  let P (v : FinPlace ℚ) := Prolong.std K (.id ℚ) v
  calc
    _ ≤ ∑' v, (P v).fieldContact (kernelTail f T) := ENNReal.tsum_le_tsum fun v ↦
      contact_le (P v) (measurableSet_kernelTail p T) (conj_mem_kernelTail p T)
    _ < _ := by
      have hs := eventually_cofinite.mp <| FiniteContactTail.eventually_zero f T
      rw [tsum_eq_sum (s := hs.toFinset)]
      · exact ENNReal.sum_lt_top.mpr (fun v _ ↦ FiniteContactTail.finite (P v) f T)
      · intro v hv
        by_contra h
        exact hv (hs.mem_toFinset.mpr (fun H ↦ h (H (P v))))

lemma contact_arch_boxTail [FullLocal K] [FullLocalBasic K] [FullArchContact K]
    (v : InfinitePlace ℚ) :
    LogCost (fun r ↦ contactAt K v (boxTail p T r)) := by
  let f := p.comp (KF.subtype K (.id ℚ))
  let P := Prolong.std K (.id ℚ) v
  have h : LogCost (fun r ↦ unlambda P.fieldContact (boxTail f T r)) := by
    rw [FullArchContact.formula P]
    refine (LocalWeil.archLaw_log ((TimeGroup.map f).comp P.locInf)
      P.time_locInf).mono fun r _ _ ↦ ?_
    rw [Measure.map_apply (map_continuous _).measurable (measurableSet_boxTail ..)]
    exact measure_mono (fun _ hz ↦ hz.2)
  rw [← logCost_lambda, lambda_unlambda] at h
  refine h.mono fun r _ _ ↦ ?_
  exact contact_le P (measurableSet_boxTail ..) (conj_mem_boxTail p T r)

lemma Place.tsum_rat (g : Place ℚ → ℝ≥0∞) :
    ∑' v, g v = ∑' v : FinPlace ℚ, g v + g (.infinite default) := by
  rw [← equivSum.symm.tsum_eq g, Summable.tsum_sum ENNReal.summable ENNReal.summable]
  refine congrArg (_ + ·) ?_
  exact tsum_eq_single default (fun v hv ↦ (hv (Subsingleton.elim ..)).elim)

lemma sum_contact_boxTail [FullLocal K] [FullLocalBasic K] [FullArchContact K]
    [FiniteContactTail K] :
    LogCost (fun r ↦ Measure.sum (contactAt K) (boxTail p T r)) := by
  apply ((LogCost.const (tsum_contact_kernelTail p T)).add
    (contact_arch_boxTail p T default)).mono
  intro r hr _
  rw [Measure.sum_apply _ (measurableSet_boxTail ..), Place.tsum_rat]
  refine add_le_add ?_ le_rfl
  exact ENNReal.tsum_le_tsum fun _ ↦ measure_mono (boxTail_subset p T hr.le)

end OAI.NumberTheory.Langlands
