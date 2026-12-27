module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Substitution.Branch

/-!
# Counting with multiplicities

Finite partition into chart domains and critical points; bounded Borel
count function; integrated counts.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

noncomputable section

namespace BSD.P3.Potential


open TopologicalSpace Germ

namespace Substitution

variable {U : Opens ℂ} {g : ℂ → ℂ}

variable {s t : Set ℂ} {w z : ℂ} {D : Disk}

def count (g : ℂ → ℂ) (s : Set ℂ) (w : ℂ) : ℝ :=
  ∑ᶠ z ∈ s, (analyticOrderNatAt (fun y ↦ g y - w) z : ℝ)

lemma count_nonneg (g : ℂ → ℂ) (s : Set ℂ) (w : ℂ) : 0 ≤ count g s w := by
  exact finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ Nat.cast_nonneg _

lemma count_zero (hg : Substitution U g) (hs : s ⊆ U) (hw : w ∉ g '' s) :
    count g s w = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun z ↦ ?_
  by_cases hz : z ∈ s
  · simpa [hz] using not_ne_iff.mp (fun h ↦ hw ⟨_,hz,(hg.order_ne_zero _ (hs hz)).mp h⟩)
  · simp [hz]

lemma count_inj (hg : Substitution U g) (hs : s ⊆ U) (hi : InjOn g U) :
    count g s = (g '' s).indicator (fun _ ↦ 1) := by
  ext w
  by_cases hw : w ∈ g '' s
  · rw [indicator_of_mem hw, count]
    obtain ⟨z,hz,rfl⟩ := hw
    rw [finsum_eq_single _ z]
    · have e := hg.mult_one hi (hs hz)
      simp [hz,show analyticOrderNatAt _ z = 1 from e]
    · intro x hx
      by_cases h : x ∈ s
      · simpa [h] using not_ne_iff.mp (fun hn ↦ hx (hi (hs h) (hs hz)
          ((hg.order_ne_zero _ (hs h)).mp hn)))
      · simp [h]
  · rw [indicator_of_notMem hw, hg.count_zero hs hw]

lemma count_atom (hg : Substitution U g) (hz : z ∈ U) :
    count g {z} = ({g z} : Set ℂ).indicator (fun _ ↦ (mult g z : ℝ)) := by
  ext w
  by_cases hw : w = g z
  · rw [hw, indicator_of_mem (mem_singleton _), count, finsum_mem_singleton]; rfl
  · rw [indicator_of_notMem (mt mem_singleton_iff.mp hw),
      hg.count_zero (singleton_subset_iff.mpr hz) (by simpa)]

namespace Partition

lemma sigmaCompact (hc : IsLocallyClosed s) : IsSigmaCompact s := by
  have := hc.locallyCompactSpace
  exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance

lemma measurableOf (hc : IsSigmaCompact s) : MeasurableSet s := by
  obtain ⟨K,hK,rfl⟩ := hc
  exact MeasurableSet.iUnion fun i ↦ (hK i).measurableSet

lemma measurableSet (hs : Partition U g s) : MeasurableSet s := by
  induction hs with
  | chart hA => exact measurableOf (sigmaCompact hA)
  | atom => exact measurableSet_singleton _
  | union _ _ _ ha hb => exact ha.union hb

lemma subset (hs : Partition U g s) : s ⊆ U := by
  induction hs with
  | chart _ _ hv _ h => exact h.trans hv
  | atom hz => exact singleton_subset_iff.mpr hz
  | union _ _ _ ha hb => exact union_subset ha hb

lemma fiber (hs : Partition U g s) (w : ℂ) : {z ∈ s | g z = w}.Finite := by
  induction hs with
  | chart _ _ _ hi h =>
    exact Set.Subsingleton.finite fun _ hx _ hy ↦ hi (h hx.1) (h hy.1) (hx.2.trans hy.2.symm)
  | atom => exact (finite_singleton _).subset fun _ hz ↦ hz.1
  | union _ _ _ ha hb =>
    exact (ha.union hb).subset fun _ hz ↦ hz.1.imp (fun h ↦ ⟨h,hz.2⟩) (fun h ↦ ⟨h,hz.2⟩)

private lemma fin (hs : Partition U g s) (hg : Substitution U g) (w : ℂ) :
    (s ∩ Function.support (fun z ↦ (analyticOrderNatAt (fun y ↦ g y - w) z : ℝ))).Finite :=
  (hs.fiber w).subset fun _ h ↦ ⟨h.1,(hg.order_ne_zero _ (hs.subset h.1)).mp
    (fun e ↦ h.2 (by dsimp; rw [e,Nat.cast_zero]))⟩

lemma count_union (hs : Partition U g s) (ht : Partition U g t) (hg : Substitution U g)
    (hd : Disjoint s t) :
    count g (s ∪ t) = fun w ↦ count g s w + count g t w := by
  ext w
  exact finsum_mem_union' hd (hs.fin hg w) (ht.fin hg w)

private lemma counts (hs : Partition U g s) (hg : Substitution U g) :
    Measurable (count g s) ∧ ∃ C, ∀ w, count g s w ≤ C := by
  induction hs with
  | chart hA V hv hi h =>
    rw [(hg.restrict hv).count_inj h hi]
    refine ⟨measurable_const.indicator (measurableOf ((sigmaCompact hA).image_of_continuousOn
      (((hg.restrict hv).analytic.mono h).continuousOn))), 1, fun w ↦ ?_⟩
    simp only [indicator]; split <;> simp
  | @atom z hz =>
    rw [hg.count_atom hz]
    refine ⟨measurable_const.indicator (measurableSet_singleton _), mult g z, fun w ↦ ?_⟩
    simp only [indicator]; split <;> simp
  | union hd ha hb iha ihb =>
    rw [ha.count_union hb hg hd]
    obtain ⟨ma,C,hC⟩ := iha
    obtain ⟨mb,D,hD⟩ := ihb
    exact ⟨ma.add mb, C+D, fun w ↦ add_le_add (hC w) (hD w)⟩

lemma measurable (hs : Partition U g s) (hg : Substitution U g) :
    Measurable (count g s) := (hs.counts hg).1

end Partition

variable (hg : Substitution U g)
include hg

theorem finite_fiber (hD : D.set ⊆ U) (a : ℂ) :
    {z ∈ D.set | g z = a}.Finite :=
  (hg.partition (isCompact_closedBall ..) hD).fiber a

theorem countZeros_injOn (hD : D.set ⊆ U) (hi : InjOn g U) :
    countZeros g D = (g '' D.set).indicator (fun _ => 1) :=
  hg.count_inj hD hi

theorem image_compact (hD : D.set ⊆ U) : IsCompact (g '' D.set) :=
  (isCompact_closedBall ..).image_of_continuousOn (hg.analytic.mono hD).continuousOn

theorem bounded (hD : D.set ⊆ U) :
    ∃ C, ∀ a, countZeros g D a ≤ C :=
  ((hg.partition (isCompact_closedBall ..) hD).counts hg).2

lemma countZeros_measurable (hD : D.set ⊆ U) : Measurable (countZeros g D) :=
  (hg.partition (isCompact_closedBall ..) hD).measurable hg

lemma countZeros_zero (hD : D.set ⊆ U) {a} (ha : a ∉ g '' D.set) : countZeros g D a = 0 :=
  hg.count_zero hD ha

omit hg in
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.countZeros_nonneg (g : ℂ → ℂ) (D a) : 0 ≤ countZeros g D a :=
  count_nonneg ..

variable {μ : Measure ℂ}

lemma integrable_count (hD : D.set ⊆ U) (h : μ (g '' D.set) < ∞) :
    Integrable (countZeros g D) μ := by
  obtain ⟨C,hC⟩ := hg.bounded hD
  refine ((integrable_indicator_iff (hg.image_compact hD).measurableSet).mpr
    (integrableOn_const (C := C) h.ne)).mono'
      (hg.countZeros_measurable hD).aestronglyMeasurable (ae_of_all _ fun a => ?_)
  rw [Real.norm_of_nonneg (countZeros_nonneg _ _ _)]
  by_cases ha : a ∈ g '' D.set
  · simpa [ha] using hC a
  · simp [ha,hg.countZeros_zero hD ha]

lemma integral_count (hD : D.set ⊆ U) (μ : Measure ℂ) :
    ∫ a, countZeros g D a ∂μ = (nMass g μ D).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ <| countZeros_nonneg g D)
    (hg.countZeros_measurable hD).aestronglyMeasurable

lemma nMass_fin (hD : D.set ⊆ U) (h : μ (g '' D.set) < ∞) :
    nMass g μ D < ∞ :=
  (lintegral_ofReal_le_lintegral_enorm _).trans_lt (hg.integrable_count hD h).2

end Substitution

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
