module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.SampleMeasure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic
import OAI.MeasureTheory.Langlands.InMeasureIntegral
import Mathlib.Topology.UrysohnsLemma

/-!
# Lifting the horizon law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace Sample

open Langlands

variable {α : Type*} [HasPrimeEvals α] {P : α}
variable {G : Type*} [MeasurableSpace G] {s : Sample P G} {scale : ℝ} {K : Set ℝ}

namespace IsMeasurable

variable {l : Filter ℝ}

/-- Asymptotic full measure on selected windows. -/
theorem eventually_weight (hs : s.IsMeasurable) (W : ℝ → Finset Nat.Primes)
    (p : PIndex P → Prop) :
    (∀ᶠ i in inMeasureFilter l (fun n => s.weight (W n)), p i) ↔
      ∀ᶠ i in inMeasureFilter l (fun _ => pBeta P),
        i.2 ∈ s.win (W i.1) → p i := by
  simp only [inMeasureFilter.eventually_iff, hs.weight_apply]
  have e (n : ℝ) : {q | ¬ p (n,q)} ∩ s.win (W n) =
      {q | ¬ (q ∈ s.win (W n) → p (n,q))} := by
    ext
    simp only [Set.mem_inter_iff, Set.mem_ofPred, Classical.not_imp]
    exact and_comm
  simp_rw [e]

theorem eventually_weight_iff (hs : s.IsMeasurable) (hl : l ≤ atTop) (hk : IsCompact K)
    (p : PIndex P → Prop) :
    (∀ᶠ i in inMeasureFilter l (fun n => s.weight (returnWindow n K)), p i) ↔
      ∀ γ : ReturnGerm P, γ.base.toFilter ≤ l → γ.Selected s →
        (∀ᶠ i in γ.filter, pTime i ∈ K) → ∀ᶠ i in γ.filter, p i := by
  rw [hs.eventually_weight]
  constructor
  · intro h γ hg hsel hw
    have he := h.filter_mono (γ.good.trans (inMeasureFilter.mono hg))
    unfold ReturnGerm.Selected at hsel
    filter_upwards [he, hsel, hw] with i hi hq ht
    exact hi ⟨hq, (mem_returnWindow hk.bddAbove).mpr ht⟩
  · intro h
    rw [inMeasureFilter.eventually_iff]
    simp only [Classical.not_imp]
    refine ReturnGerm.negligible hl (fun i =>
      i.2 ∈ s.win (returnWindow i.1 K) ∧ ¬ p i) hk
      (fun _ hi => (mem_returnWindow hk.bddAbove).mp hi.1.2) ?_
    intro γ hg _ hp
    have he := h γ hg (hp.mono fun _ hi => hi.1.1)
      (hp.mono fun _ hi => (mem_returnWindow hk.bddAbove).mp hi.1.2)
    obtain ⟨_,hi,hj⟩ := (he.and hp).exists
    exact hj.2 hi

variable [ProbEvals P]

theorem integrable_theta (hs : s.IsMeasurable)
    {f : TimeGroup G → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ z, ‖f z‖ ≤ C)
    (n : ℝ) (W : Finset Nat.Primes) :
    Integrable (fun q => f (s.theta (n,q))) (s.weight W) := by
  obtain ⟨C,hC⟩ := hb
  exact .of_bound (hf.comp (hs.measurable_theta n)).aestronglyMeasurable C
    (.of_forall fun _ => hC _)

theorem horizonSum_eq (hs : s.IsMeasurable) (hscale : 0 ≤ scale)
    {f : TimeGroup G → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ z, ‖f z‖ ≤ C)
    (hK : BddAbove K) (hsupp : ∀ z, f z ≠ 0 → z.1.toAdd ∈ K)
    (n : ℝ) :
    horizonSum (s.law scale) f n =
      scale * ∫ q, f (s.theta (n,q)) ∂s.weight (returnWindow n K) := by
  unfold horizonSum
  rw [tsum_eq_sum (s := returnWindow n K)]
  · rw [s.integral_weight (hs.integrable_theta hf hb n _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hm : Measurable (fun g => f (Multiplicative.ofAdd (logPrime p - n), g)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    rw [hs.law_eq_smul_map, integral_smul_measure, ENNReal.toReal_ofReal hscale, smul_eq_mul,
      integral_map (hs.measurable_h p).aemeasurable hm.aestronglyMeasurable]
    exact mul_left_comm ..
  · intro p hp
    have hz (g : G) : f (Multiplicative.ofAdd (logPrime p - n), g) = 0 := by
      by_contra h
      exact hp ((mem_returnWindow hK).mpr (hsupp _ h))
    simp only [hz, integral_zero, mul_zero]

end IsMeasurable

variable [TopologicalSpace G]

omit [MeasurableSpace G] in
private theorem exists_support {f : TimeGroup G → ℝ} (hf : HasCompactSupport f) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ z, f z ≠ 0 → z.1.toAdd ∈ K :=
  ⟨_, hf.image continuous_fst.toAdd, fun _ h =>
    ⟨_, subset_closure (show _ ∈ Function.support f from h), rfl⟩⟩

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable [ProbEvals P]

namespace IsHorizon

theorem tendsto_integral (hs : s.IsHorizon scale)
    {f : TimeGroup G → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hK : BddAbove K) (hsupp : ∀ z, f z ≠ 0 → z.1.toAdd ∈ K) :
    Tendsto (fun n => ∫ q, f (s.theta (n,q)) ∂s.weight (returnWindow n K)) atTop
      (𝓝 ((∫ z, f z ∂kappa G) / scale)) := by
  refine ((hs.horizon f hf hc).div_const scale).congr fun n => ?_
  rw [hs.toIsMeasurable.horizonSum_eq hs.pos.le hf.measurable
    (hc.exists_bound_of_continuous hf) hK hsupp n]
  exact mul_div_cancel_left₀ _ hs.pos.ne'

theorem eventually_weight_le (hs : s.IsHorizon scale) (hK : IsCompact K) :
    ∃ C, 0 < C ∧ ∀ᶠ n in atTop,
      (s.weight (returnWindow n K)).real Set.univ ≤ C := by
  have h : IsCompact ({x : Multiplicative ℝ | x.toAdd ∈ K} ×ˢ (Set.univ : Set G)) :=
    IsCompact.prod (show IsCompact ({x : Multiplicative ℝ | x.toAdd ∈ K}) from hK)
      isCompact_univ
  obtain ⟨f,hf,_,hc,hb⟩ :=
    exists_continuous_one_zero_of_isCompact h isClosed_empty (by simp)
  obtain ⟨J,hJ,hj⟩ := exists_support hc
  have hu := (hJ.union hK).bddAbove
  have ht := hs.tendsto_integral f.continuous hc hu (fun z hz => Or.inl (hj z hz))
  obtain ⟨C,hC⟩ := exists_gt (max ((∫ z, f z ∂kappa G) / scale) 0)
  refine ⟨C, (le_max_right _ _).trans_lt hC, ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds ((le_max_left _ _).trans_lt hC))] with n hn
  have hfi := hs.toIsMeasurable.integrable_theta f.continuous.measurable
    (hc.exists_bound_of_continuous f.continuous) n (returnWindow n (J ∪ K))
  have hm : s.weight (returnWindow n K) ≤ s.weight (returnWindow n (J ∪ K)) := by
    rw [hs.toIsMeasurable.weight_eq, hs.toIsMeasurable.weight_eq]
    refine Measure.restrict_mono_set _ fun q hq =>
      ⟨hq.1, (mem_returnWindow hu).mpr (Or.inr ((mem_returnWindow hK.bddAbove).mp hq.2))⟩
  calc
    _ = ∫ _q, (1 : ℝ) ∂s.weight (returnWindow n K) := by
      rw [integral_const, smul_eq_mul, mul_one]
    _ = ∫ q, f (s.theta (n,q)) ∂s.weight (returnWindow n K) := by
      refine integral_congr_ae ((hs.toIsMeasurable.ae_mem_win _).mono fun q hq => ?_)
      exact (hf (x := s.theta (n,q))
        ⟨(mem_returnWindow hK.bddAbove).mp hq.2, Set.mem_univ _⟩).symm
    _ ≤ _ := (integral_mono_measure hm (.of_forall fun _ => (hb _).1) hfi).trans
      (le_of_lt hn)

private theorem frequently (hs : s.IsHorizon scale)
    {u : Ultrafilter ℝ} (hu : u.toFilter ≤ atTop)
    (z : TimeGroup G) (S : Set (TimeGroup G)) (hS : S ∈ 𝓝 z) :
    ∃ᶠ i in inMeasureFilter u (fun _ => pBeta P), i.2 ∈ s.event ∧ s.theta i ∈ S := by
  obtain ⟨U,hU,hopen,hz⟩ := mem_nhds_iff.mp hS
  obtain ⟨f,hf,hf',hc,hb⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := z)) hopen.isClosed_compl (by simpa using hz)
  obtain ⟨K,hK,hsupp⟩ := exists_support hc
  have pos : 0 < (∫ z, f z ∂kappa G) / scale := by
    apply div_pos _ hs.pos
    have hz' : f z = 1 := hf (Set.mem_singleton z)
    exact f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc
      (fun _ => (hb _).1) (hz'.symm ▸ one_ne_zero)
  obtain ⟨ε,hε,hε'⟩ := exists_between pos
  intro hn
  let μ n := s.weight (returnWindow n K)
  have he : ∀ᶠ n in u.toFilter, ∫ q, f (s.theta (n,q)) ∂μ n ≤ ε := by
    refine inMeasureFilter.integral_upper (μ := μ) (f := fun i => f (s.theta i))
      (.of_forall fun _ => hs.toIsMeasurable.integrable_theta f.continuous.measurable
        (hc.exists_bound_of_continuous f.continuous) _ _)
      ?_ (.of_forall fun _ => .of_forall fun _ => (hb _).2) ?_ hε
    · obtain ⟨C,hC,hm⟩ := hs.eventually_weight_le hK
      exact ⟨C,hC,hm.filter_mono hu⟩
    · intro δ hd
      refine (hs.toIsMeasurable.eventually_weight _ _).mpr
        (hn.mono fun i hi hw => ?_)
      have hout : s.theta i ∈ Uᶜ := fun hz => hi ⟨hw.1,hU hz⟩
      exact (hf' hout).le.trans hd.le
  have ht := hs.tendsto_integral f.continuous hc hK.bddAbove hsupp
  exact hε'.not_ge (le_of_tendsto (ht.mono_left hu) he)

theorem exists_return [T2Space G] (hs : s.IsHorizon scale)
    (u : Ultrafilter ℝ) (hu : u.toFilter ≤ atTop)
    (z : TimeGroup G) :
    ∃ γ : ReturnGerm P, γ.base = u ∧ γ.Selected s ∧ γ.theta s = z := by
  obtain ⟨v,hv,hg,hsel,ht⟩ := inMeasureFilter.exists_ultra (hs.frequently hu z)
  have ht' : Tendsto (pTime (P := P)) v.toFilter (𝓝 z.1.toAdd) :=
    ((continuous_fst.toAdd).tendsto z).comp (f := s.theta) ht
  have hv' : Tendsto Prod.fst v.toFilter atTop :=
    show (v.map Prod.fst).toFilter ≤ _ from hv.symm ▸ hu
  let γ : ReturnGerm P := ⟨v,hv',_,ht',hg⟩
  exact ⟨γ,hv,hsel,tendsto_nhds_unique (γ.tendsto_theta s) ht⟩

/-- Integration rule: if a bounded-above observable has nonpositive
limsup at every germ in the window, the limsup of its integrals is
nonpositive. Can apply to a difference against a continuous test on the
motion; use `tendsto_integral` to evaluate the latter integrals. -/
theorem integral_upper (hs : s.IsHorizon scale)
    {l : Filter ℝ} (hl : l ≤ atTop) (hk : IsCompact K) {f : PIndex P → ℝ}
    (hi : ∀ᶠ n in l,
      Integrable (fun q => f (n,q)) (s.weight (returnWindow n K)))
    {B : ℝ} (hb : ∀ᶠ n in l,
      ∀ᵐ q ∂s.weight (returnWindow n K), f (n,q) ≤ B)
    (h : ∀ γ : ReturnGerm P, γ.base.toFilter ≤ l → γ.Selected s →
      (∀ᶠ i in γ.filter, pTime i ∈ K) →
        ∀ δ : ℝ, 0 < δ → ∀ᶠ i in γ.filter, f i ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∫ q, f (n,q) ∂s.weight (returnWindow n K) ≤ ε := by
  obtain ⟨C,hC,hm⟩ := hs.eventually_weight_le hk
  refine inMeasureFilter.integral_upper (μ := fun n => s.weight (returnWindow n K))
    (f := f) hi ⟨C,hC,hm.filter_mono hl⟩ hb ?_ hε
  exact fun δ hd => (hs.toIsMeasurable.eventually_weight_iff hl hk _).mpr
    fun γ hg hs hw => h γ hg hs hw δ hd

end IsHorizon

end Sample

namespace ReturnGerm

variable {α : Type*} [HasPrimeEvals α] {P : α}
variable {G : Type*} [MeasurableSpace G] {s : Sample P G}

theorem filter_le_weight (hs : s.IsMeasurable)
    (γ : ReturnGerm P) {l : Filter ℝ} (hl : γ.base.toFilter ≤ l)
    {W : ℝ → Finset Nat.Primes}
    (hw : ∀ᶠ i in γ.filter, i.2 ∈ s.win (W i.1)) :
    γ.filter ≤ inMeasureFilter l (fun n => s.weight (W n)) := by
  intro S hS
  have he := (hs.eventually_weight W (fun i => i ∈ S)).mp hS
  exact hw.mp (he.filter_mono (γ.good.trans (inMeasureFilter.mono hl)))

theorem tendsto_zero_of_integral [ProbEvals P] (γ : ReturnGerm P)
    (hs : s.IsMeasurable) (hsel : γ.Selected s)
    {K : Set ℝ} (hK : BddAbove K) (hw : ∀ᶠ i in γ.filter, pTime i ∈ K)
    {f : PIndex P → ℝ}
    (hi : ∀ᶠ n in γ.base.toFilter,
      Integrable (fun q => f (n,q)) (s.weight (returnWindow n K)))
    (hp : ∀ᶠ n in γ.base.toFilter,
      ∀ᵐ q ∂s.weight (returnWindow n K), 0 ≤ f (n,q))
    (h : Tendsto (fun n => ∫ q, f (n,q) ∂s.weight (returnWindow n K))
      γ.base.toFilter (𝓝 0)) :
    Tendsto f γ.filter (𝓝 0) := by
  refine (inMeasureFilter.tendsto_zero (μ := fun n => s.weight (returnWindow n K))
    (f := f) hi hp h).mono_left (γ.filter_le_weight hs le_rfl ?_)
  unfold Selected at hsel
  filter_upwards [hsel,hw] with _ he ht
  exact ⟨he,(mem_returnWindow hK).mpr ht⟩

end ReturnGerm
end OAI.NumberTheory.Langlands.ArithmeticIntersections
