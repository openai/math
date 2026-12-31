module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Overlap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.High
import OAI.NumberTheory.Langlands.Profile.FiberCrossing
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Law of mixed overlaps (one tangent and one profile)

The spots need not agree, just both in the same orbit. They are
x = tangent origin,
y = window origin.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Contact

open Analysis.Langlands

open _root_.MeasureTheory TimeGroup Filter Set _root_.Topology
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction (TimeGroup G) X] [ContinuousSMul (TimeGroup G) X]

structure MixedLaw (x y : X) (m : ℝ) (O : ℝ → ℝ → Profile G → Profile G → ℝ) : Prop where
  /-- Lower sampling, expressing packet containment. -/
  erode {A U E : Profile G} (her : Erodes A U E) {w t} (hA : A.mass ≤ w) (hE : E.mass ≤ w)
    (ht : 0 ≤ t) (ht' : t ≤ U.fiber x y) :
    O w t A E = t * (m * A.mass)
  /-- Upper bound at all times. -/
  bound {A B : Profile G} {w t} (hw : A.mass + B.mass ≤ w) (ht : 0 ≤ t) :
    O w t A B ≤ m * (A.crossing B).fiber x y
  length {A B : Profile G} {w} (hw : A.mass + B.mass ≤ w) :
    ∀ᶠ t in atTop, O w t A B = m * (A.crossing B).fiber x y

omit [CompactSpace G] [SecondCountableTopology G] in
lemma Erodes.right {A U E : Profile G} (h : Erodes A U E) (z : TimeGroup G) :
    Erodes A (U.right z) (E.right z) := by
  intro a u ha hu
  simpa only [Profile.right_apply,mul_assoc] using h a (u*z⁻¹) ha hu

omit [CompactSpace G] [SecondCountableTopology G] in
lemma Caps.right {A B U : Profile G} (h : Caps A B U) (z : TimeGroup G) :
    Caps A (B.right z) (U.right z) := by
  intro a u ha
  simpa only [Profile.right_apply,mul_assoc] using h a (u*z⁻¹) ha

variable [T2Space G]

open scoped Pointwise in
lemma exists_continuous_cap (A B : Profile G) :
    ∃ U : Profile G, Continuous U ∧ Caps A B U := by
  obtain ⟨a,ha,hA⟩ := A.isSignal.bdd_pos
  obtain ⟨b,hb,hB⟩ := B.isSignal.bdd_pos
  obtain ⟨c,hc⟩ := (A.hasCompactSupport.image continuous_scale).bddAbove
  obtain ⟨f,hf,_,hK,h01⟩ := exists_continuous_one_zero_of_isCompact
    (A.hasCompactSupport.inv.mul B.hasCompactSupport) isClosed_empty (by simp)
  let r := max c 0 * (a+b)
  have hr : 0 ≤ r := by unfold r; positivity
  let U : Profile G := ⟨fun z => r * f z,
    (IsSignal.of_continuous f.continuous hK).const_smul r,
    fun z => mul_nonneg hr (h01 z).1⟩
  refine ⟨U, continuous_const.mul f.continuous, ?_⟩
  intro x z hx hz
  have hxS := subset_tsupport _ hx.ne'
  have hzS := subset_tsupport _ hz.ne'
  have hfz : f z = 1 := hf ⟨x⁻¹,by simpa,_,hzS,inv_mul_cancel_left ..⟩
  change _ ≤ r * f z
  rw [hfz,mul_one]
  refine mul_le_mul ((hc (mem_image_of_mem _ hxS)).trans (le_max_left ..))
    (add_le_add ((Real.le_norm_self _).trans (hA _)) ((Real.le_norm_self _).trans (hB _)))
    (add_nonneg hx.le hz.le) (le_max_right ..)

variable {x y : X} {m p : ℝ} {μ : Measure (TimeGroup G)}
  {O M : ℝ → ℝ → Profile G → Profile G → ℝ}

lemma MixedLaw.move (h : MixedLaw x y m M) (hp : HasPeriod (stab G x) p) (z : TimeGroup G)
    (he : ∀ {w t} {A B : Profile G}, A.mass ≤ w → B.mass ≤ w → 0 ≤ t →
      O w t A B = M w t A (B.right z)) : MixedLaw (z • x) y m O where
  erode := by
    intro A U E her w t ha hb ht ht'
    rw [← Profile.fiber_right U _ hp] at ht'
    rw [he ha hb ht]
    exact h.erode (her.right z) ha (by simpa) ht ht'
  bound := by
    intro A B w t hw ht
    rw [he (by linarith [B.mass_nonneg]) (by linarith [A.mass_nonneg]) ht,
      ← Profile.fiber_right _ _ hp, ← Profile.crossing_right]
    exact h.bound (by simpa) ht
  length := by
    intro A B w hw
    filter_upwards [eventually_ge_atTop 0, h.length (show A.mass + (B.right z).mass ≤ w by simpa)]
      with t ht h
    rw [he (by linarith [B.mass_nonneg]) (by linarith [A.mass_nonneg]) ht,
      ← Profile.fiber_right _ _ hp, ← Profile.crossing_right, h]

theorem mixedLaw (h : OverlapLaw μ m O) (hh : High (stab G x) p μ) (hm : 0 ≤ m)
    (hn : ∀ {w t} {A B : Profile G}, A.mass ≤ w → B.mass ≤ w → 0 ≤ t → 0 ≤ M w t A B)
    (ht : ∀ {w t} {A B : Profile G}, A.mass ≤ w → B.mass ≤ w → 0 ≤ t →
      Tendsto (fun d : stab G x => O w t A (B.right d)) (highTime _)
        (𝓝 (M w t A B))) :
    MixedLaw x x m M := by
  have := high_neBot hh.period
  have key {A B : Profile G} {w : ℝ} (hw : A.mass + B.mass ≤ w) :
      (∀ t, 0 ≤ t → M w t A B ≤ m * (A.crossing B).fiber x x) ∧
      (∀ᶠ t in atTop, M w t A B = m * (A.crossing B).fiber x x) := by
    have ha : A.mass ≤ w := by linarith [B.mass_nonneg]
    have hb : B.mass ≤ w := by linarith [A.mass_nonneg]
    have hd : ∀ᶠ d : stab G x in highTime _,
        Disjoint (Function.support A) (Function.support (B.right d)) :=
      (eventually_disjoint A.hasCompactSupport B).mono fun _ hd =>
        hd.mono (subset_tsupport _) (subset_tsupport _)
    have hf : Tendsto (fun d : stab G x => ENNReal.ofReal m * (A.crossing (B.right d)).fee μ)
        (highTime _) (𝓝 (ENNReal.ofReal (m * (A.crossing B).fiber x x))) := by
      rw [ENNReal.ofReal_mul hm, Profile.fiber_self]
      simp_rw [Profile.crossing_right]
      exact ENNReal.Tendsto.const_mul (hh.tendsto_fee_right (A.continuous_crossing B))
        (.inr ENNReal.ofReal_ne_top)
    have hg := mul_nonneg hm ((A.crossing B).fiber_nonneg x x)
    constructor
    · intro t ht'
      rw [← ENNReal.ofReal_le_ofReal_iff hg]
      refine le_of_tendsto_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp (ht ha hb ht')) hf ?_
      filter_upwards [hd] with d hd
      rw [← h.length hd (w := w) (by simpa)]
      exact le_iSup₂_of_le t ht' le_rfl
    · obtain ⟨U,hu,hcap⟩ := exists_continuous_cap A B
      filter_upwards [eventually_gt_atTop (∫ d : stab G x, U d ∂beta _), eventually_gt_atTop 0]
        with t hlt ht'
      rw [← ENNReal.ofReal_eq_ofReal_iff (hn ha hb ht'.le) hg]
      refine tendsto_nhds_unique_of_eventuallyEq
        ((ENNReal.continuous_ofReal.tendsto _).comp (ht ha hb ht'.le)) hf ?_
      filter_upwards [hd, (hh.tendsto_fee_right hu).eventually
        (gt_mem_nhds ((ENNReal.ofReal_lt_ofReal_iff ht').mpr hlt))] with d hd hfee
      exact h.at_cap hd (hcap.right _) (by simpa) ht'.le hfee.le
  refine ⟨?_, fun hw => (key hw).1 _, fun hw => (key hw).2⟩
  intro A U E her w t ha hb ht' hfee
  rw [Profile.fiber_self] at hfee
  refine tendsto_nhds_unique_of_frequently_eq (ht ha hb ht') tendsto_const_nhds ?_
  exact (hh.frequently_le_fee_right U).mono fun d hd =>
    h.erode (her.right d) ha (by simpa) ht' ((ENNReal.ofReal_le_ofReal hfee).trans hd)

end OAI.NumberTheory.Langlands.FundamentalCurve.Contact
