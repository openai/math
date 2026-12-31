module

public import OAI.MeasureTheory.Langlands.WeakScaled

/-!
# Integral calculus for scaled weak convergence

* Integral lower bound on nonnegative continuous tests, with integrability condition.
* Convergence also for continuous tests asymptotically dominated by nonnegative tests with
  converging integrals, allowing an arbitrarily small multiple of a test with just bounded
  integrals (`subsidy`).
-/

@[expose] public section

open BoundedContinuousFunction MeasureTheory Filter Topology

namespace OAI.MeasureTheory.Langlands.WeakScaled

variable {I X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X]
  {l : Filter I} {c : I → ℝ} {μ : I → Measure X} {ν : Measure X}
  [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν]
  {f g q : X → ℝ}

lemma integral_bcf (h : WeakScaled l c μ ν) (f : X →ᵇ ℝ) :
    Tendsto (fun i => c i * ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν)) := by
  have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto f
  refine ht.congr' ?_
  filter_upwards [h.nonneg] with i hi
  change (∫ x, f x ∂((c i).toNNReal • μ i)) = _
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hi]

lemma integral_const (h : WeakScaled l c μ ν) (a : ℝ) :
    Tendsto (fun i => c i * ∫ _, a ∂(μ i)) l (𝓝 (∫ _, a ∂ν)) :=
  h.integral_bcf (const _ a)

lemma lower (h : WeakScaled l c μ ν)
    (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) (hi : ∀ i, Integrable f (μ i)) {r : ℝ}
    (hr : ∃ᶠ i in l, c i * (∫ x, f x ∂(μ i)) ≤ r) :
    Integrable f ν ∧ (∫ x, f x ∂ν) ≤ r := by
  have hn' (n : ℕ) (x) : 0 ≤ min (f x) (n : ℝ) := le_min (hn x) (Nat.cast_nonneg _)
  let b (n : ℕ) := ofNormedAddCommGroup (fun x => min (f x) n) (hc.min continuous_const) n
    (fun x => by rw [Real.norm_of_nonneg (hn' n x)]; exact min_le_right ..)
  have le (n : ℕ) : (∫ x, b n x ∂ν) ≤ r := by
    apply le_of_tendsto_of_frequently (h.integral_bcf (b n))
    exact (hr.and_eventually h.nonneg).mono fun i hi' =>
      (mul_le_mul_of_nonneg_left
        (integral_mono ((b n).integrable _) (hi i) (fun _ => min_le_left ..)) hi'.2).trans hi'.1
  have rr : 0 ≤ r := le_trans (integral_nonneg (hn' 0)) (le 0)
  have bound : (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ≤ ENNReal.ofReal r := by
    calc
      _ ≤ ∫⁻ x, ⨆ n, ENNReal.ofReal (b n x) ∂ν := by
        apply lintegral_mono
        intro x
        obtain ⟨n, hn⟩ := exists_nat_gt (f x)
        exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn.le))
      _ ≤ _ := by
        rw [lintegral_iSup]
        · refine iSup_le fun n => ?_
          rw [← ofReal_integral_eq_lintegral_ofReal ((b n).integrable _) (.of_forall (hn' n))]
          exact ENNReal.ofReal_le_ofReal (le n)
        · exact fun n => (b n).continuous.measurable.ennreal_ofReal
        · exact fun _ _ h x =>
            ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h))
  have fit : Integrable f ν :=
    ⟨hc.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall hn)).mpr (bound.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal fit (.of_forall hn)] at bound
  exact ⟨fit, (ENNReal.ofReal_le_ofReal_iff rr).mp bound⟩

lemma lower_eventually (h : WeakScaled l c μ ν)
    (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) (hi : ∀ i, Integrable f (μ i)) {r : ℝ}
    (hr : r < ∫ x, f x ∂ν) :
    ∀ᶠ i in l, r < c i * ∫ x, f x ∂(μ i) := by
  by_contra! he
  exact hr.not_ge (h.lower hc hn hi he).2

structure Weight (μ : I → Measure X) (ν : Measure X) (g : X → ℝ) : Prop where
  continuous : Continuous g
  nonneg : ∀ x, 0 ≤ g x
  integ : ∀ i, Integrable g (μ i)
  integ_lim : Integrable g ν

omit [OpensMeasurableSpace X] [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν] in
lemma Weight.add (g' : Weight μ ν g) (q' : Weight μ ν q) :
    Weight μ ν (fun x => g x + q x) where
  continuous := g'.continuous.add q'.continuous
  nonneg x := add_nonneg (g'.nonneg x) (q'.nonneg x)
  integ i := (g'.integ i).add (q'.integ i)
  integ_lim := g'.integ_lim.add q'.integ_lim

omit [OpensMeasurableSpace X] in
lemma Weight.one : Weight μ ν (fun _ => 1) where
  continuous := continuous_const
  nonneg _ := zero_le_one
  integ _ := integrable_const _
  integ_lim := integrable_const _

private lemma subsidy_upper (h : WeakScaled l c μ ν)
    (g' : Weight μ ν g)
    (gb : ∃ B : ℝ, ∀ᶠ i in l, c i * (∫ x, g x ∂(μ i)) ≤ B)
    (q' : Weight μ ν q)
    (qt : Tendsto (fun i => c i * ∫ x, q x ∂(μ i)) l (𝓝 (∫ x, q x ∂ν)))
    (hc : Continuous f)
    (hi : ∀ i, Integrable f (μ i)) (hi' : Integrable f ν)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x, f x ≤ C * q x + ε * g x)
    {r : ℝ} (hr : (∫ x, f x ∂ν) < r) :
    ∀ᶠ i in l, c i * (∫ x, f x ∂(μ i)) < r := by
  obtain ⟨B, hb⟩ := gb
  obtain ⟨ε, hε, hsmall⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * B < r - ∫ x, f x ∂ν := by
    have ht : Tendsto (fun ε => ε * B) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const B :
        Tendsto (fun ε => id ε * B) (𝓝[>] (0:ℝ)) (𝓝 (0*B)))
    exact (eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds (sub_pos.mpr hr)))).exists
  obtain ⟨C, hC⟩ := hd ε hε
  let p (x) := C * q x + ε * g x - f x
  have eqn (m : Measure X) (fq : Integrable q m) (fg : Integrable g m)
      (ff : Integrable f m) :
      (∫ x, p x ∂m) = C * (∫ x, q x ∂m) + ε * (∫ x, g x ∂m) - ∫ x, f x ∂m := by
    unfold p
    have : Integrable (fun x => C * q x + ε * g x) m := (fq.const_mul C).add (fg.const_mul ε)
    rw [integral_sub this ff,
      integral_add (fq.const_mul C) (fg.const_mul ε),
      integral_const_mul, integral_const_mul]
  have gap : C * (∫ x, q x ∂ν) + ε * B - r < ∫ x, p x ∂ν := by
    rw [eqn _ q'.integ_lim g'.integ_lim hi']
    have : 0 ≤ ε * (∫ x, g x ∂ν) := mul_nonneg hε.le (integral_nonneg g'.nonneg)
    linarith only [this, hsmall]
  obtain ⟨s, hs, hs'⟩ := exists_between gap
  have lp := h.lower_eventually
    (((continuous_const.mul q'.continuous).add (continuous_const.mul g'.continuous)).sub hc)
    (fun x => sub_nonneg.mpr (hC x))
    (fun i => (((q'.integ i).const_mul C).add ((g'.integ i).const_mul ε)).sub (hi i))
    hs'
  have uq := (((qt.const_mul C).add_const (ε * B)).sub_const r).eventually (gt_mem_nhds hs)
  filter_upwards [lp, uq, hb] with i hpi hqi hbi
  change s < c i * (∫ x, p x ∂(μ i)) at hpi
  change C * (c i * _) + ε * B - r < s at hqi
  rw [eqn _ (q'.integ i) (g'.integ i) (hi i)] at hpi
  linarith only [hpi, hqi, mul_le_mul_of_nonneg_left hbi hε.le]

lemma subsidy (h : WeakScaled l c μ ν)
    (g' : Weight μ ν g)
    (gb : ∃ B : ℝ, ∀ᶠ i in l, c i * (∫ x, g x ∂(μ i)) ≤ B)
    (q' : Weight μ ν q)
    (qt : Tendsto (fun i => c i * ∫ x, q x ∂(μ i)) l (𝓝 (∫ x, q x ∂ν)))
    (hc : Continuous f)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x, |f x| ≤ C * q x + ε * g x) :
    Tendsto (fun i => c i * ∫ x, f x ∂(μ i)) l (𝓝 (∫ x, f x ∂ν)) := by
  have integrable {m : Measure X} (fq : Integrable q m) (fg : Integrable g m) : Integrable f m := by
    obtain ⟨C, hC⟩ := hd 1 one_pos
    exact ((fq.const_mul C).add (fg.const_mul 1)).mono' hc.aestronglyMeasurable
      (.of_forall fun x => (Real.norm_eq_abs _).le.trans (hC x))
  have hi (i) := integrable (q'.integ i) (g'.integ i)
  have hi' := integrable q'.integ_lim g'.integ_lim
  apply tendsto_order.2
  constructor
  · intro r hr
    have neg_bound (ε) (hε : 0 < ε) : ∃ C, ∀ x, - f x ≤ C * q x + ε * g x := by
      obtain ⟨C,hC⟩ := hd ε hε
      exact ⟨C, fun x => (neg_le_abs _).trans (hC x)⟩
    have he := h.subsidy_upper g' gb q' qt (f := fun x => - f x)
      hc.neg (fun i => (hi i).neg) hi'.neg neg_bound (r := -r) (by
        rw [integral_neg]
        exact neg_lt_neg hr)
    simpa only [integral_neg, mul_neg, neg_lt_neg_iff] using he
  · intro r hr
    refine h.subsidy_upper g' gb q' qt hc hi hi' ?_ hr
    intro ε hε
    obtain ⟨C,hC⟩ := hd ε hε
    exact ⟨C, fun x => (le_abs_self _).trans (hC x)⟩

end OAI.MeasureTheory.Langlands.WeakScaled
