module
public import OAI.NumberTheory.Beal.Profile.LogHaar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Radial profile at floor `a`. -/
structure Radial (a : ℝ) (f : ℝ → ℝ) : Prop where
  measurable : Measurable f
  le ⦃r : ℝ⦄ : 0 < r → a ≤ f r
  bdd : ∃ M, ∀ r : ℝ, 0 < r → f r ≤ M
  near : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r = a

/-- Radial profile equal to its floor off a compact range. -/
structure Window (a : ℝ) (f : ℝ → ℝ) : Prop extends Radial a f where
  far : ∀ᶠ r in atTop, f r = a

/-- A measurable frequency set in a compact range. -/
structure IsBand (s : Set ℝ) : Prop where
  measurable : MeasurableSet s
  lower : ∃ a : ℝ, 0 < a ∧ s ⊆ Ici a
  upper : ∃ b : ℝ, s ⊆ Iic b

variable {a b t : ℝ} {f g : ℝ → ℝ} {s : Set ℝ}

lemma Radial.const (a : ℝ) : Radial a (fun _ => a) :=
  ⟨measurable_const, fun _ _ => le_rfl, ⟨a, fun _ _ => le_rfl⟩, Eventually.of_forall (fun _ => rfl)⟩

lemma Window.const (a : ℝ) : Window a (fun _ => a) :=
  ⟨.const _, Eventually.of_forall (fun _ => rfl)⟩

lemma Radial.lower (hf : Radial a f) :
    ∃ l : ℝ, 0 < l ∧ ∀ r, 0 < r → r < l → f r = a := by
  obtain ⟨l, hl, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hf.near
  exact ⟨l, hl, fun _ hp hq => h ⟨hp, hq⟩⟩

lemma Radial.of_le (hf : Radial a f) (hg : Measurable g)
    (hl : ∀ r, 0 < r → a ≤ g r) (hu : ∀ r, 0 < r → g r ≤ f r) :
    Radial a g := by
  refine ⟨hg, hl, ?_, ?_⟩

  · obtain ⟨M, h⟩ := hf.bdd
    exact ⟨_, fun r hr => (hu r hr).trans (h r hr)⟩
  · filter_upwards [hf.near, self_mem_nhdsWithin] with r he hr
    exact ((hu r hr).trans_eq he).antisymm (hl r hr)

lemma Window.of_le (hf : Window a f) (hg : Measurable g)
    (hl : ∀ r, 0 < r → a ≤ g r) (hu : ∀ r, 0 < r → g r ≤ f r) :
    Window a g := by
  refine ⟨hf.toRadial.of_le hg hl hu, ?_⟩
  filter_upwards [hf.far, eventually_gt_atTop 0] with r he hr
  exact ((hu r hr).trans_eq he).antisymm (hl r hr)

/-- Stability under any monotone operation. -/
lemma Radial.map₂ (hf : Radial a f) (hg : Radial b g) {φ : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry φ))
    (h : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → φ x y ≤ φ x' y') :
    Radial (φ a b) (fun r => φ (f r) (g r)) := by
  refine ⟨hm.comp (hf.measurable.prodMk hg.measurable), fun _ hr => h (hf.le hr) (hg.le hr), ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hf.bdd
    obtain ⟨N, hN⟩ := hg.bdd
    exact ⟨_, fun r hr => h (hM r hr) (hN r hr)⟩
  · filter_upwards [hf.near, hg.near] with r he he'
    exact congrArg₂ φ he he'

lemma Window.map₂ (hf : Window a f) (hg : Window b g) {φ : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry φ))
    (h : ∀ {x x' y y'}, x ≤ x' → y ≤ y' → φ x y ≤ φ x' y') :
    Window (φ a b) (fun r => φ (f r) (g r)) := by
  refine ⟨hf.toRadial.map₂ hg.toRadial hm h, ?_⟩
  filter_upwards [hf.far, hg.far] with r he he'
  exact congrArg₂ φ he he'

lemma Radial.sup₂ (hf : Radial a f) (hg : Radial b g) :
    Radial (max a b) (fun r => max (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.max measurable_snd) max_le_max

lemma Radial.sup (hf : Radial a f) (hg : Radial a g) :
    Radial a (fun r => max (f r) (g r)) :=
  max_self a ▸ hf.sup₂ hg

lemma Radial.inf₂ (hf : Radial a f) (hg : Radial b g) :
    Radial (min a b) (fun r => min (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.min measurable_snd) min_le_min

lemma Radial.inf (hf : Radial a f) (hg : Radial a g) :
    Radial a (fun r => min (f r) (g r)) :=
  min_self a ▸ hf.inf₂ hg

lemma Window.sup₂ (hf : Window a f) (hg : Window b g) :
    Window (max a b) (fun r => max (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.max measurable_snd) max_le_max

lemma Window.sup (hf : Window a f) (hg : Window a g) :
    Window a (fun r => max (f r) (g r)) :=
  max_self a ▸ hf.sup₂ hg

lemma Window.inf₂ (hf : Window a f) (hg : Window b g) :
    Window (min a b) (fun r => min (f r) (g r)) :=
  hf.map₂ hg (measurable_fst.min measurable_snd) min_le_min

lemma Window.inf (hf : Window a f) (hg : Window a g) :
    Window a (fun r => min (f r) (g r)) :=
  min_self a ▸ hf.inf₂ hg

lemma Radial.raise (hf : Radial a f) (h : a ≤ b) :
    Radial b (fun r => max b (f r)) := by
  simpa only [max_eq_left h] using (Radial.const b).sup₂ hf

lemma Radial.add (hf : Radial a f) (hg : Radial b g) :
    Radial (a + b) (fun r => f r + g r) :=
  hf.map₂ (φ := (· + ·)) hg (measurable_fst.add measurable_snd) add_le_add

lemma Radial.shift (hf : Radial a f) (t : ℝ) :
    Radial (a + t) (fun r => f r + t) :=
  hf.add (.const _)

lemma Radial.const_mul (hf : Radial a f) (ht : 0 ≤ t) :
    Radial (t * a) (fun r => t * f r) :=
  hf.map₂ (φ := fun x _ => t * x) hf (measurable_const.mul measurable_fst)
    (fun h _ => mul_le_mul_of_nonneg_left h ht)

lemma Radial.tilt (hf : Radial a f) (ht : 0 ≤ t) :
    Radial a (fun r => max a (f r - t / r)) :=
  hf.of_le (measurable_const.max (hf.measurable.sub (measurable_const.div measurable_id')))
    (fun _ _ => le_max_left ..)
    (fun _ hr => max_le (hf.le hr) (sub_le_self _ (div_nonneg ht hr.le)))

lemma Window.raise (hf : Window a f) (h : a ≤ b) :
    Window b (fun r => max b (f r)) := by
  simpa only [max_eq_left h] using (Window.const b).sup₂ hf

lemma Window.add (hf : Window a f) (hg : Window b g) :
    Window (a + b) (fun r => f r + g r) :=
  hf.map₂ (φ := (· + ·)) hg (measurable_fst.add measurable_snd) add_le_add

lemma Window.shift (hf : Window a f) (t : ℝ) :
    Window (a + t) (fun r => f r + t) :=
  hf.add (.const _)

lemma Window.const_mul (hf : Window a f) (ht : 0 ≤ t) :
    Window (t * a) (fun r => t * f r) :=
  hf.map₂ (φ := fun x _ => t * x) hf (measurable_const.mul measurable_fst)
    (fun h _ => mul_le_mul_of_nonneg_left h ht)

lemma Window.tilt (hf : Window a f) (ht : 0 ≤ t) :
    Window a (fun r => max a (f r - t / r)) :=
  hf.of_le (measurable_const.max (hf.measurable.sub (measurable_const.div measurable_id')))
    (fun _ _ => le_max_left ..)
    (fun _ hr => max_le (hf.le hr) (sub_le_self _ (div_nonneg ht hr.le)))

lemma Radial.dilate (hf : Radial a f) (ht : 0 < t) :
    Radial a (fun r => f (t * r)) := by
  refine ⟨hf.measurable.comp (by fun_prop), fun _ hr => hf.le (mul_pos ht hr), ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hf.bdd
    exact ⟨_, fun _ hr => hM _ (mul_pos ht hr)⟩
  · have h : Tendsto (fun r => t * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · apply tendsto_nhdsWithin_of_tendsto_nhds
        simpa only [id_eq, mul_zero] using (@tendsto_id ℝ (𝓝 0)).const_mul t
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos ht hr
    exact h.eventually hf.near

lemma Window.dilate (hf : Window a f) (ht : 0 < t) :
    Window a (fun r => f (t * r)) :=
  ⟨hf.toRadial.dilate ht,
    (tendsto_id.const_mul_atTop ht).eventually hf.far⟩

lemma Radial.hinge (a b : ℝ) (ht : 0 < t) :
    Radial a (fun r => max a (b - t / r)) := by
  refine ⟨by fun_prop, fun _ _ => le_max_left .., ⟨max a b, ?_⟩, ?_⟩
  · exact fun _ hr => max_le_max_left _ (sub_le_self _ (div_nonneg ht.le hr.le))
  · have h : Tendsto (fun r => t / r) (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ht
    filter_upwards [h.eventually (eventually_ge_atTop (b - a))] with r hr
    exact max_eq_left (sub_le_comm.mpr hr)

open Classical in
/-- Height `t` on `s`, clipped below at `a`; height `a` elsewhere. -/
def rise (a t : ℝ) (s : Set ℝ) (r : ℝ) : ℝ :=
  if r ∈ s then max a t else a

lemma radial_rise (a t : ℝ) (hs : MeasurableSet s)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∉ s) : Radial a (rise a t s) := by
  classical
  refine ⟨Measurable.ite hs measurable_const measurable_const, ?_, ⟨max a t, ?_⟩, ?_⟩
  · intro r _; unfold rise; split <;> simp
  · intro r _; unfold rise; split <;> simp
  · filter_upwards [h] with r hr using ite_eq_right hr

lemma rise_of_mem (a t : ℝ) {r : ℝ} (h : r ∈ s) : rise a t s r = max a t :=
  ite_eq_left h

lemma rise_of_notMem (a t : ℝ) {r : ℝ} (h : r ∉ s) : rise a t s r = a :=
  ite_eq_right h

lemma integral_rise {μ : Measure ℝ} (hs : MeasurableSet s) :
    ∫ r, rise a t s r - a ∂μ = μ.real s * (max a t - a) := by
  have e : (fun r => rise a t s r - a) = s.indicator (fun _ => max a t - a) := by
    classical
    ext r; by_cases h : r ∈ s
    · rw [rise_of_mem _ _ h, indicator_of_mem h]
    · rw [rise_of_notMem _ _ h, indicator_of_notMem h, sub_self]
  rw [e, integral_indicator hs, setIntegral_const, smul_eq_mul]

lemma IsBand.pos (h : IsBand s) {r : ℝ} (hr : r ∈ s) : 0 < r := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  exact hl.trans_le (hl' hr)

lemma IsBand.compactRange (h : IsBand s) :
    ∃ l u, 0 < l ∧ l < u ∧ s ⊆ Icc l u := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  obtain ⟨u, hu⟩ := h.upper
  obtain ⟨v, hv⟩ := exists_gt (max l u)
  obtain ⟨hv₁, hv₂⟩ := max_lt_iff.mp hv
  exact ⟨l, v, hl, hv₁, fun _ hr => ⟨hl' hr, (hu hr).trans hv₂.le⟩⟩

lemma IsBand.mass_lt_top (h : IsBand s) : logHaar s < ∞ := by
  obtain ⟨l, u, hl, hlu, hsub⟩ := h.compactRange
  apply lt_of_le_of_lt (measure_mono hsub)
  rw [logHaar_Icc hl (hl.trans hlu)]
  exact ENNReal.ofReal_lt_top

lemma IsBand.subset {s' : Set ℝ} (h : IsBand s) (hs : s' ⊆ s)
    (hm : MeasurableSet s') : IsBand s' := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  obtain ⟨u, hu⟩ := h.upper
  exact ⟨hm, ⟨l, hl, hs.trans hl'⟩, ⟨u, hs.trans hu⟩⟩

lemma isBand_Icc (ha : 0 < a) (b : ℝ) : IsBand (Icc a b) :=
  ⟨measurableSet_Icc, ⟨a, ha, fun _ h => h.1⟩, ⟨b, fun _ h => h.2⟩⟩

lemma isBand_Ico (ha : 0 < a) (b : ℝ) : IsBand (Ico a b) :=
  (isBand_Icc ha b).subset Ico_subset_Icc_self measurableSet_Ico

lemma IsBand.empty : IsBand (∅ : Set ℝ) :=
  (isBand_Icc one_pos 1).subset (empty_subset _) (by simp)

lemma IsBand.near (h : IsBand s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∉ s := by
  obtain ⟨l, hl, hl'⟩ := h.lower
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with r hr
  exact fun hr' => not_lt.mpr (hl' hr') hr

lemma IsBand.far (h : IsBand s) : ∀ᶠ r in atTop, r ∉ s := by
  obtain ⟨u, hu⟩ := h.upper
  filter_upwards [eventually_gt_atTop u] with r hr
  exact fun hr' => not_lt.mpr (hu hr') hr

lemma IsBand.union {s' : Set ℝ} (h : IsBand s) (h' : IsBand s') :
    IsBand (s ∪ s') := by
  obtain ⟨l, hl, hls⟩ := h.lower
  obtain ⟨l', hl', hls'⟩ := h'.lower
  obtain ⟨u, hus⟩ := h.upper
  obtain ⟨u', hus'⟩ := h'.upper
  refine ⟨h.measurable.union h'.measurable, ⟨min l l', lt_min hl hl', ?_⟩, ⟨max u u', ?_⟩⟩
  · rintro _ (hr | hr)
    · exact mem_Ici.mpr <| (min_le_left _ _).trans (mem_Ici.mp (hls hr))
    · exact mem_Ici.mpr <| (min_le_right _ _).trans (mem_Ici.mp (hls' hr))
  · rintro _ (hr | hr)
    · exact mem_Iic.mpr <| le_trans (mem_Iic.mp (hus hr)) (le_max_left _ _)
    · exact mem_Iic.mpr <| le_trans (mem_Iic.mp (hus' hr)) (le_max_right _ _)

lemma IsBand.dilate (h : IsBand s) (ht : 0 < t) :
    IsBand ((fun r => t * r) ⁻¹' s) := by
  obtain ⟨l, hl, hls⟩ := h.lower
  obtain ⟨u, hus⟩ := h.upper
  exact ⟨h.measurable.preimage (by fun_prop), ⟨l / t, div_pos hl ht,
    fun _ h => (div_le_iff₀' ht).mpr (hls h)⟩, ⟨u / t, fun _ h => (le_div_iff₀' ht).mpr (hus h)⟩⟩

lemma IsBand.window_rise (h : IsBand s) (a t : ℝ) : Window a (rise a t s) :=
  ⟨radial_rise a t h.measurable h.near, h.far.mono fun _ hr => rise_of_notMem _ _ hr⟩

lemma IsBand.window (h : IsBand s) (hm : Measurable f)
    (hout : ∀ r, 0 < r → r ∉ s → f r = a)
    (hlo : ∀ r ∈ s, a ≤ f r) (M : ℝ) (hhi : ∀ r ∈ s, f r ≤ M) :
    Window a f := by
  apply (h.window_rise a M).of_le hm
  · intro r hr; by_cases hs : r ∈ s
    · exact hlo r hs
    · rw [hout r hr hs]
  · intro r hr; by_cases hs : r ∈ s
    · rw [rise_of_mem _ _ hs]; exact (hhi r hs).trans (le_max_right ..)
    · rw [hout r hr hs, rise_of_notMem _ _ hs]

lemma Window.band (hf : Window a f) : IsBand {r | 0 < r ∧ f r ≠ a} := by
  obtain ⟨l, hl, h⟩ := hf.toRadial.lower
  obtain ⟨u, h'⟩ := eventually_atTop.mp hf.far

  refine ⟨measurableSet_Ioi.inter (measurableSet_eq_fun hf.measurable measurable_const).compl,
    ⟨l, hl, fun r hr => ?_⟩, ⟨u, fun r hr => ?_⟩⟩
  · exact mem_Ici.mpr <| le_of_not_gt fun hr' => hr.2 (h r hr.1 hr')
  · exact mem_Iic.mpr <| le_of_not_gt fun hr' => hr.2 (h' r hr'.le)

lemma Radial.integrable_of_support (hf : Radial a f) {μ : Measure ℝ}
    (hp : ∀ᵐ r ∂μ, 0 < r) (hs : MeasurableSet s) (hμ : μ s < ∞)
    (hout : ∀ r, 0 < r → r ∉ s → f r = a) :
    Integrable (fun r => f r - a) μ := by
  obtain ⟨M, hM⟩ := hf.bdd
  have hint : Integrable (s.indicator (fun _ => M - a)) μ :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hμ.ne)
  apply hint.mono' (hf.measurable.sub measurable_const).aestronglyMeasurable
  filter_upwards [hp] with r hr
  rw [Pi.sub_apply, Real.norm_of_nonneg (sub_nonneg.mpr (hf.le hr))]
  by_cases h : r ∈ s
  · rw [indicator_of_mem h]
    exact sub_le_sub_right (hM r hr) a
  · rw [indicator_of_notMem h, hout r hr h, sub_self]

lemma Radial.integrable (hf : Radial a f) {μ : Measure ℝ}
    (hp : ∀ᵐ r ∂μ, 0 < r) (hμ : ∀ l, 0 < l → μ (Ici l) < ∞) :
    Integrable (fun r => f r - a) μ := by
  obtain ⟨l, hl, h⟩ := hf.lower
  exact hf.integrable_of_support hp measurableSet_Ici (hμ l hl)
    fun r hr hlo => h r hr (not_le.mp hlo)

lemma Window.logIntegrable (hf : Window a f) :
    Integrable (fun r => f r - a) logHaar :=
  hf.toRadial.integrable_of_support logHaar_ae_pos hf.band.measurable hf.band.mass_lt_top
    fun _ hr hlo => by_contra fun hh => hlo ⟨hr, hh⟩

lemma Radial.logIntegrable_sub (hf : Radial a f) (hg : Radial a g)
    (K : ℝ) (hk : ∀ r, 0 < r → |f r - g r| ≤ K / r) :
    Integrable (fun r => f r - g r) logHaar := by
  obtain ⟨l, hl, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.near.and hg.near)
  have hi : Integrable ((Ici l).indicator (fun r => K / r)) logHaar := by
    rw [integrable_indicator_iff measurableSet_Ici]
    simpa only [IntegrableOn, div_eq_mul_inv] using (logHaar_integrableOn_Ici_inv hl).const_mul K
  apply hi.mono' (hf.measurable.sub hg.measurable).aestronglyMeasurable
  filter_upwards [logHaar_ae_pos] with r hr
  rw [Pi.sub_apply, Real.norm_eq_abs]
  rcases lt_or_ge r l with hlo|hhi
  · obtain ⟨hf', hg'⟩ := h ⟨hr, hlo⟩
    rw [indicator_of_notMem (show r ∉ Ici l from hlo.not_ge), hf', hg', sub_self, abs_zero]
  · rw [indicator_of_mem (mem_Ici.mpr hhi)]
    exact hk r hr

end OAI.NumberTheory.Beal.Profile
