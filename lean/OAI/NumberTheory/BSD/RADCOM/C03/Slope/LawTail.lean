module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv

/-!
# Open and closed upper tails, quantiles
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SLaw
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable (a b : SLaw) {s t : ℝ}

lemma Ici_antitone : Antitone (fun t ↦ a.μ.real (Ici t)) :=
  fun _ _ h ↦ measureReal_mono (Ici_subset_Ici.mpr h)
lemma Ioi_antitone : Antitone (fun t ↦ a.μ.real (Ioi t)) :=
  fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h)
lemma Ioi_le_Ici (t) : a.μ.real (Ioi t) ≤ a.μ.real (Ici t) :=
  measureReal_mono Ioi_subset_Ici_self
lemma Ici_le_Ioi (h : s < t) : a.μ.real (Ici t) ≤ a.μ.real (Ioi s) :=
  measureReal_mono (Ici_subset_Ioi.mpr h)

private lemma real_tendsto {ι : Type*} {S : ι → Set ℝ} {T : Set ℝ}
    {l : Filter ι} [l.IsCountablyGenerated]
    (hS : ∀ i, MeasurableSet (S i)) (hT : MeasurableSet T)
    (h : ∀ x, ∀ᶠ i in l, x ∈ S i ↔ x ∈ T) :
    Tendsto (fun i ↦ a.μ.real (S i)) l (𝓝 (a.μ.real T)) := by
  classical
  suffices Tendsto (fun i ↦ ∫ x, (S i).indicator (fun _ ↦ (1 : ℝ)) x ∂a.μ)
      l (𝓝 (∫ x, T.indicator (fun _ ↦ (1 : ℝ)) x ∂a.μ)) by
    simpa only [integral_indicator_const _ (hS _), integral_indicator_const _ hT,
      smul_eq_mul, mul_one] using this
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (.of_forall fun i ↦ aestronglyMeasurable_const.indicator (hS i))
    _ (integrable_const _)
  · filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [h x] with i hi
    simp only [indicator_apply, hi]
  · filter_upwards with i
    filter_upwards with x
    rw [indicator_apply]
    split <;> simp

lemma Ici_left (t) :
    Tendsto (fun s ↦ a.μ.real (Ici s)) (𝓝[<] t) (𝓝 (a.μ.real (Ici t))) := by
  apply a.real_tendsto (fun _ ↦ measurableSet_Ici) measurableSet_Ici
  intro x
  rcases lt_or_ge x t with h|h
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds h)] with s hs
    exact iff_of_false hs.not_ge h.not_ge
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_true (le_trans (le_of_lt hs) h) h

lemma Ioi_left (t) :
    Tendsto (fun s ↦ a.μ.real (Ioi s)) (𝓝[<] t) (𝓝 (a.μ.real (Ici t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (a.Ici_left t)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact a.Ici_le_Ioi hs)
    (.of_forall a.Ioi_le_Ici)

lemma Ioi_right (t) :
    Tendsto (fun s ↦ a.μ.real (Ioi s)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) := by
  apply a.real_tendsto (fun _ ↦ measurableSet_Ioi) measurableSet_Ioi
  intro x
  rcases lt_or_ge t x with h|h
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds h)] with s hs
    exact iff_of_true hs h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_false (lt_of_le_of_lt h hs).not_gt h.not_gt

lemma Ici_right (t) :
    Tendsto (fun s ↦ a.μ.real (Ici s)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (a.Ioi_right t) tendsto_const_nhds
    (.of_forall a.Ioi_le_Ici)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact a.Ici_le_Ioi hs)

lemma call_secant_right (t) :
    Tendsto (fun s ↦ (a.call t - a.call s) / (s - t)) (𝓝[>] t) (𝓝 (a.μ.real (Ioi t))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (a.Ici_right t) tendsto_const_nhds
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (a.call_secant hs).1)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (a.call_secant hs).2)

lemma Ici_atTop : Tendsto (fun s ↦ a.μ.real (Ici s)) atTop (𝓝 0) := by
  rw [← measureReal_empty (μ := a.μ)]
  apply a.real_tendsto (fun _ ↦ measurableSet_Ici) MeasurableSet.empty
  intro x
  filter_upwards [eventually_gt_atTop x] with t ht
  exact iff_of_false ht.not_ge (notMem_empty _)

lemma Ioi_atBot : Tendsto (fun s ↦ a.μ.real (Ioi s)) atBot (𝓝 a.mass) := by
  apply a.real_tendsto (fun _ ↦ measurableSet_Ioi) MeasurableSet.univ
  intro x
  filter_upwards [eventually_lt_atBot x] with t ht
  exact iff_of_true ht (mem_univ _)

lemma Ioi_atTop : Tendsto (fun s ↦ a.μ.real (Ioi s)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a.Ici_atTop
    (fun _ ↦ measureReal_nonneg) a.Ioi_le_Ici
lemma Ici_atBot : Tendsto (fun s ↦ a.μ.real (Ici s)) atBot (𝓝 a.mass) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le a.Ioi_atBot tendsto_const_nhds
    a.Ioi_le_Ici (fun _ ↦ a.measureReal_le_mass _)

lemma Ici_eq_Ioi_iff (t) : a.μ.real (Ici t) = a.μ.real (Ioi t) ↔ a.μ {t} = 0 := by
  rw [← sub_eq_zero, ← measureReal_sdiff Ioi_subset_Ici_self measurableSet_Ioi,
    measureReal_eq_zero_iff, show Ici t \ Ioi t = {t} by ext; simp]

lemma countable_atoms : {t | a.μ {t} ≠ 0}.Countable := by
  simp only [← pos_iff_ne_zero]
  apply Measure.countable_meas_pos_of_disjoint_iUnion (fun _ ↦ measurableSet_singleton _)
  intro s t h
  exact disjoint_singleton.mpr h

lemma dense_no_atom : Dense {t | a.μ {t} = 0} := by
  exact Measure.dense_of_ae (μ := volume) (ae_iff.mpr (a.countable_atoms.measure_zero volume))

lemma Iic_eq (t) : a.μ.real (Iic t) = a.mass - a.μ.real (Ioi t) := by
  rw [← compl_Ioi, measureReal_compl measurableSet_Ioi]; rfl
lemma Iio_eq (t) : a.μ.real (Iio t) = a.mass - a.μ.real (Ici t) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici]; rfl

lemma Ici_reflect (t) : a.reflect.μ.real (Ici t) = a.mass - a.μ.real (Ioi (-t)) := by
  rw [μ_reflect, Measure.real, Measure.map_apply measurable_neg measurableSet_Ici, ← Iic_eq]
  simp [Measure.real]
lemma Ioi_reflect (t) : a.reflect.μ.real (Ioi t) = a.mass - a.μ.real (Ici (-t)) := by
  rw [μ_reflect, Measure.real, Measure.map_apply measurable_neg measurableSet_Ioi, ← Iio_eq]
  simp [Measure.real]

lemma upper_iff_Ioi (t) : a.Upper t ↔ a.μ.real (Ioi t) = 0 := by
  rw [Upper, ae_iff, measureReal_eq_zero_iff]; simp [Ioi]
lemma lower_iff_Ici (t) : a.Lower t ↔ a.μ.real (Ici t) = a.mass := by
  rw [eq_comm, ← sub_eq_zero, ← Iio_eq, measureReal_eq_zero_iff, Lower, ae_iff]; simp [Iio]

lemma Ici_shift (s t) : (a.shift s).μ.real (Ici t) = a.μ.real (Ici (t - s)) := by
  rw [μ_shift, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ici]
  simp [Measure.real]
lemma Ioi_shift (s t) : (a.shift s).μ.real (Ioi t) = a.μ.real (Ioi (t - s)) := by
  rw [μ_shift, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  simp [Measure.real]

/-! ### Quantiles -/

variable {r : ℝ}

lemma le_quant_iff (hr : r ∈ Ioo 0 a.mass) :
    t ≤ a.quant r ↔ r ≤ a.μ.real (Ici t) := by
  rw [quant, ite_eq_left (mem_Ioo.mp hr)]
  let S := {t | r ≤ a.μ.real (Ici t)}
  have hne : S.Nonempty := by
    obtain ⟨t,h⟩ := (a.Ici_atBot.eventually (eventually_gt_nhds hr.2)).exists
    exact ⟨t,h.le⟩
  have hb : BddAbove S := by
    obtain ⟨t,h⟩ := (a.Ici_atTop.eventually (eventually_lt_nhds hr.1)).exists
    exact ⟨t, fun _ hs ↦ le_of_not_ge fun h' ↦ h.not_ge (le_trans hs (a.Ici_antitone h'))⟩
  refine ⟨fun ht ↦ ?_, fun ht ↦ le_csSup hb ht⟩
  apply ge_of_tendsto (a.Ici_left t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨u, hu, hsu⟩ := exists_lt_of_lt_csSup hne (lt_of_lt_of_le hs ht)
  exact le_trans hu (a.Ici_antitone hsu.le)

lemma quant_lt_iff (hr : r ∈ Ioo 0 a.mass) :
    a.quant r < t ↔ a.μ.real (Ici t) < r := by
  rw [← not_le, a.le_quant_iff hr, not_le]

lemma quant_antitone : AntitoneOn a.quant (Ioo 0 a.mass) :=
  fun _ hr _ hs hrs ↦ (a.le_quant_iff hr).mpr (hrs.trans ((a.le_quant_iff hs).mp le_rfl))

lemma quant_mem (hr : r ∈ Ioo 0 a.mass) :
    r ∈ Icc (a.μ.real (Ioi (a.quant r))) (a.μ.real (Ici (a.quant r))) := by
  refine ⟨le_of_tendsto (a.Ici_right _) ?_, (a.le_quant_iff hr).mp le_rfl⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ((a.quant_lt_iff hr).mp hs).le

lemma quant_of_notMem (hr : r ∉ Ioo 0 a.mass) : a.quant r = 0 :=
  ite_eq_right (mt mem_Ioo.mpr hr)

lemma quant_left (hr : r ∈ Ioo 0 a.mass) :
    Tendsto a.quant (𝓝[<] r) (𝓝 (a.quant r)) := by
  have ev : Ioo 0 a.mass ∈ 𝓝[<] r := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hr)
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [ev, self_mem_nhdsWithin] with s hs hsr
    exact hb.trans_le (a.quant_antitone hs hr (le_of_lt hsr))
  · intro b hb
    have h := eventually_gt_nhds ((a.quant_lt_iff hr).mp hb)
    filter_upwards [ev, eventually_nhdsWithin_of_eventually_nhds h] with s hs hs'
    exact (a.quant_lt_iff hs).mpr hs'

lemma quant_measurable : Measurable a.quant := by
  apply measurable_of_restrict_of_restrict_compl (s := Ioo 0 a.mass) measurableSet_Ioo
  · exact Antitone.measurable (fun x y ↦ a.quant_antitone x.property y.property)
  · rw [show (Ioo 0 a.mass)ᶜ.domRestrict a.quant = (fun _ ↦ 0)
        from funext fun x ↦ a.quant_of_notMem x.property]
    exact measurable_const

lemma map_quant : (volume.restrict (Ioo 0 a.mass)).map a.quant = a.μ := by
  apply Measure.ext_of_Ici
  intro t
  rw [Measure.map_apply a.quant_measurable measurableSet_Ici,
    Measure.restrict_apply (a.quant_measurable measurableSet_Ici)]
  calc
    _ = volume (Ioc 0 (a.μ.real (Ici t))) := by
      apply measure_congr
      filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := 0) (b := a.mass)] with r hr
      change (r ∈ Ioo 0 a.mass) = (r ∈ Ioc 0 a.mass) at hr
      change (t ≤ a.quant r ∧ r ∈ Ioo 0 a.mass) = (r ∈ Ioc _ _)
      apply propext
      refine ⟨fun h ↦ ⟨h.2.1,(a.le_quant_iff h.2).mp h.1⟩, fun h ↦ ?_⟩
      have hr' : r ∈ Ioo 0 a.mass := hr.mpr ⟨h.1,h.2.trans (a.measureReal_le_mass _)⟩
      exact ⟨(a.le_quant_iff hr').mpr h.2,hr'⟩
    _ = _ := by rw [Real.volume_Ioc, sub_zero, ofReal_measureReal]

lemma integral_quant {f : ℝ → ℝ} (hf : Integrable f a.μ) :
    (∫ r in Ioo 0 a.mass, f (a.quant r)) = ∫ x, f x ∂a.μ := by
  rw [← integral_map a.quant_measurable.aemeasurable _, map_quant]
  rw [map_quant]; exact hf.1

lemma integrable_quant {f : ℝ → ℝ} (hf : Integrable f a.μ) :
    Integrable (fun r ↦ f (a.quant r)) (volume.restrict (Ioo 0 a.mass)) := by
  rw [← a.map_quant] at hf
  exact (integrable_map_measure hf.1 a.quant_measurable.aemeasurable).mp hf

lemma quant_int_on : Integrable a.quant (volume.restrict (Ioo 0 a.mass)) :=
  a.integrable_quant a.integrable

lemma quant_int : Integrable a.quant volume := by
  have h : (Ioo 0 a.mass).indicator a.quant = a.quant := by
    funext r; by_cases hr : r ∈ Ioo 0 a.mass
    · exact indicator_of_mem hr _
    · rw [indicator_of_notMem hr, a.quant_of_notMem hr]
  rw [← h]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr a.quant_int_on

lemma integral_quant_full {f : ℝ → ℝ} (hf : Integrable f a.μ) (h0 : f 0 = 0) :
    (∫ r, f (a.quant r)) = ∫ x, f x ∂a.μ := by
  rw [← a.integral_quant hf]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr; rw [a.quant_of_notMem hr, h0]

lemma integral_quant_eq : (∫ r, a.quant r) = a.moment :=
  a.integral_quant_full a.integrable rfl

lemma integral_abs_quant_eq : (∫ r, |a.quant r|) = a.dev 0 := by
  rw [a.integral_quant_full a.integrable.abs (by simp)]
  simp [dev]

lemma quant_shift (hr : r ∈ Ioo 0 a.mass) (t) :
    (a.shift t).quant r = a.quant r + t := by
  apply eq_of_forall_le_iff
  intro x
  rw [(a.shift t).le_quant_iff (by simpa), Ici_shift,
    ← a.le_quant_iff hr, sub_le_iff_le_add]

variable {a b}

lemma Upper.quant (h : a.Upper t) (hr : r ∈ Ioo 0 a.mass) : a.quant r ≤ t := by
  by_contra! hh
  have hle := (a.quant_mem hr).2.trans (a.Ici_le_Ioi hh)
  rw [(a.upper_iff_Ioi _).mp h] at hle
  exact hr.1.not_ge hle
lemma Lower.quant (h : a.Lower t) (hr : r ∈ Ioo 0 a.mass) : t ≤ a.quant r := by
  rw [a.le_quant_iff hr, (a.lower_iff_Ici _).mp h]
  exact hr.2.le

lemma TailLE.mass (h : a.TailLE b) : a.mass ≤ b.mass :=
  le_of_tendsto_of_tendsto' a.Ici_atBot b.Ici_atBot h
lemma TailLE.Ioi (h : a.TailLE b) (t) : a.μ.real (Ioi t) ≤ b.μ.real (Ioi t) :=
  le_of_tendsto_of_tendsto' (a.Ici_right t) (b.Ici_right t) h
lemma tailLE_iff_Ioi : a.TailLE b ↔ ∀ t, a.μ.real (Ioi t) ≤ b.μ.real (Ioi t) :=
  ⟨TailLE.Ioi, fun h t ↦ le_of_tendsto_of_tendsto' (a.Ioi_left t) (b.Ioi_left t) h⟩

lemma tailLE_of_lt
    (h : ∀ s t, s < t → a.μ.real (Ioi t) ≤ b.μ.real (Ici s)) : a.TailLE b := by
  intro t
  apply ge_of_tendsto (b.Ici_left t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨u, hu, hu'⟩ := exists_between (show s < t from hs)
  exact (a.Ici_le_Ioi hu').trans (h s u hu)

lemma TailLE.quant (h : a.TailLE b) (hr : r ∈ Ioo 0 a.mass) : a.quant r ≤ b.quant r :=
  (b.le_quant_iff ⟨hr.1,hr.2.trans_le h.mass⟩).mpr ((a.quant_mem hr).2.trans (h _))

lemma tailLE_of_quant (hm : a.mass ≤ b.mass)
    (h : ∀ r ∈ Ioo 0 a.mass, a.quant r ≤ b.quant r) : a.TailLE b := by
  intro t
  by_contra! hh
  obtain ⟨r, hr, hr'⟩ := exists_between hh
  have hra : r ∈ Ioo 0 a.mass :=
    ⟨measureReal_nonneg.trans_lt hr, hr'.trans_le (a.measureReal_le_mass _)⟩
  apply hr.not_ge
  rw [← b.le_quant_iff ⟨hra.1,hra.2.trans_le hm⟩]
  exact ((a.le_quant_iff hra).mpr hr'.le).trans (h r hra)

lemma TailLE.reflect (h : a.TailLE b) (hm : a.mass = b.mass) :
    b.reflect.TailLE a.reflect := by
  intro t; rw [Ici_reflect, Ici_reflect, hm]; exact sub_le_sub_left (h.Ioi _) _

lemma TailLE.shift (h : a.TailLE b) (hst : s ≤ t) :
    (a.shift s).TailLE (b.shift t) := by
  intro x; rw [Ici_shift, Ici_shift]
  exact (h _).trans (b.Ici_antitone (sub_le_sub_left hst _))

lemma TailLE.integral_nonneg_test (h : a.TailLE b) {f : ℝ → ℝ} (hf : Monotone f)
    (hn : ∀ x, 0 ≤ f x) (ha : Integrable f a.μ) (hb : Integrable f b.μ) :
    ∫ x, f x ∂a.μ ≤ ∫ x, f x ∂b.μ := by
  have hsub : Ioo 0 a.mass ⊆ Ioo 0 b.mass := Ioo_subset_Ioo le_rfl h.mass
  rw [← a.integral_quant ha, ← b.integral_quant hb]
  refine le_trans ?_ (setIntegral_mono_set (b.integrable_quant hb)
    (.of_forall fun _ ↦ hn _) (Eventually.of_forall hsub))
  exact setIntegral_mono_on (a.integrable_quant ha)
    (IntegrableOn.mono_set (b.integrable_quant hb) hsub) measurableSet_Ioo
    (fun _ hr ↦ hf (h.quant hr))

lemma TailLE.integral_test (h : a.TailLE b) (hm : a.mass = b.mass)
    {f : ℝ → ℝ} (hf : Monotone f) (ha : Integrable f a.μ) (hb : Integrable f b.μ) :
    ∫ x, f x ∂a.μ ≤ ∫ x, f x ∂b.μ := by
  rw [← a.integral_quant ha, ← b.integral_quant hb, ← hm]
  refine setIntegral_mono_on (a.integrable_quant ha) ?_ measurableSet_Ioo
    (fun _ hr ↦ hf (h.quant hr))
  rw [hm]; exact b.integrable_quant hb

lemma TailLE.callLE (h : a.TailLE b) : a.CallLE b := fun t ↦
  h.integral_nonneg_test (fun _ _ he ↦ max_le_max (sub_le_sub_right he _) le_rfl)
    (fun _ ↦ le_max_right ..) (a.call_int t) (b.call_int t)

lemma TailLE.putLE (h : a.TailLE b) (hm : a.mass = b.mass) : b.PutLE a := by
  simpa using (h.reflect hm).callLE.reflect

lemma TailLE.moment (h : a.TailLE b) (hm : a.mass = b.mass) : a.moment ≤ b.moment :=
  h.callLE.moment hm

lemma TailLE.eq (h : a.TailLE b) (hm : a.mass = b.mass)
    (hM : a.moment = b.moment) : a = b :=
  h.callLE.antisymm ((callLE_iff_putLE hm.symm hM.symm).mpr (h.putLE hm))

lemma TailLE.rfl : a.TailLE a := fun _ ↦ le_rfl
lemma TailLE.trans {c : SLaw} (h : a.TailLE b) (k : b.TailLE c) : a.TailLE c :=
  fun _ ↦ le_trans (h _) (k _)
lemma TailLE.antisymm (h : a.TailLE b) (k : b.TailLE a) : a = b :=
  h.callLE.antisymm k.callLE

lemma TailLE.call_sub (h : a.TailLE b) (hst : s ≤ t) :
    a.call s - a.call t ≤ b.call s - b.call t := by
  rw [call, call, call, call, ← integral_sub (a.call_int _) (a.call_int _),
    ← integral_sub (b.call_int _) (b.call_int _)]
  refine h.integral_nonneg_test ?_ ?_
    ((a.call_int _).sub (a.call_int _)) ((b.call_int _).sub (b.call_int _))
  · intro x y hxy; grind
  · intro x; exact sub_nonneg.mpr (max_le_max (sub_le_sub_left hst x) le_rfl)

lemma tailLE_iff_call_sub : a.TailLE b ↔
    ∀ s t, s ≤ t → a.call s - a.call t ≤ b.call s - b.call t := by
  refine ⟨fun h _ _ ↦ h.call_sub, fun h t ↦ ?_⟩
  apply le_of_tendsto_of_tendsto (a.call_secant_left t) (b.call_secant_left t)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact div_le_div_of_nonneg_right (h _ _ (le_of_lt hs)) (sub_nonneg.mpr (le_of_lt hs))

lemma TailLE.add {c d : SLaw} (h : a.TailLE b) (k : c.TailLE d) :
    (a + c).TailLE (b + d) := by
  intro t
  simp only [μ_add, Measure.real, Measure.add_apply, ENNReal.toReal_add
    (measure_ne_top _ _) (measure_ne_top _ _)]
  exact add_le_add (h t) (k t)

lemma TailLE.smul (h : a.TailLE b) (c : ℝ≥0) : (c • a).TailLE (c • b) := by
  intro t
  simp only [μ_smul, measureReal_nnreal_smul_apply]
  exact mul_le_mul_of_nonneg_left (h t) c.coe_nonneg

lemma TailLE.mul_left (h : a.TailLE b) (c : SLaw) : (c * a).TailLE (c * b) := by
  rw [tailLE_iff_call_sub]
  intro s t hst
  rw [call_mul, call_mul, call_mul, call_mul,
    ← integral_sub (c.call_mul_int ..) (c.call_mul_int ..),
    ← integral_sub (c.call_mul_int ..) (c.call_mul_int ..)]
  exact integral_mono ((c.call_mul_int ..).sub (c.call_mul_int ..))
    ((c.call_mul_int ..).sub (c.call_mul_int ..))
    (fun _ ↦ h.call_sub (sub_le_sub_right hst _))

lemma TailLE.mul_right (h : a.TailLE b) (c : SLaw) : (a * c).TailLE (b * c) := by
  rw [mul_comm a, mul_comm b]; exact h.mul_left c
lemma TailLE.mul {c d : SLaw} (h : a.TailLE b) (k : c.TailLE d) :
    (a * c).TailLE (b * d) :=
  (h.mul_right _).trans (k.mul_left _)

variable (a b)
lemma real_mul {S : Set ℝ} (hS : MeasurableSet S) :
    (a * b).μ.real S = ∫ x, b.μ.real ((x + ·) ⁻¹' S) ∂a.μ := by
  classical
  have hi := (integrable_const (μ := (a * b).μ) (1 : ℝ)).indicator hS
  have H (x : ℝ) : (∫ y, S.indicator (fun _ ↦ (1 : ℝ)) (x + y) ∂b.μ) =
      b.μ.real ((x + ·) ⁻¹' S) := by
    simp only [show ∀ y, S.indicator (fun _ ↦ (1 : ℝ)) (x + y) =
        ((x + ·) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) y by simp [indicator_apply]]
    rw [integral_indicator_const _ (hS.preimage (by fun_prop)), smul_eq_mul, mul_one]
  have E := a.integral_mul_iter b hi
  rw [integral_indicator_const _ hS, smul_eq_mul, mul_one] at E
  simpa only [H] using E

lemma Ici_mul (t) : (a * b).μ.real (Ici t) = ∫ x, b.μ.real (Ici (t - x)) ∂a.μ := by
  rw [real_mul _ _ measurableSet_Ici]; simp
lemma Ioi_mul (t) : (a * b).μ.real (Ioi t) = ∫ x, b.μ.real (Ioi (t - x)) ∂a.μ := by
  rw [real_mul _ _ measurableSet_Ioi]; simp

lemma restrict_add (S) : (a + b).restrict S = a.restrict S + b.restrict S :=
  ext (Measure.restrict_add ..)

lemma restrict_eq_self {S} (h : ∀ᵐ x ∂a.μ, x ∈ S) : a.restrict S = a :=
  ext (Measure.restrict_eq_self_of_ae_mem h)

variable {a b}

lemma restrict_Ici_add (ha : a.Lower t)
    (hm : (a + b).μ.real (Ici t) ≤ a.mass) : (a + b).restrict (Ici t) = a := by
  rw [← mass_restrict, restrict_add, a.restrict_eq_self (S := Ici t) ha, mass_add] at hm
  have hz : b.restrict (Ici t) = 0 := (mass_eq_zero _).mp
    (le_antisymm (by linarith) (mass_nonneg _))
  rw [restrict_add, a.restrict_eq_self (S := Ici t) ha, hz, add_zero]

lemma restrict_Ioi_add (hb : b.Upper t)
    (hm : a.mass ≤ (a + b).μ.real (Ioi t)) : (a + b).restrict (Ioi t) = a := by
  have hz : b.restrict (Ioi t) = 0 := by rwa [← mass_eq_zero, mass_restrict, ← upper_iff_Ioi]
  rw [← mass_restrict, restrict_add, hz, add_zero] at hm
  rw [restrict_add, hz, add_zero]
  have e := a.restrict_add_compl (S := Ioi t) measurableSet_Ioi
  rw [← congrArg mass e, mass_add] at hm
  have hz' : a.restrict (Ioi t)ᶜ = 0 := (mass_eq_zero _).mp
    (le_antisymm (by linarith) (mass_nonneg _))
  rwa [hz', add_zero] at e

lemma Lower.mass_le_Ici_add (ha : a.Lower t) (b : SLaw) :
    a.mass ≤ (a + b).μ.real (Ici t) := by
  rw [← mass_restrict, restrict_add, a.restrict_eq_self (S := Ici t) ha, mass_add]
  exact le_add_of_nonneg_right (mass_nonneg _)

lemma Upper.Ioi_add_le_mass (hb : b.Upper t) (a : SLaw) :
    (a + b).μ.real (Ioi t) ≤ a.mass := by
  rw [← mass_restrict, restrict_add, mass_add, mass_restrict, mass_restrict,
    (b.upper_iff_Ioi _).mp hb, add_zero]
  exact a.measureReal_le_mass _

end OAI.NumberTheory.BSD.RADCOM.SLaw
