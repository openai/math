module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.AngularWeight
import Mathlib.Probability.Moments.IntegrableExpMul
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Deviations, quantiles and pressure

Both uncentered and centered exponential deviation estimates. We work
with deterministic `cost` (excess profile above the centering value, at
full depth), with ordinary tail exponent -q. Ignoring a null set, all
the readings are controlled via this cost capped at a deterministic
value.

Two bounds:
* upper bound via compactness: sufficiently low costs can give only
  points outside a given closed test;
* lower bound via windows in cost.

For pressure and norms see second part below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs

set_option autoImplicit false

noncomputable section

open scoped RealArith

open Set Filter Real Asymptotics Readings MeasureTheory
open scoped Topology

local notation "soon" => 𝓝[>] (0 : ℝ)

/-! ## Cost tail from depth -/

variable {f : Firmware} {scr : Script} {w : Dials} {scar : Angle}

namespace Focus

def tail (F : Focus f scr w scar) (μ : Measure Angle) (t : ℝ) :=
  μ.real {θ | t < F.cost θ}

structure Tails (F : Focus f scr w scar) (μ : Measure Angle) (q : ℝ) : Prop where
  pos : 0 < q
  off : ∀ᵐ θ ∂μ, θ ≠ scar
  rate : ExpRate atTop id (F.tail μ) (-q)

variable (F : Focus f scr w scar)

lemma fee_grows : Tendsto F.fee atTop atTop := by
  have h := F.rate.pos_mul_atTop F.valid.charge_pos tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']

def bar (t : ℝ) : ℕ := sSup {i | F.fee i ≤ t}

lemma bar_bdd (t : ℝ) : BddAbove {i | F.fee i ≤ t} := by
  obtain ⟨n, hn⟩ := (F.fee_grows.eventually (eventually_gt_atTop t)).exists
  exact ⟨n, fun _ hi => (F.mono.reflect_lt (lt_of_le_of_lt hi hn)).le⟩

lemma bar_lower {i : ℕ} {t} (h : F.fee i ≤ t) : i ≤ F.bar t :=
  le_csSup (F.bar_bdd t) h

lemma bar_mem {t} (h : F.fee 0 ≤ t) : F.fee (F.bar t) ≤ t :=
  Nat.sSup_mem ⟨0, h⟩ (F.bar_bdd t)

lemma bar_grows : Tendsto F.bar atTop atTop := tendsto_atTop.2 fun i =>
  (eventually_ge_atTop (F.fee i)).mono fun _ h => F.bar_lower h

lemma bar_ratio : Tendsto (fun t => (F.bar t : ℝ) / t) atTop (𝓝 w.charge⁻¹) := by
  have next : Tendsto (fun n => F.fee (n+1) / n) atTop (𝓝 w.charge) := by
    have factor : Tendsto (fun n : ℕ => (↑(n+1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Nat.cast_add, Nat.cast_one, add_div, div_self (Nat.cast_pos.mpr hn).ne']
    have h := (F.rate.comp (tendsto_add_atTop_nat 1)).mul factor
    rw [mul_one] at h
    refine h.congr fun n => ?_
    rw [Function.comp_apply, ← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]
  have lim : Tendsto (fun t => t / (F.bar t : ℝ)) atTop (𝓝 w.charge) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (F.rate.comp F.bar_grows)
      (next.comp F.bar_grows) ?_ ?_
    · filter_upwards [eventually_ge_atTop (F.fee 0)] with t ht
      exact div_le_div_of_nonneg_right (F.bar_mem ht) (Nat.cast_nonneg _)
    · filter_upwards with t
      have hi : t < F.fee (F.bar t + 1) :=
        lt_of_not_ge fun h => Nat.not_succ_le_self _ (F.bar_lower h)
      exact div_le_div_of_nonneg_right hi.le (Nat.cast_nonneg _)
  simpa only [inv_div] using lim.inv₀ F.valid.charge_pos.ne'

lemma beyond {t} (ht : F.fee 0 ≤ t) {θ} (he : θ ≠ scar) :
    θ ∈ deep F.depth (F.bar t) ↔ t < F.cost θ := by
  unfold cost
  change (F.bar t : ℕ∞) < F.depth θ ↔ _
  have h := mt (F.depths.top_iff θ).mp he
  lift F.depth θ to ℕ using h with i
  rw [ENat.natCast_lt_natCast, ENat.toNat_natCast]
  exact not_le.symm.trans ((not_congr ⟨fun hi => (F.mono hi).trans (F.bar_mem ht),
    fun hi => F.bar_lower hi⟩).trans not_le)

variable {μ : Measure Angle} {q : ℝ}

lemma scar_null_of_rate [IsFiniteMeasure μ]
    (hq : 0 < q) (r : ExpRate atTop (fun n : ℕ => (n : ℝ))
      (fun n => μ.real (deep F.depth n)) (-q * w.charge)) :
    μ {scar} = 0 := by
  have lim := r.decay tendsto_natCast_atTop_atTop
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hq) F.valid.charge_pos)
  have h : μ.real {scar} ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards with n
    apply measureReal_mono (singleton_subset_iff.mpr _)
    change (n : ℕ∞) < F.depth scar
    rw [(F.depths.top_iff _).mpr rfl]
    exact WithTop.coe_lt_top _
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm h measureReal_nonneg)

lemma tails_of_rate [IsFiniteMeasure μ]
    (hq : 0 < q) (r : ExpRate atTop (fun n : ℕ => (n : ℝ))
      (fun n => μ.real (deep F.depth n)) (-q * w.charge)) :
    F.Tails μ q := by
  have off : ∀ᵐ θ ∂μ, θ ≠ scar := by
    rw [ae_iff]
    simpa using F.scar_null_of_rate hq r
  refine ⟨hq, off, ?_⟩
  have h := (r.comp F.bar_grows).change
    (high_pos (tendsto_natCast_atTop_atTop.comp F.bar_grows))
    (show ∀ᶠ t : ℝ in atTop, 0 < id t from eventually_gt_atTop _) F.bar_ratio
  rw [mul_inv_cancel_right₀ F.valid.charge_pos.ne'] at h
  apply h.congr
  filter_upwards [eventually_ge_atTop (F.fee 0)] with t ht
  apply measureReal_congr
  filter_upwards [off] with θ he
  exact propext (F.beyond ht he)

/-! ## Window principle -/

def slab (a b : ℝ) := {θ : Angle | a < F.cost θ} \ {θ | b < F.cost θ}

lemma slab_meas (a b) : MeasurableSet (F.slab a b) :=
  (measurableSet_lt measurable_const F.meas).diff (measurableSet_lt measurable_const F.meas)

variable {F} {R : ℝ → ℝ}

lemma Tails.over (h : F.Tails μ q) (hr : Tendsto R soon atTop) {a} (ha : 0 < a) :
    ExpRate soon R (fun s => F.tail μ (a * R s)) (-q * a) := by
  have hp := hr.const_mul_atTop ha
  refine (h.rate.comp hp).change (high_pos hp) (high_pos hr) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [high_pos hr] with s hs
  exact (mul_div_cancel_right₀ a hs.ne').symm

lemma Tails.window [IsFiniteMeasure μ] (h : F.Tails μ q) (hr : Tendsto R soon atTop)
    {a b} (ha : 0 < a) (hab : a < b) :
    ExpRate soon R (fun s => μ.real (F.slab (a * R s) (b * R s))) (-q * a) := by
  refine ((h.over hr ha).subtract (h.over hr (ha.trans hab)) hr
    ((mul_lt_mul_of_neg_left hab (neg_lt_zero.mpr h.pos)))).congr ?_
  filter_upwards [high_pos hr] with s hs
  symm
  exact measureReal_sdiff (fun _ hx => (mul_lt_mul_of_pos_right hab hs).trans hx)
    (measurableSet_lt measurable_const F.meas)

def diag (x : ℝ) (_ : Channel) := x

lemma real_mono [IsFiniteMeasure μ] {S T : Set Angle} (h : S ≤ᵐ[μ] T) :
    μ.real S ≤ μ.real T :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-- To get Deviations on domain D, it suffices to have a prediction
`v` in D at any normalized cost x: within a small window of costs to
the right of x, observations are close to v(x). The prediction value
cannot exceed x and has to equal x on D. -/
lemma Tails.deviations [IsProbabilityMeasure μ] (h : F.Tails μ q) (hr : Tendsto R soon atTop)
    {z} {D : Set ℝ} (v : ℝ → ℝ) (hD : IsClosed D) (hnn : D ⊆ Ici 0)
    (hv : ∀ x, 0 ≤ x → v x ∈ D ∧ v x ≤ x) (he : ∀ x ∈ D, v x = x)
    (approx : ∀ H : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ s in soon, ∀ θ, θ ≠ scar →
      ∀ x ∈ Icc 0 H, F.cost θ / R s ∈ Icc x (x + δ) → dist (z s θ) (diag (v x)) < 2*δ) :
    Deviations μ q D R z := by
  have good (r) : IsCompact (diag '' {x | x ∈ D ∧ q*x ≤ r}) :=
    (isCompact_Icc.of_isClosed_subset
      (hD.inter (isClosed_le (continuous_const.mul continuous_id') continuous_const))
      (fun _ hx => ⟨hnn hx.1, (le_div_iff₀' h.pos).mpr hx.2⟩)).image
        (continuous_pi fun _ => continuous_id')
  refine ⟨good, ?_, ?_⟩
  · intro C hc r test
    rcases le_or_gt r 0 with h0|rpos
    · filter_upwards [high_pos hr] with s hs
      exact measureReal_le_one.trans (one_le_exp_iff.mpr (mul_nonneg hs.le (neg_nonneg.mpr h0)))
    let H := r / q
    have hH := div_pos rpos h.pos
    obtain ⟨ε, hp, tube⟩ := (good r).exists_thickening_subset_open hc.isOpen_compl (by
      rintro _ ⟨x, ⟨hx, hi⟩, rfl⟩ bad
      exact not_lt_of_ge hi (test x hx bad))
    let δ := ε / 2
    have hd := half_pos hp
    have gap : -q * (H+δ) < -r := by
      rw [mul_add, neg_mul, mul_div_cancel₀ _ h.pos.ne']
      exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (neg_lt_zero.mpr h.pos) hd)
    filter_upwards [approx H δ hd, high_pos hr, (h.over hr (add_pos hH hd)).upper (-r) gap]
      with s ha hs hi
    refine le_trans ?_ hi
    apply real_mono
    filter_upwards [h.off] with θ hθ
    intro bad
    change (H+δ) * R s < F.cost θ
    rw [← lt_div_iff₀ hs]
    by_contra! low
    let x := min (F.cost θ / R s) H
    have hx := le_min (div_nonneg (F.cost_nonneg θ) hs.le) hH.le
    have hxu : x ≤ H := min_le_right ..
    have near := ha θ hθ x ⟨hx, hxu⟩
      ⟨min_le_left .., by rw [← sub_le_iff_le_add]; exact le_min (sub_le_self _ hd.le) (sub_le_iff_le_add.mpr low)⟩
    refine tube ?_ bad
    apply Metric.mem_thickening_iff.mpr
    exact ⟨diag (v x), ⟨v x, ⟨(hv x hx).1, (le_div_iff₀' h.pos).mp
      ((hv x hx).2.trans hxu)⟩, rfl⟩, near.trans_le (by unfold δ; rarith)⟩
  · intro U hu r hr'
    obtain ⟨x, hx, mem, gap⟩ := hr'
    have h0 : 0 ≤ x := hnn hx
    obtain ⟨ε, hp, ball⟩ := Metric.isOpen_iff.mp hu (diag x) mem
    let δ := ε / 2
    have hd := half_pos hp
    obtain ⟨a, ha, hab⟩ := exists_between (lt_min ((lt_div_iff₀' h.pos).mpr gap)
      (lt_add_of_pos_right x hd))
    have window := h.window hr (h0.trans_lt ha) (hab.trans_le (min_le_right ..))
    have kg : -r < -q * a := by
      rw [neg_mul]
      exact neg_lt_neg ((lt_div_iff₀' h.pos).mp (hab.trans_le (min_le_left ..)))
    filter_upwards [approx x δ hd, high_pos hr, window.lower (-r) kg] with s hj hs mass
    refine mass.trans (real_mono ?_)
    filter_upwards [h.off] with θ hθ
    rintro ⟨lo, hi⟩
    have near := hj θ hθ x ⟨h0, le_rfl⟩
      ⟨(ha.trans ((lt_div_iff₀ hs).mpr lo)).le, (div_le_iff₀ hs).mpr (le_of_not_gt hi)⟩
    rw [he x hx] at near
    exact ball (near.trans_le (by unfold δ; rarith))

/-! ## Surveys -/

structure Sample (F : Focus f scr w scar) (μ : Measure Angle) (q : ℝ)
    (y : ℝ → Angle → Readout) : Prop extends F.Tails μ q where
  measured : ∀ᶠ s in soon, AEMeasurable (y s) μ
  errors : ∃ C > 0, ∀ᶠ s in soon, ∀ θ i, |y s θ i - (F.center s + F.bump s θ)| ≤ C * noise s

variable {y : ℝ → Angle → Readout}

lemma Models.sample {sky obs} (h : F.Models sky obs) (tails : F.Tails μ q)
    (hy : Surveys sky μ y) : F.Sample μ q y := by
  obtain ⟨C, hc, hc'⟩ := h.sky
  refine ⟨tails, hy.mono (fun _ h => h.1), C, hc, ?_⟩
  filter_upwards [hc', hy] with s hs hm θ i
  exact (hs θ).error i _ (hm.2 θ i)

namespace Sample

variable (h : F.Sample μ q y)
include h

lemma at_ordinary {η} (he : η ≠ scar) :
    ∃ C > 0, ∀ᶠ s in soon, ∀ i, |y s η i - F.center s| ≤ C * noise s := by
  obtain ⟨C, hc, hc'⟩ := h.errors
  refine ⟨C+1, add_pos hc one_pos, ?_⟩
  filter_upwards [hc', F.amortize he C] with s hs ha i
  exact ha _ (hs η i)

lemma centered {η} (he : η ≠ scar) :
    ∃ C > 0, ∀ᶠ s in soon, ∀ θ i,
      |y s θ i - y s η i - F.bump s θ| ≤ C * noise s := by
  obtain ⟨B, hb, hb'⟩ := h.errors
  obtain ⟨C, hc, hc'⟩ := h.at_ordinary he
  refine ⟨B+C, add_pos hb hc, ?_⟩
  filter_upwards [hb', hc'] with s hs ha θ i
  rw [show y s θ i - y s η i - F.bump s θ =
      (y s θ i - (F.center s + F.bump s θ)) - (y s η i - F.center s) by rarith, add_mul]
  exact (abs_sub ..).trans (add_le_add (hs θ i) (ha i))

lemma raw {δ} (hd : 0 < δ) : ∀ᶠ s in soon, ∀ θ i,
    |y s θ i / speed s - F.bump s θ / speed s| < δ := by
  obtain ⟨C, _, hc⟩ := h.errors
  have lim := ((noise_speed.const_mul_left C).add F.center_small.abs_left).tendsto_div_nhds_zero
  filter_upwards [hc, speed_pos, lim.eventually (gt_mem_nhds hd)] with s hs hp hl θ i
  rw [← sub_div, abs_div, abs_of_pos hp]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hp.le) hl
  exact (abs_sub_le _ (F.center s + F.bump s θ) _).trans
    (add_le_add (hs θ i) (by rw [add_sub_cancel_right]))

variable [IsProbabilityMeasure μ]

lemma deviations :
    Deviations μ q (Icc 0 (w.k f)) speed (fun s θ i => y s θ i / speed s) := by
  apply h.toTails.deviations tendsto_speed (fun x => min x (w.k f)) isClosed_Icc Icc_subset_Ici_self
  · exact fun x hx => ⟨⟨le_min hx F.valid.k_range.1.le, min_le_right ..⟩, min_le_left ..⟩
  · exact fun x hx => min_eq_left hx.2
  · intro _ δ hd
    filter_upwards [h.raw hd, speed_pos, (Metric.tendsto_nhds.mp F.peak) δ hd]
      with s hs hp hg θ he x _ ht
    rw [two_mul, dist_pi_lt_iff (add_pos hd hd)]
    intro i
    change |y s θ i / speed s - min x _| < _
    refine (abs_sub_le _ _ _).trans_lt (add_lt_add_of_lt_of_le (hs θ i) ?_)
    rw [F.ordinary_eq he, ← min_div_div_right hp.le]
    exact (abs_min_sub_min_le_max ..).trans (max_le
      (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; rarith [ht.2]) hg.le)

lemma centered_dev {η} (he : η ≠ scar) (m : Midscale R) :
    Deviations μ q (Ici 0) R (fun s θ i => (y s θ i - y s η i) / R s) := by
  have hr := grows_of_O m.above.isBigO noise_top m.pos
  apply h.toTails.deviations hr id isClosed_Ici Subset.rfl (fun _ hx => ⟨hx, le_rfl⟩)
    (fun _ _ => rfl)
  intro H δ hd
  obtain ⟨C, _, hc⟩ := h.centered he
  have lim := (m.above.const_mul_left C).tendsto_div_nhds_zero
  have gap := ((m.below.const_mul_left (H+δ)).tendsto_div_nhds_zero).eventually_lt
    F.peak F.valid.k_range.1
  filter_upwards [hc, m.pos, lim.eventually (gt_mem_nhds hd), gap, speed_pos]
    with s hs hp hl hg hv θ hθ x hx ht
  have pay : F.cost θ ≤ F.cap s :=
    ((div_le_iff₀ hp).mp (ht.2.trans (add_le_add hx.2 le_rfl))).trans
      ((div_lt_div_iff_of_pos_right hv).mp hg).le
  rw [two_mul, dist_pi_lt_iff (add_pos hd hd)]
  intro i
  change |(y s θ i - y s η i) / R s - x| < _
  refine (abs_sub_le _ (F.bump s θ / R s) _).trans_lt (add_lt_add_of_lt_of_le ?_ ?_)
  · rw [← sub_div, abs_div, abs_of_pos hp]
    exact (div_le_div_of_nonneg_right (hs θ i) hp.le).trans_lt hl
  · rw [F.ordinary_eq hθ, min_eq_left pay, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    rarith [ht.2]

/-! ## A quantile via centered deviations -/

omit h in
lemma quantile_band {x : Angle → ℝ} (hx : AEMeasurable x μ) {c v a b : ℝ}
    (lo : c < μ.real {θ | a < x θ - v}) (hi : μ.real {θ | b ≤ x θ - v} ≤ c) :
    quantile μ x (1 - c) - v ∈ Icc a b := by
  let S := {t | 1-c ≤ μ.real {θ | x θ ≤ t}}
  have iff (t) : t ∈ S ↔ μ.real {θ | x θ ≤ t}ᶜ ≤ c := by
    rw [measureReal_compl₀ (nullMeasurableSet_le hx aemeasurable_const),
      probReal_univ, Set.mem_ofPred, sub_le_comm]
  have lower (t) (ht : t ∈ S) : a + v ≤ t := by
    by_contra! he
    refine not_le_of_gt lo ((measureReal_mono ?_).trans ((iff t).mp ht))
    exact fun _ ha => not_le_of_gt (he.trans (lt_sub_iff_add_lt.mp ha))
  have upper : b + v ∈ S := by
    refine (iff _).mpr ((measureReal_mono ?_ (measure_ne_top μ _)).trans hi)
    exact fun θ ha => show b ≤ x θ - v from le_sub_iff_add_le.mpr (le_of_not_ge ha)
  rw [mem_Icc, le_sub_iff_add_le, sub_le_iff_le_add]
  exact ⟨le_csInf ⟨_, upper⟩ lower, csInf_le ⟨_, lower⟩ upper⟩

omit [IsProbabilityMeasure μ] in
lemma component (i) : ∀ᶠ s in soon, AEMeasurable (fun θ => y s θ i) μ :=
  h.measured.mono fun _ hs => (continuous_apply i).measurable.comp_aemeasurable hs

lemma quant {η} (he : η ≠ scar) (i) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun s => quantile μ (fun θ => y s θ i / typical s)
      (1 - exp (-c * typical s)) - y s η i / typical s)
      soon (𝓝 (c / q)) := by
  refine Metric.tendsto_nhds.mpr fun ε hp => ?_
  obtain ⟨a, ha₁, ha⟩ := exists_between (sub_lt_self (c / q) hp)
  obtain ⟨b, hb, hb₁⟩ := exists_between (lt_add_of_pos_right (c / q) hp)
  obtain ⟨x, hx, hx'⟩ := exists_between (max_lt ha (div_pos hc h.pos))
  obtain ⟨r, hr, hr'⟩ := exists_between ((lt_div_iff₀' h.pos).mp hx')
  have d := h.centered_dev he typical_mid
  simp_rw [sub_div] at d
  have lo := d.lower {z | a < z i} (isOpen_lt continuous_const (continuous_apply _)) r
    ⟨x, ((le_max_right ..).trans hx.le), (le_max_left ..).trans_lt hx, hr⟩
  have hi := d.upper {z | b ≤ z i} (isClosed_le continuous_const (continuous_apply _)) c
    (fun _ _ hmem => (div_lt_iff₀' h.pos).mp (hb.trans_le hmem))
  filter_upwards [lo, hi, h.component i, typical_pos] with s hl hh hm hs
  rw [mul_comm (-c), Real.dist_eq, abs_lt]
  have gap : exp (typical s * -c) < exp (typical s * -r) :=
    exp_lt_exp.mpr (mul_lt_mul_of_pos_left (neg_lt_neg hr') hs)
  have band := quantile_band (v := y s η i / typical s) (a := a) (b := b)
    (hm.div_const _) (gap.trans_le hl) hh
  exact ⟨by rarith [ha₁, band.1], by rarith [hb₁, band.2]⟩

end Sample
end Focus

namespace Focus

variable (F : Focus f scr w scar)

lemma detector_tails {μ q} (h : Detector w scar μ q) : F.Tails μ q := by
  have := h.prob
  obtain ⟨pos, rate⟩ := F.depths.detector_tail F.valid h
  exact F.tails_of_rate pos rate

end Focus
/-!
# Pressure and Lᵐ statistics

In addition to deviations we need sharper results for ordinary and
subcritical readings. Throughout we use the exponential tail of full
cost (at infinite observation time), with measured angle cost on each
finite sky given to O(noise) by capping that variable. We can therefore
use one fixed dominating function for each finite Lᵐ and one for any
exponential moment below threshold.

We also give the critical and supercritical pressure: the same upper
bound technique, paying additionally for moments above threshold with
the deterministic cap; and lower bound with the full excess now
realized on the cap set.
-/

namespace Focus

variable {F : Focus f scr w scar} {μ : Measure Angle} [IsProbabilityMeasure μ] {q : ℝ}

/-! ## Full cost integrability -/

lemma Tails.emoment (h : F.Tails μ q) {p} (hp : p < q) :
    Integrable (fun θ => exp (p * F.cost θ)) μ := by
  obtain ⟨r, hr, hrq⟩ := exists_between (max_lt hp h.pos)
  obtain ⟨b, hb, hbq⟩ := exists_between hrq
  let S (n : ℕ) := F.slab (n - 1) n
  have cover : ⋃ n, S n = univ := by
    refine eq_univ_of_forall fun θ => mem_iUnion.mpr ⟨⌈F.cost θ⌉₊, ?_⟩
    exact ⟨sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (F.cost_nonneg θ)),
      not_lt_of_ge (Nat.le_ceil (F.cost θ))⟩
  have bound n θ (ht : θ ∈ S n) : ‖exp (p * F.cost θ)‖ ≤ exp (n * r) := by
    rw [norm_of_nonneg (exp_pos _).le, exp_le_exp, mul_comm _ r]
    exact mul_le_mul ((le_max_left ..).trans hr.le) (le_of_not_gt ht.2) (F.cost_nonneg θ)
      ((le_max_right ..).trans hr.le)
  rw [← integrableOn_univ, ← cover]
  apply integrableOn_iUnion_of_summable_integral_norm
  · intro n
    exact .of_bound (measure_lt_top _ _) ((measurable_const.mul F.meas).exp.aestronglyMeasurable)
      _ ((ae_restrict_mem (F.slab_meas _ _)).mono (bound n))
  · apply ((summable_exp_nat_mul_iff.mpr (sub_neg.mpr hb)).mul_right
      (exp b)).of_norm_bounded_eventually_nat
    have tall : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    filter_upwards [tall.eventually (h.rate.upper _ (neg_lt_neg hbq))] with n hn
    have area' : μ.real (S n) ≤ exp ((n-1) * -b) :=
      (measureReal_mono (fun _ ht => ht.1) (measure_ne_top μ _)).trans hn
    rw [← exp_add, show ↑n * (r-b) + b = n*r + (n-1)* -b by rarith, exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left area' (exp_pos _).le)
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun θ ht => (norm_norm _).le.trans (bound n θ ht))

lemma Tails.lp (h : F.Tails μ q) {m : ENNReal} (hm : m < ⊤) :
    MemLp F.cost m μ := by
  have z : 0 ∈ interior (ProbabilityTheory.integrableExpSet F.cost μ) :=
    mem_interior.mpr ⟨Iio q, fun _ hp => h.emoment hp, isOpen_Iio, h.pos⟩
  rw [← ENNReal.coe_toNNReal hm.ne]
  exact ProbabilityTheory.memLp_of_mem_interior_integrableExpSet z _

lemma integral_strict {g : Angle → ℝ} (i : Integrable g μ) (hg : ∀ θ, 0 < g θ) :
    0 < ∫ θ, g θ ∂μ := by
  have e : Function.support g = univ := eq_univ_of_forall fun θ => (hg θ).ne'
  rw [integral_pos_iff_support_of_nonneg (fun θ => (hg θ).le) i, e, measure_univ]
  exact one_pos

omit [IsProbabilityMeasure μ] in
lemma peak_cost (h : F.Tails μ q) :
    ExpRate soon speed (F.tail μ ∘ F.cap) (-q * w.k f) := by
  have peak : Tendsto F.cap soon atTop := by
    refine (F.peak.pos_mul_atTop F.valid.k_range.1 tendsto_speed).congr' ?_
    filter_upwards [speed_pos] with s hs
    exact div_mul_cancel₀ _ hs.ne'
  exact (h.rate.comp peak).change (high_pos peak) speed_pos F.peak

namespace Sample

def total (p : Readout) : ℝ := ∑ i, p i

variable {y : ℝ → Angle → Readout} (h : F.Sample μ q y)

include h

omit [IsProbabilityMeasure μ] in
lemma tilt_est (p : Readout) :
    ∃ C, ∀ᶠ s in soon, ∀ θ,
      tilt p y s θ ∈ Icc
        (exp (total p * F.center s - C * noise s + total p * F.bump s θ))
        (exp (total p * F.center s + C * noise s + total p * F.bump s θ)) := by
  obtain ⟨D, _, hd⟩ := h.errors
  let C := (∑ i, |p i|) * D
  refine ⟨C, ?_⟩
  filter_upwards [hd] with s hs θ
  have bound : |(∑ i, p i * y s θ i) - total p * (F.center s + F.bump s θ)| ≤ C*noise s := by
    unfold total C
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, mul_assoc, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hs θ i) (abs_nonneg _)
  rw [abs_le] at bound
  rw [tilt, mem_Icc, exp_le_exp, exp_le_exp]
  exact ⟨by rarith [bound.1], by rarith [bound.2]⟩

omit h [IsProbabilityMeasure μ] in
lemma rect {p a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : p * a ≤ max 0 p * b :=
  mul_le_mul (le_max_right ..) hab ha (le_max_left ..)

lemma tilt_integrable (p : Readout) : ∀ᶠ s in soon, Integrable (tilt p y s) μ := by
  obtain ⟨C, he⟩ := h.tilt_est p
  filter_upwards [he, h.measured] with s hs hm
  have ct : Continuous (fun z : Readout => exp (∑ i, p i * z i)) :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).rexp
  refine .of_bound ((ct.measurable.comp_aemeasurable hm).aestronglyMeasurable)
    (exp (total p * F.center s + C * noise s + max 0 (total p) * F.cap s)) (.of_forall fun θ => ?_)
  rw [tilt, norm_of_nonneg (exp_pos _).le]
  exact (hs θ).2.trans (exp_le_exp.mpr (add_le_add le_rfl
    (rect (F.bump_nonneg ..) (F.capped ..))))

lemma mass_pos (p : Readout) : ∀ᶠ s in soon, 0 < mass μ p y s :=
  (h.tilt_integrable p).mono fun _ hi => integral_strict hi (fun _ => exp_pos _)

lemma lower (p : Readout) :
    ∃ C, ∀ᶠ s in soon, total p * F.center s - C * noise s ≤ log (mass μ p y s) := by
  obtain ⟨C, he⟩ := h.tilt_est p
  let r := min (total p) 0
  have hr : r ≤ 0 := min_le_right ..
  let g θ := exp (r * F.cost θ)
  let v := ∫ θ, g θ ∂μ
  have i : Integrable g μ := h.toTails.emoment (hr.trans_lt h.pos)
  have hv : 0 < v := integral_strict i (fun _ => exp_pos _)
  refine ⟨C+1, ?_⟩
  filter_upwards [he, h.tilt_integrable p, noise_top.eventually (eventually_ge_atTop (-log v))]
    with s hs hi hn
  let c := total p * F.center s - C * noise s
  have w : exp c * v ≤ mass μ p y s := by
    unfold v
    rw [← integral_const_mul]
    apply integral_mono_ae (i.const_mul _) hi
    filter_upwards [h.off] with θ ht
    unfold g
    rw [← exp_add]
    refine le_trans (exp_le_exp.mpr (add_le_add le_rfl ?_)) (hs θ).1
    exact (mul_le_mul_of_nonpos_left (F.bump_cost ht _) hr).trans
      (mul_le_mul_of_nonneg_right (min_le_left ..) (F.bump_nonneg ..))
  have l := log_le_log (mul_pos (exp_pos _) hv) w
  rw [log_mul (exp_pos _).ne' hv.ne', log_exp] at l
  unfold c at l
  rarith [l, hn]

lemma upper (p : Readout) {r} (hr : 0 ≤ r) (hrq : r < q) :
    ∃ C, ∀ᶠ s in soon, log (mass μ p y s) ≤
      total p * F.center s + C * noise s + max 0 (total p - r) * F.cap s := by
  obtain ⟨C, he⟩ := h.tilt_est p
  let g θ := exp (r * F.cost θ)
  let v := ∫ θ, g θ ∂μ
  have i : Integrable g μ := h.toTails.emoment hrq
  have hv : 0 < v := integral_strict i (fun _ => exp_pos _)
  refine ⟨C+1, ?_⟩
  filter_upwards [he, h.tilt_integrable p, h.mass_pos p,
    noise_top.eventually (eventually_ge_atTop (log v))] with s hs hi hp hn
  let c := total p * F.center s + C * noise s + max 0 (total p - r) * F.cap s
  have w : mass μ p y s ≤ exp c * v := by
    unfold v
    rw [← integral_const_mul]
    apply integral_mono_ae hi (i.const_mul _)
    filter_upwards [h.off] with θ ht
    unfold g c
    rw [← exp_add]
    apply (hs θ).2.trans
    rw [exp_le_exp]
    rarith [rect (p := total p - r) (F.bump_nonneg s θ) (F.capped s θ),
      mul_le_mul_of_nonneg_left (F.bump_cost ht s) hr]
  have l := log_le_log hp w
  rw [log_mul (exp_pos _).ne' hv.ne', log_exp] at l
  unfold c at l
  rarith [l, hn]

lemma scar_lower (p : Readout) :
    ∃ C, ∀ᶠ s in soon,
      log (F.tail μ (F.cap s)) +
        (total p * F.center s - C * noise s + total p * F.cap s)
      ≤ log (mass μ p y s) := by
  obtain ⟨C, he⟩ := h.tilt_est p
  refine ⟨C, ?_⟩
  filter_upwards [he, h.tilt_integrable p, (peak_cost h.toTails).pos] with s hs hi hp
  let S := {θ | F.cap s < F.cost θ}
  let c := total p * F.center s - C * noise s + total p * F.cap s
  have low : ∀ θ ∈ S, exp c ≤ tilt p y s θ := by
    intro θ hθ
    have eq : F.bump s θ = F.cap s := by
      by_cases e : θ = scar
      · rw [e, F.scar_eq]
      · rw [F.ordinary_eq e, min_eq_right (le_of_lt hθ)]
    unfold c
    rw [← eq]
    exact (hs θ).1
  have v := (setIntegral_mono_on (integrable_const _) hi.integrableOn
      (measurableSet_lt measurable_const F.meas) low).trans
    (setIntegral_le_integral hi (.of_forall fun _ => (exp_pos _).le))
  rw [setIntegral_const, smul_eq_mul] at v
  change 0 < μ.real S at hp
  have l := log_le_log (mul_pos hp (exp_pos _)) v
  rw [log_mul hp.ne' (exp_pos _).ne', log_exp] at l
  exact l

omit h [IsProbabilityMeasure μ] in
lemma small (F : Focus f scr w scar) (a c : ℝ) :
    Tendsto (fun s => (a * F.center s + c * noise s) / speed s) soon (𝓝 0) :=
  ((F.center_small.const_mul_left _).add (noise_speed.const_mul_left _)).tendsto_div_nhds_zero

omit h [IsProbabilityMeasure μ] in
lemma at_peak (F : Focus f scr w scar) (a c b : ℝ) :
    Tendsto (fun s => (a * F.center s + c * noise s + b * F.cap s) / speed s)
      soon (𝓝 (b * w.k f)) := by
  have l := (small F a c).add (F.peak.const_mul b)
  rw [zero_add] at l
  exact l.congr fun _ => by rw [← mul_div_assoc, ← add_div]; rfl

lemma pressure (p : Readout) :
    Tendsto (fun s => log (mass μ p y s) / speed s)
      soon (𝓝 (w.k f * max 0 (total p - q))) := by
  rw [mul_comm]
  apply tendsto_order.2
  constructor
  · intro a ha
    rcases le_total (total p) q with le|le
    · rw [max_eq_left (sub_nonpos.mpr le), zero_mul] at ha
      obtain ⟨C, hc⟩ := h.lower p
      filter_upwards [hc, (small F (total p) (-C)).eventually (lt_mem_nhds ha), speed_pos]
        with s hs he hp
      rw [neg_mul, ← sub_eq_add_neg] at he
      exact he.trans_le (div_le_div_of_nonneg_right hs hp.le)
    · rw [max_eq_right (sub_nonneg.mpr le),
        show (total p - q)*w.k f = -q * w.k f + total p * w.k f by rarith] at ha
      obtain ⟨C, hc⟩ := h.scar_lower p
      have t := ((peak_cost h.toTails).logs speed_pos).add (at_peak F (total p) (-C) (total p))
      filter_upwards [hc, t.eventually (lt_mem_nhds ha), speed_pos] with s hs he hp
      rw [neg_mul, ← sub_eq_add_neg, ← add_div] at he
      exact he.trans_le (div_le_div_of_nonneg_right hs hp.le)
  · intro a ha
    have ct : Continuous (fun r => max 0 (total p - r) * w.k f) :=
      (continuous_const.max (continuous_const.sub continuous_id')).mul continuous_const
    obtain ⟨r, gap, hr, hrq⟩ := ((ct.continuousWithinAt (s := Iio q) |>.tendsto.eventually (gt_mem_nhds ha)).and
      (((le_mem_nhds h.pos).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    obtain ⟨C, hc⟩ := h.upper p hr hrq
    have t := at_peak F (total p) C (max 0 (total p - r))
    filter_upwards [hc, t.eventually (gt_mem_nhds gap), speed_pos] with s hs he hp
    exact (div_le_div_of_nonneg_right hs hp.le).trans_lt he

lemma sharp (p : Readout) (hp : total p < q) :
    (fun s => log (mass μ p y s) - total p * F.center s) =O[soon] noise := by
  obtain ⟨B, hb⟩ := h.lower p
  have high := max_lt hp h.pos
  obtain ⟨C, hc⟩ := h.upper p (le_max_right ..) high
  apply makeO (max B C)
  filter_upwards [hb, hc, noise_pos] with s lo hi hn
  rw [max_eq_left (sub_nonpos.mpr (le_max_left ..)), zero_mul, add_zero] at hi
  rw [abs_le]
  exact ⟨by rarith [lo, mul_le_mul_of_nonneg_right (le_max_left B C) hn.le],
    by rarith [hi, mul_le_mul_of_nonneg_right (le_max_right B C) hn.le]⟩

lemma subcritical (p : Readout) (hp : total p < q) (hp' : total p ≠ 0) :
    TypicalLaw f scr w (fun s => log (mass μ p y s) / total p) := by
  have err := h.sharp p hp
  refine F.typical_of ((err.const_mul_left (total p)⁻¹).congr_left fun s => ?_)
  rw [← div_eq_inv_mul, sub_div, mul_div_cancel_left₀ _ hp']
  rfl

omit h [IsProbabilityMeasure μ] in
lemma away (F : Focus f scr w scar) {U : Set Angle} (o : IsOpen U) (m : scar ∈ U) :
    ∃ C, ∀ θ ∈ Uᶜ, ∀ s, F.bump s θ ≤ C := by
  obtain ⟨δ, hd, hδ⟩ := Metric.isOpen_iff.mp o _ m
  obtain ⟨b, hb, hb'⟩ := exists_between
    (neg_lt_zero.mpr (mul_pos F.valid.slow_pos F.valid.T_pos))
  have t : Tendsto (fun n : ℕ => exp (n * b)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hb')
  obtain ⟨n, hn, he⟩ := ((F.depths.radius b hb).and (t.eventually (gt_mem_nhds hd))).exists
  refine ⟨F.fee n, fun θ ht s => F.mono ?_⟩
  apply ENat.natCast_le_natCast.mp
  rw [clip_val]
  exact (min_le_left ..).trans
    (le_of_not_gt (fun gt => ht (hδ ((hn θ gt).trans_lt he))))

lemma concentration (p : Readout) (hp : q < total p) (U) (o : IsOpen U) (m : scar ∈ U) :
    Tendsto (fun s => (∫ θ in Uᶜ, tilt p y s θ ∂μ) / mass μ p y s) soon (𝓝 0) := by
  obtain ⟨B, hb⟩ := away F o m
  obtain ⟨C, he⟩ := h.tilt_est p
  let g s := total p * F.center s + (C+1) * noise s
  let a := w.k f * max 0 (total p - q)
  have ap : 0 < a := mul_pos F.valid.k_range.1 ((sub_pos.mpr hp).trans_le (le_max_right ..))
  have rate : ExpRate soon speed (fun s => exp (g s) / mass μ p y s) (0 - a) := by
    refine ExpRate.of_logs speed_pos ((h.mass_pos p).mono fun _ hs => div_pos (exp_pos _) hs) ?_
    refine ((small F (total p) (C+1)).sub (h.pressure p)).congr' ?_
    filter_upwards [h.mass_pos p] with s hs
    rw [log_div (exp_pos _).ne' hs.ne', log_exp, sub_div]
  refine squeeze_zero' ((h.mass_pos p).mono fun _ hs => div_nonneg
    (integral_nonneg (fun _ => (exp_pos _).le)) hs.le) ?_
    (rate.decay tendsto_speed (sub_neg.mpr ap))
  filter_upwards [h.mass_pos p, he,
    noise_top.eventually (eventually_ge_atTop (total p * B))] with s hs ht hn
  apply div_le_div_of_nonneg_right _ hs.le
  calc
    _ ≤ ‖∫ θ in Uᶜ, tilt p y s θ ∂μ‖ := le_abs_self _
    _ ≤ exp (g s) * μ.real Uᶜ := by
      apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      intro θ hθ
      rw [norm_of_nonneg (show 0 ≤ tilt p y s θ from (exp_pos _).le)]
      refine (ht θ).2.trans (exp_le_exp.mpr ?_)
      unfold g
      rarith [hn, mul_le_mul_of_nonneg_left (hb θ hθ s) (h.pos.trans hp).le]
    _ ≤ _ := mul_le_of_le_one_right (exp_pos _).le measureReal_le_one

/-! ## Norm readings -/

omit h [IsProbabilityMeasure μ] in
lemma via (x y : ℝ) : |x| ≤ |x - y| + |y| :=
  (congrArg abs (sub_add_cancel x y).symm).le.trans (abs_add_le ..)

lemma lp_bounded : ∀ᶠ s in soon, ∀ i m, MemLp (fun θ => y s θ i) m μ := by
  obtain ⟨C, _, hc⟩ := h.errors
  filter_upwards [hc, eventually_all.mpr h.component] with s hs hm i m
  refine .of_bound (hm i).aestronglyMeasurable
    (C * noise s + (|F.center s| + F.cap s)) (.of_forall fun θ => ?_)
  let b := F.center s + F.bump s θ
  have hb : |b| ≤ |F.center s| + F.cap s :=
    (abs_add_le ..).trans (add_le_add le_rfl
      ((abs_of_nonneg (F.bump_nonneg ..)).le.trans (F.capped ..)))
  exact (via ..).trans (add_le_add (hs θ i) hb)

/-- Integrable centered majorant used for means and norm estimates. -/
lemma dominate {v : ℝ → Angle → ℝ} {m} (hm : m < ⊤)
    {C} (hv : ∀ᶠ s in soon, ∀ θ, |v s θ - F.bump s θ| ≤ C * noise s) :
    ∃ g, MemLp g m μ ∧ ∀ᶠ s in soon, ∀ᵐ θ ∂μ, |v s θ| ≤ noise s * g θ := by
  refine ⟨_, (memLp_const C).add (h.toTails.lp hm), ?_⟩
  filter_upwards [hv, noise_top.eventually (eventually_ge_atTop 1)] with s hs hn
  filter_upwards [h.off] with θ ht
  rw [Pi.add_apply, mul_add, mul_comm _ C]
  have hb : |F.bump s θ| ≤ noise s * F.cost θ := by
    rw [abs_of_nonneg (F.bump_nonneg ..)]
    exact (F.bump_cost ht _).trans (le_mul_of_one_le_left (F.cost_nonneg θ) hn)
  exact (via ..).trans (add_le_add (hs θ) hb)

lemma mean (i) : TypicalLaw f scr w (fun s => ∫ θ, y s θ i ∂μ) := by
  obtain ⟨C, _, hc⟩ := h.errors
  have est : ∀ᶠ s in soon, ∀ θ, |y s θ i - F.center s - F.bump s θ| ≤ C * noise s := by
    simp_rw [sub_sub]
    exact hc.mono fun _ hs θ => hs θ i
  obtain ⟨g, gi, hg⟩ := h.dominate ENNReal.one_lt_top est
  refine F.typical_of (makeO (∫ θ, g θ ∂μ) ?_)
  filter_upwards [hg, h.lp_bounded] with s hs lp
  have w := norm_integral_le_of_norm_le (f := fun θ => y s θ i - F.center s)
    ((memLp_one_iff_integrable.mp gi).const_mul _) hs
  rw [integral_const_mul, integral_sub (memLp_one_iff_integrable.mp (lp i 1)) (integrable_const _),
    integral_const, probReal_univ, one_smul, mul_comm (noise s)] at w
  exact w

variable {η : Angle} {m : ENNReal}

def spread (μ : Measure Angle) (y : ℝ → Angle → Readout) (η : Angle) (i) (m) (s) :=
  angularLp (fun θ => y s θ i / typical s - y s η i / typical s) m μ

lemma lp (he : η ≠ scar) (i) (hm : m < ⊤) :
    (fun s => (spread μ y η i m s).toReal) =O[soon] (fun s => noise s / typical s) ∧
    (∀ᶠ s in soon, spread μ y η i m s < ⊤) := by
  obtain ⟨C, _, hc⟩ := h.centered he
  obtain ⟨g, gi, hg⟩ := h.dominate (v := fun s θ => y s θ i - y s η i) hm
    (hc.mono fun _ hs θ => hs θ i)
  have bound : ∀ᶠ s in soon,
      spread μ y η i m s ≤ eLpNorm ((noise s / typical s) • g) m μ := by
    filter_upwards [hg, typical_pos, h.component i] with s hs hp hmeas
    have hy : AEStronglyMeasurable (fun θ => y s θ i / typical s - y s η i / typical s) μ :=
      ((hmeas.div_const _).sub aemeasurable_const).aestronglyMeasurable
    rw [spread, angularLp_eq _ hy]
    apply eLpNorm_mono_ae hy
    filter_upwards [hs] with θ ht
    rw [← sub_div, norm_div, norm_of_nonneg hp.le]
    refine (div_le_div_of_nonneg_right ht hp.le).trans ?_
    rw [mul_div_right_comm]
    exact le_abs_self _
  have small (a : ℝ) := (gi.const_smul a).eLpNorm_lt_top
  refine ⟨makeO ((eLpNorm g m μ).toReal) ?_, bound.mono fun _ hb => hb.trans_lt (small _)⟩
  filter_upwards [bound, noise_pos, typical_pos] with s hb hn hp
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_mono (small _).ne hb).trans ?_
  rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm,
    norm_of_nonneg (div_pos hn hp).le, mul_comm]

lemma tendsto_spread (he : η ≠ scar) (i) (hm : m < ⊤) :
    Tendsto (spread μ y η i m) soon (𝓝 0) := by
  obtain ⟨b, hi⟩ := h.lp he i hm
  have v := ENNReal.tendsto_ofReal (b.trans_tendsto noise_typical.tendsto_div_nhds_zero)
  rw [ENNReal.ofReal_zero] at v
  exact v.congr' (hi.mono fun _ hs => ENNReal.ofReal_toReal hs.ne)

section Limits

omit h [IsProbabilityMeasure μ]

/-- Vanishing distance in Lᵐ. -/
def Vanish (μ : Measure Angle) (m : ENNReal) (x y : ℕ → Angle → ℝ) : Prop :=
  Tendsto (fun n => angularLp (x n - y n) m μ) atTop (𝓝 0)

variable {x z t : ℕ → Angle → ℝ}

lemma Vanish.symm (h : Vanish μ m x z) : Vanish μ m z x :=
  h.congr fun _ => angularLp_sub_comm ..

def Measured (μ : Measure Angle) (x : ℕ → Angle → ℝ) :=
  ∀ᶠ n in atTop, AEStronglyMeasurable (x n) μ

lemma measured_const (v : ℕ → ℝ) : Measured μ (fun n _ => v n) :=
  .of_forall fun _ => aestronglyMeasurable_const

lemma Vanish.trans (h : Vanish μ m x z) (k : Vanish μ m z t) (hm : 1 ≤ m)
    (mx : Measured μ x) (mz : Measured μ z) (mt : Measured μ t) :
    Vanish μ m x t := by
  unfold Vanish at *
  have both := h.add k
  rw [add_zero] at both
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds both
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [mx, mz, mt] with n a b c
  rw [angularLp_eq _ (a.sub b), angularLp_eq _ (b.sub c), angularLp_eq _ (a.sub c)]
  simpa only [sub_add_sub_cancel] using
    eLpNorm_add_le (f := x n - z n) (g := z n - t n) (μ := μ) hm

end Limits

omit h in
lemma vanish_scalar {v : ℕ → ℝ} {g : Angle → ℝ}
    (hm : m ∈ Ico 1 ⊤) (hg : MemLp g m μ) :
    Vanish μ m (fun n _ => v n) (fun _ => g) ↔
    ∃ a, Tendsto v atTop (𝓝 a) ∧ (∀ᵐ θ ∂μ, g θ = a) := by
  have h0 := (one_pos.trans_le hm.1).ne'
  have scal {a} (ha : Tendsto v atTop (𝓝 a)) :
      Vanish μ m (fun n _ => v n) (fun _ _ => a) := by
    refine (tendsto_iff_enorm_sub_tendsto_zero.mp ha).congr fun n => ?_
    change _ = angularLp (fun _ => v n - a) _ _
    rw [angularLp_eq _ aestronglyMeasurable_const]
    rw [eLpNorm_const' _ h0 hm.2.ne, measure_univ, ENNReal.one_rpow, mul_one]
  have gmeas := hg.aestronglyMeasurable
  constructor
  · intro h
    let a := ∫ θ, g θ ∂μ
    have ha : Tendsto v atTop (𝓝 a) := by
      refine tendsto_iff_enorm_sub_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
          (fun _ => zero_le) (fun n => ?_))
      rw [angularLp_eq _ (aestronglyMeasurable_const.sub gmeas)]
      have one := enorm_integral_le_lintegral_enorm (μ := μ) (fun θ => v n - g θ)
      erw [integral_sub (integrable_const _) (hg.integrable hm.1), integral_const,
        probReal_univ, one_smul,
        ← eLpNorm_one_eq_lintegral_enorm (aestronglyMeasurable_const.sub gmeas)] at one
      exact one.trans (eLpNorm_le_eLpNorm_of_exponent_le hm.1)
    have van := h.symm.trans (scal ha) hm.1 (.of_forall fun _ => gmeas)
      (measured_const _) (measured_const _)
    have hz := tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds van .rfl
    rw [angularLp_eq _ (gmeas.sub aestronglyMeasurable_const)] at hz
    have eq := (eLpNorm_eq_zero_iff h0).mp hz
    exact ⟨a, ha, eq.mono fun _ e => sub_eq_zero.mp e⟩
  · rintro ⟨a, ha, he⟩
    refine (scal ha).congr fun n => ?_
    rw [angularLp_eq _ (aestronglyMeasurable_const.sub aestronglyMeasurable_const),
      angularLp_eq _ (aestronglyMeasurable_const.sub gmeas)]
    apply eLpNorm_congr_ae
    filter_upwards [he] with θ ht
    exact congrArg (fun z => v n - z) ht.symm

omit [IsProbabilityMeasure μ] in
lemma fixed_error (he : η ≠ scar) (i) :
    (fun s => y s η i - F.center s) =O[soon] noise := by
  obtain ⟨C, _, hc⟩ := h.at_ordinary he
  exact makeO C (hc.mono fun _ hs => hs i)

omit h [IsProbabilityMeasure μ] in
lemma qbound {p a b : ℝ} (hp : 0 < p) {x : Angle → ℝ} (lo : ∀ θ, a ≤ x θ)
    (hi : p ≤ μ.real {θ | x θ ≤ b}) :
    quantile μ x p ∈ Icc a b := by
  have lower (t) (ht : p ≤ μ.real {θ | x θ ≤ t}) : a ≤ t := by
    obtain ⟨θ,hx⟩ := nonempty_of_measure_ne_zero
      (ENNReal.toReal_pos_iff.mp (hp.trans_le ht)).1.ne'
    exact (lo θ).trans hx
  exact ⟨le_csInf ⟨_, hi⟩ lower, csInf_le ⟨_, lower⟩ hi⟩

lemma fixed_quant (i) (p : ℝ) (hp : p ∈ Ioo 0 1) :
    let x := fun s => quantile μ (fun θ => y s θ i / typical s) p
    VReading f scr w x ∧ ∀ η, η ≠ scar →
      (fun s => x s - y s η i / typical s) =O[soon] (fun s => noise s / typical s) := by
  intro x
  let z s := x s * typical s
  have e : fine z = x := by
    funext s
    by_cases ht : typical s = 0
    · rw [fine, ht, div_zero]
      have hi : p ≤ μ.real {θ | y s θ i / typical s ≤ 0} := by simpa [ht] using hp.2.le
      have lo := qbound hp.1 (a := 0) (fun _ => by simp [ht]) hi
      exact le_antisymm lo.1 lo.2
    exact mul_div_cancel_right₀ (x s) ht
  suffices est : (fun s => z s - F.center s) =O[soon] noise by
    rw [← e]
    refine ⟨(F.typical_of est).normalized, fun η ne => ?_⟩
    simp only [fine, div_eq_mul_inv, ← sub_mul]
    refine IsBigO.mul ?_ (isBigO_refl (fun s => (typical s)⁻¹) soon)
    exact (est.sub (h.fixed_error ne i)).congr_left (fun _ => sub_sub_sub_cancel_right ..)
  obtain ⟨C,_,err⟩ := h.errors
  obtain ⟨D, small⟩ := ((h.rate.decay tendsto_id (neg_neg_of_pos h.pos)).eventually
    (ge_mem_nhds (sub_pos.mpr hp.2))).exists
  have large : p ≤ μ.real {θ | D < F.cost θ}ᶜ := by
    have m : MeasurableSet {θ | D < F.cost θ} := measurableSet_lt measurable_const F.meas
    rw [measureReal_compl m, probReal_univ, le_sub_comm]
    exact small
  refine makeO (C+1) ?_
  filter_upwards [err, typical_pos, noise_pos, noise_top.eventually (eventually_ge_atTop D)]
    with s hs tp np hi
  let d := (C+1) * noise s
  suffices x s ∈ Icc ((F.center s - d) / typical s) ((F.center s + d) / typical s) by
    unfold z
    rw [abs_sub_le_iff]
    unfold d at this
    exact ⟨by rarith [(le_div_iff₀ tp).mp this.2], by rarith [(div_le_iff₀ tp).mp this.1]⟩
  apply qbound hp.1
  · intro θ
    apply div_le_div_of_nonneg_right _ tp.le
    unfold d
    rarith [(abs_le.mp (hs θ i)).1, np, F.bump_nonneg s θ]
  · refine large.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_))
    filter_upwards [h.off] with θ ne le
    have cap : F.bump s θ ≤ D := (F.bump_cost ne s).trans (le_of_not_gt le)
    exact div_le_div_of_nonneg_right
      (by unfold d; rarith [(abs_le.mp (hs θ i)).2, cap, hi]) tp.le

omit [IsProbabilityMeasure μ] in
lemma ordinary (he : η ≠ scar) (i) : TypicalLaw f scr w (fun s => y s η i) :=
  F.typical_of (h.fixed_error he i)

lemma lp_sync (i) (hm : m ∈ Ico 1 ⊤) {g} (hg : MemLp g m μ)
    {u : ℕ → ℝ} (hu : Tendsto u atTop soon) :
    Tendsto (fun n => angularLp (fun θ => y (u n) θ i / typical (u n) - g θ) m μ)
      atTop (𝓝 0) ↔
    ∃ v, Tendsto (fine (baseline f scr w) ∘ u) atTop (𝓝 v) ∧ (∀ᵐ θ ∂μ, g θ = v) := by
  obtain ⟨η, he⟩ := h.off.exists
  let x n θ := y (u n) θ i / typical (u n)
  let v n := x n η
  have van : Vanish μ m x (fun n _ => v n) :=
    (h.tendsto_spread he i hm.2).comp hu
  have mx : Measured μ x := (hu.eventually (h.component i)).mono fun _ hs =>
    (hs.div_const _).aestronglyMeasurable
  have mg : Measured μ (fun _ => g) := .of_forall fun _ => hg.aestronglyMeasurable
  calc
    Vanish μ m x (fun _ => g) ↔ Vanish μ m (fun n _ => v n) (fun _ => g) :=
      ⟨fun a => van.symm.trans a hm.1 (measured_const _) mx mg,
       fun a => van.trans a hm.1 mx (measured_const _) mg⟩
    _ ↔ _ := (vanish_scalar hm hg).trans (exists_congr fun _ =>
      and_congr_left' ((h.ordinary he i).normalized.sync u hu _))

theorem statistics : Statistics f scr w scar μ q y where
  deviations := h.deviations
  mass_pos := h.mass_pos
  pressure := h.pressure
  concentration := h.concentration
  subcritical := h.subcritical
  mean := h.mean
  centered _ he :=
    ⟨fun _ => h.centered_dev he,
      fun i _ hm => (h.lp he i hm.2).1, h.quant he⟩
  memLp := h.lp_bounded
  lp_sync i _ hm _ hg _ hu := h.lp_sync i hm hg hu
  fixed_quant := h.fixed_quant
  sharp p hp η ne j := by
    refine ((h.sharp p hp).sub
      ((h.fixed_error ne j).const_mul_left (total p))).congr_left fun s => ?_
    rw [mul_sub, sub_sub_sub_cancel_right]
    rfl

end Sample
end Focus

/-! ## Top level -/

public theorem arrival {U W τ depth sky observers}
    (hf : f.Valid) (hs : f.Allows scr) (hw : w.Valid f)
    (gains : w.Gains scr U W) (twin : Twin f.d τ)
    (depths : DepthLaw w scar depth)
    (data : FlightData w.T τ U W depth sky observers) :
    ArrivalLaw f scr w scar τ sky observers ∧ Passage f scr w scar τ sky observers U W depth := by
  let p : Path f scr w := ⟨U, W, τ, hf, hs, hw, gains, twin⟩
  have passage := p.passage depths data
  obtain ⟨F, model⟩ := p.focus depths data
  obtain ⟨C, _, global⟩ := model.sky
  exact ⟨{
    valid := hw
    clocks := twin
    baseline_law := F.base
    typical_scale := typical_mid
    passage := ⟨_, _, _, passage⟩
    sky_valid := global.mono fun _ h θ => (h θ).valid
    sky_ends i ε hp := by
      filter_upwards [global, F.gap_small C i hp] with s ok h θ
      exact h _ _ (ok θ)
    sky_redshift i ε hp := by
      filter_upwards [global, F.freq_small C i hp] with s ok h θ
      exact h _ _ (ok θ)
    measured := data.measured
    fixed_sky θ := F.fixed (global.mono fun _ h => h θ)
    fixed_observer θ tr h := by
      obtain ⟨_, _, got⟩ := model.watch θ tr h
      exact F.fixed got
    scar_null := area_singleton scar
    surveys := data.surveys
    statistics μ q y d observe := by
      have := d.prob
      exact (model.sample (F.detector_tails d) observe).statistics
  }, passage⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs
