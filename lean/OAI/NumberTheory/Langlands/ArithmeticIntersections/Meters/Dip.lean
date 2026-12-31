module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Slice

/-!
# Dipola pricing: integrated surplus estimate

After pairing opposite slopes the bill has marginal base + shift + directed deficits. Integrate the latter with explicit kernel bounds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Filter MeasureTheory Set Real Measurements
open scoped ENNReal Topology

/-- Receipt for a pair price at displacement H ≥ 0:
parameters base = sum of prices, variance (target squared distance), gap at zero,
and cutoff controlling lower bound convergence. -/
structure Dip (H mass base energy gap cutoff : ℝ) (price : ℝ≥0∞) : Prop where
  finite : price ≠ ∞
  zero : H = 0 → price.toReal = (base + gap)/2
  hi : 0 < H → 4*H*(price.toReal - base/2 - H*mass) ≤ energy
  lo : 0 < H → kappa (cutoff/H) * energy ≤ 4*H*(price.toReal - base/2 - H*mass)

lemma Dip.build {H m c e g B : ℝ} {price : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
    (hp : price = ENNReal.ofReal r) (hz : H = 0 → r = (c+g)/2)
    (hb : 0 < H → 4*H*(r-c/2-H*m) ∈ Icc (kappa (B/H)*e) e) :
    Dip H m c e g B price := by
  rw [hp]; constructor
  · exact ENNReal.ofReal_ne_top
  · rwa [ENNReal.toReal_ofReal hr]
  · rw [ENNReal.toReal_ofReal hr]; exact fun h => (hb h).2
  · rw [ENNReal.toReal_ofReal hr]; exact fun h => (hb h).1

lemma Dip.add {H B m c e g m' c' e' g' : ℝ} {p q : ℝ≥0∞}
    (h : Dip H m c e g B p) (h' : Dip H m' c' e' g' B q) :
    Dip H (m+m') (c+c') (e+e') (g+g') B (p+q) where
  finite := ENNReal.add_ne_top.mpr ⟨h.finite,h'.finite⟩
  zero hz := by rw [ENNReal.toReal_add h.finite h'.finite, h.zero hz, h'.zero hz]; ring
  hi hz := by
    rw [ENNReal.toReal_add h.finite h'.finite]
    linarith only [h.hi hz, h'.hi hz]
  lo hz := by
    rw [ENNReal.toReal_add h.finite h'.finite]
    linarith only [h.lo hz, h'.lo hz]

lemma Dip.mul {H B m c e g k : ℝ} {p : ℝ≥0∞}
    (h : Dip H m c e g B p) (hk : 0 ≤ k) :
    Dip H (k*m) (k*c) (k*e) (k*g) B (ENNReal.ofReal k * p) where
  finite := ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.finite
  zero hz := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk, h.zero hz]; ring
  hi hz := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk]
    linarith only [mul_le_mul_of_nonneg_left (h.hi hz) hk]
  lo hz := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk]
    linarith only [mul_le_mul_of_nonneg_left (h.lo hz) hk]

lemma dip_limit {ι : Type*} {l : Filter ι} {H m c e g : ι → ℝ} {B v : ℝ}
    {p : ι → ℝ≥0∞} (hh : Tendsto H l atTop) (he : Tendsto e l (𝓝 v))
    (hd : ∀ᶠ i in l, Dip (H i) (m i) (c i) (e i) (g i) B (p i)) :
    Tendsto (fun i => 4*H i*((p i).toReal-c i/2-H i*m i)) l (𝓝 v) := by
  have hk : Tendsto (fun i => kappa (B / H i)) l (𝓝 (kappa 0)) :=
    continuous_kappa.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop hh)
  have hke := hk.mul he
  rw [kappa_zero, one_mul] at hke
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hke he ?_ ?_
  · filter_upwards [hd, hh.eventually (eventually_gt_atTop 0)] with i hi hi' using hi.lo hi'
  · filter_upwards [hd, hh.eventually (eventually_gt_atTop 0)] with i hi hi' using hi.hi hi'

open ENNReal (ofReal)

/-- Kernel data for the estimate. -/
structure Dipola (r : ℝ → ℝ) (e g B : ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ y → 0 ≤ r y
  integrable : IntegrableOn r (Ioi 0)
  tail : ∀ y, 0 < y → B ≤ y → r y = 0
  zero : r 0 = g
  energy : 2 * (∫ y in Ioi 0, r y) = e

private theorem shiftMoment {H : ℝ} (hH : 0 < H) (r : ℝ → ℝ) :
    (∫⁻ y in Ioi 0, ofReal (r (H*y)) ∂slopeMeasure) =
    ∫⁻ x in Ioi 0, ofReal (kappa (x/H) * r x / (2*H)) := by
  rw [slope_density]
  let f : ℝ → ℝ := fun x => x / H
  have hi : Function.Injective f := fun _ _ h => (div_left_inj' hH.ne').mp h
  have he : f '' Ioi 0 = Ioi 0 := by
    ext y; constructor
    · rintro ⟨x,hx,rfl⟩; exact div_pos hx hH
    · intro hy; exact ⟨y*H,mul_pos hy hH,mul_div_cancel_right₀ _ hH.ne'⟩
  have hd (x : ℝ) : HasDerivAt f (1 / H) x := (hasDerivAt_id' x).div_const H
  nth_rw 1 [← he]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun x _ => (hd x).hasDerivWithinAt) hi.injOn]
  congr 1; funext x
  unfold f
  rw [mul_div_cancel₀ _ hH.ne', abs_of_pos (by positivity : 0 < 1 / H),
    ← ENNReal.ofReal_mul (div_nonneg (kappa_pos _).le (by norm_num)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / H)]
  congr 1; ring

private theorem residue {H B e g : ℝ} {r : ℝ → ℝ} (hH : 0 ≤ H)
    (hr : Dipola r e g B) :
    ∃ w : ℝ, 0 ≤ w ∧
      (∫⁻ y in Ioi 0, ofReal (r (H*y)) ∂slopeMeasure) = ofReal w ∧
      (H = 0 → w = g/2) ∧ (0 < H → 4*H*w ∈ Icc (kappa (B/H)*e) e) := by
  rcases hH.eq_or_lt with hz|hp
  · subst H
    have := hr.nonneg 0 le_rfl
    rw [hr.zero] at this
    exact ⟨g/2, by positivity,
      by simp only [zero_mul, hr.zero, setLIntegral_const, slope_Ioi,
          ← ENNReal.ofReal_mul this]; ring_nf,
      fun _ => rfl, by simp⟩
  let f := fun x => kappa (x/H) * r x
  have hf (x) (hx : 0 < x) :
      f x ∈ Icc (kappa (B/H)*r x) (r x) := by
    have hx' : x/H ∈ Ici 0 := div_nonneg hx.le hH
    constructor
    · rcases le_total B x with h|h
      · unfold f; rw [hr.tail x hx h]; simp
      refine mul_le_mul_of_nonneg_right (kappa_antitone hx'
        (div_nonneg (hx.le.trans h) hH) ?_) (hr.nonneg _ hx.le)
      gcongr
    · have := kappa_antitone self_mem_Ici hx' hx'
      rw [kappa_zero] at this
      exact mul_le_of_le_one_left (hr.nonneg _ hx.le) this
  have hf0 (x) (hx : 0 < x) : 0 ≤ f x :=
    mul_nonneg (kappa_pos _).le (hr.nonneg _ hx.le)
  have hi : IntegrableOn f (Ioi 0) := by
    apply hr.integrable.mono'
    · exact (continuous_kappa.comp (by fun_prop)).aestronglyMeasurable.mul
        hr.integrable.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [norm_of_nonneg (hf0 x hx)]
      exact (hf x hx).2
  refine ⟨(∫ x in Ioi 0, f x) / (2*H), div_nonneg
    (setIntegral_nonneg measurableSet_Ioi hf0) (by positivity), ?_,
    fun h => absurd h hp.ne', fun _ => ?_⟩
  · rw [shiftMoment hp, ← integral_div,
      ofReal_integral_eq_lintegral_ofReal (hi.div_const _)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact div_nonneg (hf0 x hx) (by positivity)
  · rw [show ∀ x, 4*H*(x/(2*H)) = 2*x from fun x => by field_simp; ring, ← hr.energy]
    constructor
    · rw [mul_left_comm, ← integral_const_mul]
      gcongr 1
      exact setIntegral_mono_on (hr.integrable.const_mul _) hi measurableSet_Ioi (fun x hx => (hf x hx).1)
    · gcongr 1
      exact setIntegral_mono_on hi hr.integrable measurableSet_Ioi (fun x hx => (hf x hx).2)

theorem dip {a b H m c e g B : ℝ} {r : ℝ → ℝ} (hH : 0 ≤ H) (hm : 0 ≤ m)
    (hc : 0 ≤ c) (hr : Dipola r e g B) {f : Plane → ℝ≥0∞}
    (hf : AEMeasurable f (strip a b))
    (he : ∀ y : ℝ, 0 < y →
      slice a b f y + slice a b f (-y) = ofReal (c + 2*m*H*y + r (H*y))) :
    Dip H m c e g B (∫⁻ z, f z ∂(strip a b)) := by
  obtain ⟨w,hw,hwe,hwz,hwp⟩ := residue hH hr
  apply Dip.build (by positivity : 0 ≤ c/2+H*m+w)
  · rw [slice_read hf]
    trans ∫⁻ y in Ioi 0, (ofReal c + ofReal (2*m*H) * ofReal y) +
      ofReal (r (H*y)) ∂slopeMeasure
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      change 0 < y at hy
      rw [he y hy, ENNReal.ofReal_add (by positivity) (hr.nonneg _ (by positivity)),
        ENNReal.ofReal_add hc (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ 2*m*H)]
    · rw [lintegral_add_left (by fun_prop), lintegral_add_left measurable_const,
        lintegral_const_mul _ (by fun_prop), slope_moment, setLIntegral_const, slope_Ioi, hwe,
        ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*m*H),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) hw]
      ring_nf
  · intro hz; rw [hwz hz, hz]; ring
  · intro hp; rw [show c/2+H*m+w-c/2-H*m = w by ring]; exact hwp hp


/-- Evaluate a slice at slope `y`. -/
lemma slice_real {a b y : ℝ} {f : Plane → ℝ≥0∞} {p n : ℝ → ℝ}
    (h : ∀ u ∈ Ioc a b, let x := exp (-u)
        (ofReal (exp u) * f ⟨x, y*x⟩ = ofReal (p u) ∧ 0 ≤ p u) ∧
        (ofReal (exp u) * f ⟨-x, y*(-x)⟩ = ofReal (n u) ∧ 0 ≤ n u))
    (hp : IntegrableOn p (Ioc a b)) (hn : IntegrableOn n (Ioc a b)) {v : ℝ}
    (hv : v = (∫ u in Ioc a b, p u) + (∫ u in Ioc a b, n u)) :
    slice a b f y = ofReal v ∧ 0 ≤ v := by
  have hp' := setIntegral_nonneg measurableSet_Ioc
    (fun u hu => (h u hu).1.2) (μ := volume)
  have hn' := setIntegral_nonneg measurableSet_Ioc
    (fun u hu => (h u hu).2.2) (μ := volume)
  rw [hv]
  refine ⟨?_, add_nonneg hp' hn'⟩
  rw [slice, radialRead, ENNReal.ofReal_add hp' hn',
    ofReal_integral_eq_lintegral_ofReal hp, ofReal_integral_eq_lintegral_ofReal hn]
  · congr 1
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using (h u hu).1.1
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using (h u hu).2.1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using (h u hu).2.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using (h u hu).1.2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
