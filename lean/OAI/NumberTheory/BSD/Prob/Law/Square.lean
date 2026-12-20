module

public import OAI.NumberTheory.BSD.Prob.Law.Basic
import OAI.NumberTheory.HeckeWeil.AR.Strike
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Quadratic moments

Including area and variance laws allowing *infinite* second moment.
All means and moments except `avg` are unnormalized.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.BSD.Law

variable {m n : Law} {x : ℝ}

def eSecond (m : Law) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (x^2) ∂m.μ

def avg (m : Law) : ℝ := m.mean / m.mass

def center (m : Law) : Law := m.shift (-m.avg)

def eVar (m : Law) : ℝ≥0∞ := m.center.eSecond

def variance (m : Law) : ℝ := m.center.second

lemma eSecond_lt_top : m.eSecond < ⊤ ↔ m.Sq := by
  rw [eSecond, ← hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg x)]
  exact ⟨fun h => ⟨by fun_prop, h⟩, fun h => h.2⟩

@[simp] lemma eSecond_toReal (m : Law) : m.eSecond.toReal = m.second :=
  (integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => sq_nonneg x) (by fun_prop)).symm

lemma ofReal_second (h : m.Sq) : ENNReal.ofReal m.second = m.eSecond := by
  rw [← eSecond_toReal, ENNReal.ofReal_toReal (eSecond_lt_top.mpr h).ne]

@[simp] lemma second_nonneg (m : Law) : 0 ≤ m.second :=
  integral_nonneg fun _ => sq_nonneg _

lemma Sq.int (h : m.Sq) : Integrable (fun x => x^2) m.μ := h

lemma eSecond_mono (h : m ≤ n) : m.eSecond ≤ n.eSecond :=
  lintegral_mono' (μ_le.mpr h) le_rfl

lemma Sq.mono (hn : n.Sq) (h : m ≤ n) : m.Sq :=
  hn.int.mono_measure (μ_le.mpr h)

lemma second_mono (hn : n.Sq) (h : m ≤ n) : m.second ≤ n.second :=
  integral_mono_measure (μ_le.mpr h) (.of_forall fun _ => sq_nonneg _) hn

lemma Sq.restrict (h : m.Sq) (S : Set ℝ) : (m.restrict S).Sq := h.int.restrict

@[simp] lemma eSecond_zero : (0 : Law).eSecond = 0 := by simp [eSecond]
@[simp] lemma second_zero : (0 : Law).second = 0 := by simp [second]
@[simp] lemma Sq.zero : (0 : Law).Sq := by simp [Sq]

@[simp] lemma eSecond_dirac (x : ℝ) : (dirac x).eSecond = ENNReal.ofReal (x^2) := by
  simp [eSecond, μ_dirac]

@[simp] lemma second_dirac (x : ℝ) : (dirac x).second = x^2 := by simp [second, μ_dirac]

@[simp] lemma sq_dirac (x : ℝ) : (dirac x).Sq := by simp [← eSecond_lt_top]

@[simp] lemma eSecond_one : (1 : Law).eSecond = 0 := by simp only [← dirac_zero, eSecond_dirac]; simp
@[simp] lemma second_one : (1 : Law).second = 0 := by simp only [← dirac_zero, second_dirac]; simp
@[simp] lemma Sq.one : (1 : Law).Sq := sq_dirac 0

@[simp] lemma eSecond_add (m n : Law) : (m+n).eSecond = m.eSecond + n.eSecond :=
  lintegral_add_measure ..

@[simp] lemma sq_add : (m+n).Sq ↔ m.Sq ∧ n.Sq := by simp [← eSecond_lt_top]
lemma Sq.add (hm : m.Sq) (hn : n.Sq) : (m+n).Sq := sq_add.mpr ⟨hm,hn⟩

lemma second_add (hm : m.Sq) (hn : n.Sq) : (m+n).second = m.second + n.second :=
  integral_add_measure hm hn

lemma eSecond_sum {ι : Type*} (s : Finset ι) (m : ι → Law) :
    (∑ i ∈ s, m i).eSecond = ∑ i ∈ s, (m i).eSecond := by
  classical
  induction s using Finset.induction_on <;> simp [*]

lemma sq_sum {ι : Type*} (s : Finset ι) (m : ι → Law) :
    (∑ i ∈ s, m i).Sq ↔ ∀ i ∈ s, (m i).Sq := by
  classical
  induction s using Finset.induction_on <;> simp [*]

lemma second_sum {ι : Type*} {s : Finset ι} {m : ι → Law} (h : ∀ i ∈ s, (m i).Sq) :
    (∑ i ∈ s, m i).second = ∑ i ∈ s, (m i).second := by
  simp only [← eSecond_toReal, eSecond_sum]
  exact ENNReal.toReal_sum (fun i hi => (eSecond_lt_top.mpr (h i hi)).ne)

@[simp] lemma eSecond_smul (c : ℝ≥0) (m : Law) :
    (c • m).eSecond = c * m.eSecond := lintegral_smul_measure ..

@[simp] lemma second_smul (c : ℝ≥0) (m : Law) :
    (c • m).second = c * m.second := integral_smul_nnreal_measure ..

@[simp] lemma sq_smul {c : ℝ≥0} : (c • m).Sq ↔ c = 0 ∨ m.Sq := by
  simp [← eSecond_lt_top, ENNReal.mul_lt_top_iff]
  grind [ENNReal.zero_lt_top]

lemma Sq.smul (hm : m.Sq) (c : ℝ≥0) : (c • m).Sq := sq_smul.mpr (.inr hm)

lemma eSecond_amp (m : Law) (c : ℝ) : (m.amp c).eSecond = ENNReal.ofReal c * m.eSecond :=
  eSecond_smul c.toNNReal _

lemma second_amp (m : Law) {c : ℝ} (hc : 0 ≤ c) : (m.amp c).second = c * m.second := by
  rw [amp, second_smul, Real.coe_toNNReal _ hc]

lemma Sq.amp (hm : m.Sq) (c : ℝ) : (m.amp c).Sq := hm.smul c.toNNReal

section
variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
  (f : α → ℝ) (hf : Integrable f μ)

lemma sq_of : (of μ f hf).Sq ↔ Integrable (fun x => f x ^ 2) μ :=
  integrable_map_measure (by fun_prop) hf.aemeasurable

lemma second_of : (of μ f hf).second = ∫ x, f x ^ 2 ∂μ :=
  integral_of _ _ _ (by fun_prop)

lemma eSecond_of : (of μ f hf).eSecond = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ :=
  lintegral_map' (by fun_prop) hf.aemeasurable

end

@[simp] lemma eSecond_scale (m : Law) (c : ℝ) :
    (m.scale c).eSecond = ENNReal.ofReal (c^2) * m.eSecond := by
  rw [scale, eSecond_of]
  simp only [mul_pow, ENNReal.ofReal_mul (sq_nonneg c)]
  exact lintegral_const_mul _ (by fun_prop)

@[simp] lemma second_scale (m : Law) (c : ℝ) :
    (m.scale c).second = c^2 * m.second := by
  rw [scale, second_of]
  simp only [mul_pow, integral_const_mul]
  rfl

@[simp] lemma sq_scale {c : ℝ} : (m.scale c).Sq ↔ c = 0 ∨ m.Sq := by
  simp [← eSecond_lt_top, ENNReal.mul_lt_top_iff]
  have : c ^ 2 ≤ 0 ↔ c = 0 := by rw [← not_lt, sq_pos_iff, not_not]
  grind [ENNReal.zero_lt_top]

lemma Sq.scale (hm : m.Sq) (c : ℝ) : (m.scale c).Sq := sq_scale.mpr (.inr hm)

@[simp] lemma eSecond_rev (m : Law) : m.rev.eSecond = m.eSecond := by simp [rev]
@[simp] lemma second_rev (m : Law) : m.rev.second = m.second := by simp [rev]
@[simp] lemma sq_rev : m.rev.Sq ↔ m.Sq := by simp [rev]

lemma Sq.shift (h : m.Sq) (c : ℝ) : (m.shift c).Sq := by
  rw [Sq, μ_shift, integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, add_sq]
  exact (h.int.add ((m.int.const_mul 2).mul_const c)).add (integrable_const _)

@[simp] lemma sq_shift (c : ℝ) : (m.shift c).Sq ↔ m.Sq := by
  have e : (m.shift c).shift (-c) = m := by simp [shift, mul_assoc, ← dirac_add]
  exact ⟨fun h => e ▸ h.shift (-c), fun h => h.shift c⟩

lemma second_shift (h : m.Sq) (c : ℝ) :
    (m.shift c).second = m.second + 2 * m.mean * c + m.mass * c^2 := by
  rw [second, μ_shift, integral_map (by fun_prop) (by fun_prop)]
  simp only [add_sq]
  rw [integral_add (f := fun x => x^2 + 2*x*c) (h.int.add ((m.int.const_mul 2).mul_const c)) (integrable_const _),
    integral_add h ((m.int.const_mul 2).mul_const c), integral_mul_const, integral_const_mul, integral_const]
  rfl

/-! ## Variance -/

@[simp] lemma avg_zero : (0 : Law).avg = 0 := by simp [avg]
@[simp] lemma avg_dirac (x : ℝ) : (dirac x).avg = x := by simp [avg]
@[simp] lemma avg_one : (1 : Law).avg = 0 := by simp [avg]

@[simp] lemma mass_mul_avg (m : Law) : m.mass * m.avg = m.mean := by
  by_cases h : m = 0
  · simp [h]
  · rw [avg, mul_div_cancel₀ _ (mass_pos.mpr h).ne']

@[simp] lemma avg_mul_mass (m : Law) : m.avg * m.mass = m.mean := by rw [mul_comm, mass_mul_avg]

lemma avg_shift (hm : m ≠ 0) (x : ℝ) : (m.shift x).avg = m.avg + x := by
  cash [(m.shift x).mass_mul_avg, mean_shift m x, mass_shift m x, m.mass_mul_avg, mass_pos.mpr hm]

lemma avg_mul (hm : m ≠ 0) (hn : n ≠ 0) : (m*n).avg = m.avg + n.avg := by
  unfold avg
  rw [mass_mul, mean_mul]
  have ha := mass_pos.mpr hm
  have hb := mass_pos.mpr hn
  field_simp

@[simp] lemma mean_center (m : Law) : m.center.mean = 0 := by simp [center]
@[simp] lemma mass_center (m : Law) : m.center.mass = m.mass := by simp [center]
@[simp] lemma sq_center : m.center.Sq ↔ m.Sq := by simp [center]
@[simp] lemma center_shift (m : Law) (x : ℝ) : (m.shift x).center = m.center := by
  by_cases h : m = 0
  · simp [h, shift]

  · rw [center, avg_shift h, center, shift, shift, shift, mul_assoc, ← dirac_add]
    rw [show x + -(m.avg + x) = -m.avg by ring]

@[simp] lemma center_dirac (x : ℝ) : (dirac x).center = 1 := by
  simp [center, shift, ← dirac_add]

@[simp] lemma center_zero : (0 : Law).center = 0 := by simp [center, shift]
@[simp] lemma center_one : (1 : Law).center = 1 := center_dirac 0

lemma center_mul (m n : Law) : (m*n).center = m.center * n.center := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [center, center, center, avg_mul hm hn, neg_add, shift, shift, shift, dirac_add]
  ac_rfl

@[simp] lemma eVar_toReal (m : Law) : m.eVar.toReal = m.variance := eSecond_toReal _
lemma eVar_lt_top : m.eVar < ⊤ ↔ m.Sq := eSecond_lt_top.trans sq_center

lemma ofReal_variance (h : m.Sq) : ENNReal.ofReal m.variance = m.eVar :=
  ofReal_second (sq_center.mpr h)

@[simp] lemma variance_nonneg (m : Law) : 0 ≤ m.variance := second_nonneg _

lemma second_shift_eq (h : m.Sq) (x : ℝ) :
    (m.shift x).second = m.variance + m.mass * (m.avg + x)^2 := by
  rw [second_shift h, variance, center, second_shift h, ← mass_mul_avg]
  ring

lemma second_eq (h : m.Sq) : m.second = m.variance + m.mass * m.avg^2 := by
  simpa [shift] using second_shift_eq h 0

lemma eSecond_shift_eq (m : Law) (x : ℝ) :
    (m.shift x).eSecond = m.eVar + ENNReal.ofReal (m.mass * (m.avg + x)^2) := by
  by_cases h : m.Sq
  · rw [← ofReal_second (h.shift x), second_shift_eq h,
      ENNReal.ofReal_add m.variance_nonneg (mul_nonneg m.mass_nonneg (sq_nonneg _)),
      ofReal_variance h]
  · rw [not_lt_top_iff.mp (eVar_lt_top.not.mpr h), top_add]
    exact not_lt_top_iff.mp (by simpa [eSecond_lt_top] using h)

lemma eSecond_eq (m : Law) : m.eSecond = m.eVar + ENNReal.ofReal (m.mass * m.avg^2) := by
  simpa [shift] using eSecond_shift_eq m 0

lemma mean_sq_le_second (h : m.Sq) : m.mean ^ 2 ≤ m.mass * m.second := by
  rw [second_eq h, ← mass_mul_avg]
  nlinarith [mul_nonneg m.mass_nonneg m.variance_nonneg]

@[simp] lemma eVar_shift (m : Law) (x : ℝ) : (m.shift x).eVar = m.eVar := by simp [eVar]
@[simp] lemma variance_shift (m : Law) (x : ℝ) : (m.shift x).variance = m.variance := by simp [variance]
@[simp] lemma eVar_zero : (0 : Law).eVar = 0 := by simp [eVar]
@[simp] lemma variance_zero : (0 : Law).variance = 0 := by simp [variance]
@[simp] lemma eVar_dirac (x : ℝ) : (dirac x).eVar = 0 := by simp [eVar]
@[simp] lemma variance_dirac (x : ℝ) : (dirac x).variance = 0 := by simp [variance]
@[simp] lemma eVar_one : (1 : Law).eVar = 0 := eVar_dirac 0
@[simp] lemma variance_one : (1 : Law).variance = 0 := variance_dirac 0

lemma avg_smul {c : ℝ≥0} (hc : c ≠ 0) (m : Law) : (c • m).avg = m.avg := by
  simp [avg, mul_div_mul_left _ _ (show (c : ℝ) ≠ 0 by exact_mod_cast hc)]

@[simp] lemma center_smul (c : ℝ≥0) (m : Law) : (c • m).center = c • m.center := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [center, avg_smul hc, shift]

@[simp] lemma eVar_smul (c : ℝ≥0) (m : Law) : (c • m).eVar = c * m.eVar := by simp [eVar]
@[simp] lemma variance_smul (c : ℝ≥0) (m : Law) : (c • m).variance = c * m.variance := by simp [variance]

lemma eVar_amp (m : Law) (c : ℝ) : (m.amp c).eVar = ENNReal.ofReal c * m.eVar :=
  eVar_smul c.toNNReal _

lemma variance_amp (m : Law) {c : ℝ} (hc : 0 ≤ c) : (m.amp c).variance = c * m.variance := by
  rw [amp, variance_smul, Real.coe_toNNReal _ hc]

@[simp] lemma avg_scale (m : Law) (x : ℝ) : (m.scale x).avg = x * m.avg := by simp [avg, mul_div_assoc]
@[simp] lemma center_scale (m : Law) (x : ℝ) : (m.scale x).center = m.center.scale x := by
  apply μ_injective
  simp only [center, μ_shift, avg_scale, μ_scale]
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, mul_add]

@[simp] lemma eVar_scale (m : Law) (c : ℝ) : (m.scale c).eVar = ENNReal.ofReal (c^2) * m.eVar := by
  simp [eVar]

@[simp] lemma variance_scale (m : Law) (c : ℝ) : (m.scale c).variance = c^2 * m.variance := by
  simp [variance]

@[simp] lemma avg_rev (m : Law) : m.rev.avg = -m.avg := by simp [rev]
@[simp] lemma eVar_rev (m : Law) : m.rev.eVar = m.eVar := by simp [rev]
@[simp] lemma variance_rev (m : Law) : m.rev.variance = m.variance := by simp [rev]

/-! ## Convolution -/

lemma eSecond_mul (m n : Law) :
    (m*n).eSecond = ENNReal.ofReal m.mass * n.eVar
      + ENNReal.ofReal n.mass * (m.shift n.avg).eSecond := by
  have e (x : ℝ) :
      (∫⁻ y, ENNReal.ofReal ((x+y)^2) ∂n.μ)
        = n.eVar + ENNReal.ofReal n.mass * ENNReal.ofReal ((x+n.avg)^2) := by
    rw [← ENNReal.ofReal_mul n.mass_nonneg, add_comm x n.avg, ← eSecond_shift_eq,
      eSecond, μ_shift, lintegral_map (by fun_prop) (by fun_prop)]
    simp [add_comm]
  rw [eSecond, μ_mul, Measure.conv, lintegral_map (by fun_prop) (by fun_prop),
    lintegral_prod _ (by fun_prop)]
  simp_rw [e]
  rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ (by fun_prop),
    eSecond, μ_shift, lintegral_map (by fun_prop) (by fun_prop)]
  simp [mass, mul_comm]

lemma eVar_mul (m n : Law) : (m*n).eVar =
    m.eVar * ENNReal.ofReal n.mass + ENNReal.ofReal m.mass * n.eVar := by
  have ⟨h₁,h₂⟩ : n.center.eVar = n.eVar ∧ n.center.avg = 0 :=
    ⟨eVar_shift .., by simp [avg]⟩
  rw [eVar, center_mul, eSecond_mul, h₁, h₂, mass_center, mass_center, shift, dirac_zero,
    mul_one, ← eVar, add_comm, mul_comm]

lemma Sq.mul (hm : m.Sq) (hn : n.Sq) : (m*n).Sq := by
  rw [← eVar_lt_top, eVar_mul]
  have := eVar_lt_top.mpr hm
  have := eVar_lt_top.mpr hn
  finiteness

lemma sq_mul (hm : m ≠ 0) (hn : n ≠ 0) : (m*n).Sq ↔ m.Sq ∧ n.Sq := by
  have hm' := ENNReal.ofReal_pos.mpr (mass_pos.mpr hm)
  have hn' := ENNReal.ofReal_pos.mpr (mass_pos.mpr hn)
  rw [← eVar_lt_top, eVar_mul, ENNReal.add_lt_top, ENNReal.mul_lt_top_iff, ENNReal.mul_lt_top_iff,
    ← eVar_lt_top, ← eVar_lt_top]
  grind [ENNReal.zero_lt_top, ENNReal.ofReal_lt_top]

lemma variance_mul (hm : m.Sq) (hn : n.Sq) : (m*n).variance =
    m.variance * n.mass + m.mass * n.variance := by
  have := eVar_lt_top.mpr hm
  have := eVar_lt_top.mpr hn
  rw [← eVar_toReal, eVar_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp

lemma second_mul (hm : m.Sq) (hn : n.Sq) : (m*n).second =
    m.second * n.mass + m.mass * n.second + 2 * m.mean * n.mean := by
  by_cases hm' : m = 0
  · simp [hm']
  by_cases hn' : n = 0
  · simp [hn']
  rw [second_eq (hm.mul hn), variance_mul hm hn, second_eq hm, second_eq hn,
    avg_mul hm' hn', mass_mul, ← mass_mul_avg, ← mass_mul_avg]
  ring

/-! ## Area -/

private lemma both_eq (m : Law) :
    HeckeWeil.AR.Strike.both m.μ = fun s => 2 * (m.call s + m.put (-s)) := by
  ext s
  rw [← call_rev, HeckeWeil.AR.Strike.both, call, call, μ_rev]
  rfl

lemma eSecond_area (m : Law) : m.eSecond =
    2 * ∫⁻ s in Ioi 0, ENNReal.ofReal (m.call s + m.put (-s)) := by
  rw [eSecond, ← HeckeWeil.AR.Strike.sq_ennreal m.int, both_eq,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr
  intro s
  rw [ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma sq_area : m.Sq ↔ IntegrableOn (fun s => m.call s + m.put (-s)) (Ioi 0) := by
  rw [Sq, HeckeWeil.AR.Strike.sq_integrable_iff m.int, both_eq]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num)) _

lemma second_area (m : Law) : m.second = 2 * ∫ s in Ioi 0, m.call s + m.put (-s) := by
  rw [← eSecond_toReal, eSecond_area, integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun s => add_nonneg (m.call_nonneg s) (m.put_nonneg _))
    (by fun_prop), ENNReal.toReal_mul]
  norm_num

lemma put_le_of_call_le (hmass : m.mass = n.mass) (hmean : m.mean = n.mean)
    (hc : m.call ≤ n.call) : m.put ≤ n.put := fun s => by
  cash [m.call_sub_put s, n.call_sub_put s, hc s]

lemma eSecond_le (hc : m.call ≤ n.call) (hp : m.put ≤ n.put) : m.eSecond ≤ n.eSecond := by
  rw [eSecond_area, eSecond_area]
  exact mul_le_mul_right (lintegral_mono fun s => ENNReal.ofReal_le_ofReal (add_le_add (hc s) (hp (-s)))) _

lemma sq_of_le (hc : m.call ≤ n.call) (hp : m.put ≤ n.put) (hn : n.Sq) : m.Sq :=
  eSecond_lt_top.mp ((eSecond_le hc hp).trans_lt (eSecond_lt_top.mpr hn))

lemma second_le (hc : m.call ≤ n.call) (hp : m.put ≤ n.put) (hn : n.Sq) :
    m.second ≤ n.second := by
  rw [← eSecond_toReal, ← eSecond_toReal]
  exact ENNReal.toReal_mono (eSecond_lt_top.mpr hn).ne (eSecond_le hc hp)

lemma eq_of_second_le (hn : n.Sq) (hmass : m.mass = n.mass) (hmean : m.mean = n.mean)
    (hc : m.call ≤ n.call) (h : n.second ≤ m.second) : m = n :=
  let hm := sq_of_le hc (put_le_of_call_le hmass hmean hc) hn
  μ_injective <| (HeckeWeil.AR.Strike.dominance hm hn hmass hmean hc).resolve_right h.not_gt

lemma sq_of_bounds {a b : ℝ} (lo : m.Lower a) (hi : m.Upper b) : m.Sq := by
  apply (integrable_const (a^2 + b^2)).mono' (by fun_prop)
  filter_upwards [lo, hi] with x hx hx'
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rcases le_total x 0 with h|h <;> nlinarith

lemma absMean_sq_le_second (h : m.Sq) : m.absMean ^ 2 ≤ m.mass * m.second := by
  let n := of m.μ (fun x => |x|) m.int.abs
  have hn : n.Sq := by simpa [n, sq_of] using h.int
  simpa [n, mean_of, mass_of, second_of] using! mean_sq_le_second hn

lemma call_put_le_second (h : m.Sq) {s : ℝ} (hs : 0 ≤ s) :
    4 * s * (m.call s + m.put (-s)) ≤ m.second := by
  rw [call, put, ← integral_add (m.call_int s) (m.put_int (-s)), ← integral_const_mul]
  apply integral_mono (((m.call_int s).add (m.put_int (-s))).const_mul _) h
  intro x
  change 4 * s * (max (x-s) 0 + max (-s-x) 0) ≤ _
  cash [sq_nonneg (x-2*s), sq_nonneg (x+2*s), sq_nonneg x]

end OAI.NumberTheory.BSD.Law
