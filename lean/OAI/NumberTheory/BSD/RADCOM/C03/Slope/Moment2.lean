module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv

/-!
# Second moment of a slope law

Totals, like `SLaw.moment`. Both extended nonnegative (`moment2`)
and real (`ms`) versions. For real-valued identities use under `Square`.
-/

namespace OAI.NumberTheory.BSD.RADCOM.SLaw
open MeasureTheory Set
open scoped ENNReal NNReal

public noncomputable section

@[expose] def moment2 (a : SLaw) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂a.μ

@[expose] def ms (a : SLaw) : ℝ :=
  ∫ x, x ^ 2 ∂a.μ

@[expose] def Square (a : SLaw) : Prop :=
  Integrable (fun x ↦ x ^ 2) a.μ

variable {a b : SLaw}

lemma square_iff : a.Square ↔ a.moment2 ≠ ∞ := by
  rw [moment2, ← lt_top_iff_ne_top, ← hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ sq_nonneg x)]
  exact ⟨fun h => h.2, fun h => ⟨by fun_prop, h⟩⟩

lemma Square.integrable (h : a.Square) : Integrable (fun x ↦ x ^ 2) a.μ := h

lemma Square.moment2_ne_top (h : a.Square) : a.moment2 ≠ ∞ := square_iff.mp h

@[simp] lemma toReal_moment2 (a : SLaw) : a.moment2.toReal = a.ms :=
  (integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ sq_nonneg x) (by fun_prop)).symm

lemma ofReal_ms (h : a.Square) : ENNReal.ofReal a.ms = a.moment2 := by
  rw [← toReal_moment2, ENNReal.ofReal_toReal h.moment2_ne_top]

lemma ms_nonneg (a : SLaw) : 0 ≤ a.ms := integral_nonneg fun x ↦ sq_nonneg x

@[simp] lemma moment2_zero : (0 : SLaw).moment2 = 0 := by simp [moment2]

@[simp] lemma ms_zero : (0 : SLaw).ms = 0 := by simp [ms]

@[simp] lemma square_zero : (0 : SLaw).Square := by simp [square_iff]

@[simp] lemma moment2_dirac (t) : (dirac t).moment2 = ENNReal.ofReal (t^2) := by simp [moment2]

@[simp] lemma ms_dirac (t) : (dirac t).ms = t^2 := by simp [ms]

@[simp] lemma square_dirac (t) : (dirac t).Square := by simp [square_iff]

@[simp] lemma moment2_one : (1 : SLaw).moment2 = 0 := by simp [moment2]

@[simp] lemma ms_one : (1 : SLaw).ms = 0 := by simp [ms]

@[simp] lemma square_one : (1 : SLaw).Square := by simp [square_iff]

@[simp] lemma moment2_add (a b : SLaw) : (a+b).moment2 = a.moment2 + b.moment2 :=
  lintegral_add_measure _ _ _

@[simp] lemma square_add : (a+b).Square ↔ a.Square ∧ b.Square := by
  simp [square_iff]

lemma Square.add (ha : a.Square) (hb : b.Square) : (a+b).Square :=
  square_add.mpr ⟨ha,hb⟩

lemma ms_add (ha : a.Square) (hb : b.Square) : (a+b).ms = a.ms + b.ms :=
  integral_add_measure ha hb

variable {ι : Type*} {s : Finset ι} {f : ι → SLaw}

@[simp] lemma moment2_sum : (∑ i ∈ s, f i).moment2 = ∑ i ∈ s, (f i).moment2 := by
  classical
  induction s using Finset.induction <;> simp_all

@[simp] lemma square_sum : (∑ i ∈ s, f i).Square ↔ ∀ i ∈ s, (f i).Square := by
  simp [square_iff]

lemma ms_sum (h : ∀ i ∈ s, (f i).Square) :
    (∑ i ∈ s, f i).ms = ∑ i ∈ s, (f i).ms := by
  simp_rw [← toReal_moment2, moment2_sum]
  exact ENNReal.toReal_sum fun i hi => (h i hi).moment2_ne_top

@[simp] lemma moment2_smul (a : SLaw) (c : ℝ≥0) :
    (c • a).moment2 = c * a.moment2 := by simp [moment2]; rfl

@[simp] lemma ms_smul (a : SLaw) (c : ℝ≥0) :
    (c • a).ms = c * a.ms := by simp [ms]; rfl

lemma Square.smul (h : a.Square) (c : ℝ≥0) : (c • a).Square :=
  h.integrable.smul_measure_nnreal

lemma moment2_scale (a : SLaw) (c : ℝ) :
    (a.scale c).moment2 = ENNReal.ofReal c * a.moment2 :=
  moment2_smul a c.toNNReal

lemma ms_scale (a : SLaw) {c : ℝ} (hc : 0 ≤ c) :
    (a.scale c).ms = c * a.ms := by
  simp [scale, Real.coe_toNNReal c hc]

lemma Square.scale (h : a.Square) (c : ℝ) : (a.scale c).Square := h.smul _

lemma ms_normalize (a : SLaw) : a.normalize.ms = a.ms / a.mass := by
  rw [normalize, ms_scale _ (inv_nonneg.mpr a.mass_nonneg), div_eq_inv_mul]

lemma Square.normalize (h : a.Square) : a.normalize.Square := h.scale _

lemma moment2_map (a : SLaw) (g : ℝ → ℝ) (h : Integrable g a.μ) :
    (a.map g h).moment2 = ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂a.μ :=
  lintegral_map' (by fun_prop) h.aemeasurable

lemma ms_map (a : SLaw) (g : ℝ → ℝ) (h : Integrable g a.μ) :
    (a.map g h).ms = ∫ x, g x ^ 2 ∂a.μ :=
  integral_map h.aemeasurable (by fun_prop)

lemma square_map (a : SLaw) (g : ℝ → ℝ) (h : Integrable g a.μ) :
    (a.map g h).Square ↔ Integrable (fun x => g x ^ 2) a.μ :=
  integrable_map_measure (by fun_prop) h.aemeasurable

@[simp] lemma moment2_reflect (a : SLaw) : a.reflect.moment2 = a.moment2 := by
  simp [reflect, moment2_map]; rfl

@[simp] lemma ms_reflect (a : SLaw) : a.reflect.ms = a.ms := by
  simp [reflect, ms_map]; rfl

@[simp] lemma square_reflect : a.reflect.Square ↔ a.Square := by simp [square_iff]

@[simp] lemma moment2_dilate (a : SLaw) (c : ℝ) :
    (a.dilate c).moment2 = ENNReal.ofReal (c^2) * a.moment2 := by
  rw [dilate, moment2_map]
  simp only [mul_pow, ENNReal.ofReal_mul (sq_nonneg c)]
  exact lintegral_const_mul _ (by fun_prop)

@[simp] lemma ms_dilate (a : SLaw) (c : ℝ) : (a.dilate c).ms = c^2 * a.ms := by
  rw [← toReal_moment2, moment2_dilate, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg c), toReal_moment2]

lemma Square.dilate (h : a.Square) (c : ℝ) : (a.dilate c).Square := by
  rw [square_iff, moment2_dilate]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.moment2_ne_top

lemma Square.mul (ha : a.Square) (hb : b.Square) : (a*b).Square := by
  change Integrable (fun x => x ^ 2)
    ((a.μ.prod b.μ).map (fun p : ℝ × ℝ => p.1 + p.2))
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, add_sq]
  exact ((ha.integrable.comp_fst _).add
    ((a.integrable.const_mul 2).mul_prod b.integrable)).add (hb.integrable.comp_snd _)

lemma ms_mul (ha : a.Square) (hb : b.Square) :
    (a*b).ms = a.ms * b.mass + a.mass * b.ms + 2 * a.moment * b.moment := by
  have h := (a.integrable.const_mul 2).mul_prod b.integrable
  rw [ms, integral_mul _ _ (ha.mul hb).integrable]
  simp only [add_sq]
  have h' : Integrable (fun p : ℝ × ℝ => p.1^2 + 2*p.1*p.2) (a.μ.prod b.μ) :=
    (ha.integrable.comp_fst _).add h
  rw [integral_add h' (hb.integrable.comp_snd _),
    integral_add (ha.integrable.comp_fst _) h,
    integral_prod_mul (fun x => 2*x) (fun x => x), integral_const_mul,
    integral_fun_fst (fun x => x ^ 2), integral_fun_snd (fun x => x ^ 2)]
  simp only [ms, moment, mass, smul_eq_mul]
  ring

lemma Square.prod (h : ∀ i ∈ s, (f i).Square) : (∏ i ∈ s, f i).Square := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

lemma Square.shift (ha : a.Square) (s : ℝ) : (a.shift s).Square :=
  ha.mul (square_dirac _)

@[simp] lemma square_shift (s) : (a.shift s).Square ↔ a.Square :=
  ⟨fun h => by simpa using h.shift (-s), fun h => h.shift s⟩

lemma ms_shift (h : a.Square) (s : ℝ) :
    (a.shift s).ms = a.ms + a.mass * s^2 + 2 * a.moment * s := by
  rw [shift, ms_mul h (square_dirac _)]
  simp

lemma moment_sq_le (h : a.Square) : a.moment^2 ≤ a.mass * a.ms := by
  have hd : discrim a.mass (2 * a.moment) a.ms ≤ 0 := by
    apply discrim_le_zero
    intro x
    have h' := ms_nonneg (a.shift x)
    rw [ms_shift h] at h'
    linarith
  unfold discrim at hd
  linarith

lemma dev_sq_le (h : a.Square) : (a.dev 0)^2 ≤ a.mass * a.ms := by
  let b := a.map (fun x => |x|) a.integrable.abs
  have hb : b.Square := by
    rw [square_map]
    simpa only [sq_abs] using h.integrable
  unfold ms
  simpa [b, ms_map, dev] using moment_sq_le hb

lemma square_left_of_mul (h : (a*b).Square) (hb : b ≠ 0) : a.Square := by
  have : (ae b.μ).NeBot := ae_neBot.mpr fun hz => hb (ext hz)
  obtain ⟨y, hy⟩ := (a.prod_int b h.integrable).prod_left_ae.exists
  rw [← square_shift y, Square, μ_shift,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  exact hy

lemma square_right_of_mul (h : (a*b).Square) (ha : a ≠ 0) : b.Square :=
  square_left_of_mul (by rwa [mul_comm]) ha

lemma moment2_restrict_le (a : SLaw) (s : Set ℝ) :
    (a.restrict s).moment2 ≤ a.moment2 :=
  lintegral_mono' Measure.restrict_le_self le_rfl

lemma Square.restrict (ha : a.Square) (s : Set ℝ) : (a.restrict s).Square :=
  ha.integrable.restrict

lemma square_of_abs_le {M : ℝ} (h : ∀ᵐ x ∂a.μ, |x| ≤ M) : a.Square := by
  apply Integrable.of_bound (by fun_prop) (M ^ 2)
  filter_upwards [h] with x hx
  simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2

lemma ms_of_abs_le {M : ℝ} (h : ∀ᵐ x ∂a.μ, |x| ≤ M) :
    a.ms ≤ a.mass * M ^ 2 := by
  rw [mass, ← smul_eq_mul, ← integral_const]
  apply integral_mono_ae (square_of_abs_le h) (integrable_const _)
  filter_upwards [h] with x hx
  simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2

lemma square_of_bounds {s t : ℝ} (hs : a.Lower s) (ht : a.Upper t) : a.Square := by
  apply square_of_abs_le (M := max (-s) t)
  filter_upwards [hs,ht] with x hx hx'
  exact abs_le.mpr ⟨neg_le.mp ((neg_le_neg hx).trans (le_max_left _ _)),
    hx'.trans (le_max_right _ _)⟩

lemma ms_of_bounds {M : ℝ} (hs : a.Lower (-M)) (ht : a.Upper M) :
    a.ms ≤ a.mass * M ^ 2 := by
  apply ms_of_abs_le
  filter_upwards [hs,ht] with x hx hx'
  exact abs_le.mpr ⟨hx,hx'⟩

/-- Bhatia–Davis inequality (total units). -/
lemma ms_interval {s t : ℝ} (hs : a.Lower s) (ht : a.Upper t) :
    a.ms ≤ (s+t) * a.moment - a.mass * (s*t) := by
  rw [mass, ← smul_eq_mul _ (s*t), ← integral_const, moment,
    ← integral_const_mul,
    ← integral_sub (a.integrable.const_mul (s+t)) (integrable_const (s*t))]
  apply integral_mono_ae (square_of_bounds hs ht)
    ((a.integrable.const_mul (s+t)).sub (integrable_const (s*t)))
  filter_upwards [hs,ht] with x hx hx'
  change x^2 ≤ (s+t)*x - s*t
  linarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')]


/-- Given mean and variance bound, in normalized units.
Also valid at zero mass, where these parameters are vacuous. -/
structure VarGood (a : SLaw) (δ m : ℝ) : Prop where
  square : a.Square
  mean : a.moment = a.mass * m
  bound : a.ms ≤ a.mass * (δ + m^2)

variable {δ δ' m m' : ℝ}

lemma VarGood.centered (h : a.VarGood δ m) :
    (a.shift (-m)).ms ≤ a.mass * δ := by
  rw [ms_shift h.square, h.mean]
  linarith [h.bound]

lemma VarGood.mono (h : a.VarGood δ m) (he : δ ≤ δ') : a.VarGood δ' m :=
  ⟨h.square, h.mean, h.bound.trans <|
    mul_le_mul_of_nonneg_left (by linarith) a.mass_nonneg⟩

lemma varGood_zero (δ m) : (0 : SLaw).VarGood δ m :=
  ⟨square_zero, by simp, by simp⟩

lemma VarGood.add (ha : a.VarGood δ m) (hb : b.VarGood δ m) :
    (a+b).VarGood δ m where
  square := ha.square.add hb.square
  mean := by rw [moment_add, mass_add, ha.mean, hb.mean, add_mul]
  bound := by rw [ms_add ha.square hb.square, mass_add, add_mul]; exact add_le_add ha.bound hb.bound

lemma VarGood.sum (h : ∀ i ∈ s, (f i).VarGood δ m) :
    (∑ i ∈ s, f i).VarGood δ m := by
  classical
  induction s using Finset.induction with
  | empty => exact varGood_zero _ _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

lemma VarGood.smul (h : a.VarGood δ m) (c : ℝ≥0) :
    (c • a).VarGood δ m where
  square := h.square.smul c
  mean := by rw [moment_smul, mass_smul, h.mean, mul_assoc]
  bound := by
    rw [ms_smul, mass_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h.bound c.coe_nonneg

lemma VarGood.scale (h : a.VarGood δ m) (c : ℝ) : (a.scale c).VarGood δ m :=
  h.smul _

lemma VarGood.normalize (h : a.VarGood δ m) : a.normalize.VarGood δ m :=
  h.scale _

lemma varGood_dirac (x : ℝ) : (dirac x).VarGood 0 x :=
  ⟨square_dirac x, by simp, by simp⟩

lemma varGood_one : (1 : SLaw).VarGood 0 0 := varGood_dirac 0

lemma VarGood.mul (ha : a.VarGood δ m) (hb : b.VarGood δ' m') :
    (a*b).VarGood (δ+δ') (m+m') where
  square := ha.square.mul hb.square
  mean := by rw [moment_mul, mass_mul, ha.mean, hb.mean]; ring
  bound := by
    rw [ms_mul ha.square hb.square, mass_mul, ha.mean, hb.mean]
    linarith [mul_le_mul_of_nonneg_right ha.bound b.mass_nonneg,
      mul_le_mul_of_nonneg_left hb.bound a.mass_nonneg]

lemma VarGood.prod {d u : ι → ℝ} (h : ∀ i ∈ s, (f i).VarGood (d i) (u i)) :
    (∏ i ∈ s, f i).VarGood (∑ i ∈ s, d i) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using varGood_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))

lemma VarGood.shift (h : a.VarGood δ m) (t : ℝ) : (a.shift t).VarGood δ (m+t) := by
  simpa only [SLaw.shift, add_zero] using h.mul (varGood_dirac t)

lemma VarGood.dilate (h : a.VarGood δ m) (c : ℝ) :
    (a.dilate c).VarGood (c^2 * δ) (c*m) where
  square := h.square.dilate c
  mean := by rw [moment_dilate, mass_dilate, h.mean, mul_left_comm]
  bound := by
    rw [ms_dilate, mass_dilate]
    linarith [mul_le_mul_of_nonneg_left h.bound (sq_nonneg c)]

/-- Variance via a single call at the mean; no lower variance input. -/
lemma varGood_of_call {l u : ℝ} (hl : a.Lower l) (hu : a.Upper u)
    (hm : a.moment = a.mass * m)
    (h : (u-l) * a.call m ≤ a.mass * δ) : a.VarGood δ m := by
  have sq := square_of_bounds hl hu
  refine ⟨sq, hm, ?_⟩
  have h1 : a.ms ≤ (u-l) * a.call m + (l + m) * a.moment - a.mass * (l*m) := by
    rw [mass, ← smul_eq_mul _ (l*m), ← integral_const,
      call, moment, ← integral_const_mul, ← integral_const_mul]
    have h2 := (a.call_int m).const_mul (u-l)
    have h3 := a.integrable.const_mul (l+m)
    rw [← integral_add h2 h3]
    have h4 : Integrable (fun x => (u-l)*max (x-m) 0 + (l+m)*x) a.μ := h2.add h3
    rw [← integral_sub h4 (integrable_const (l*m))]
    apply integral_mono_ae sq.integrable (h4.sub (integrable_const (l*m)))
    filter_upwards [hl,hu] with x hx hx'
    change x^2 ≤ (u-l)*max (x-m) 0 + (l+m)*x - l*m
    rcases le_total (x-m) 0 with h | h
    · rw [max_eq_right h]
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) h]
    · rw [max_eq_left h]
      linarith [mul_nonneg (sub_nonneg.mpr hx') h]
  rw [hm] at h1
  linarith

end
end OAI.NumberTheory.BSD.RADCOM.SLaw
