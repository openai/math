module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law

/-!
# Convolution identities and bounds
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.SLaw
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

variable (a b : SLaw) {s t : ℝ}

@[simp] lemma mass_mul : (a * b).mass = a.mass * b.mass := by
  rw [mass, μ_mul, Measure.conv, Measure.real, Measure.map_apply (by fun_prop)
    MeasurableSet.univ, preimage_univ, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

@[simp] lemma dirac_mul (s t) : dirac s * dirac t = dirac (s + t) :=
  ext (Measure.dirac_conv_dirac ..)
@[simp] lemma dirac_zero : dirac 0 = 1 := rfl

lemma prod_int {f : ℝ → ℝ} (hf : Integrable f (a * b).μ) :
    Integrable (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) (a.μ.prod b.μ) :=
  (integrable_map_measure (f := fun p : ℝ × ℝ ↦ p.1 + p.2) hf.1
    (by fun_prop)).mp hf

lemma integral_mul {f : ℝ → ℝ} (hf : Integrable f (a * b).μ) :
    ∫ z, f z ∂(a * b).μ = ∫ p : ℝ × ℝ, f (p.1 + p.2) ∂a.μ.prod b.μ :=
  integral_map (by fun_prop) hf.1

@[simp] lemma moment_mul :
    (a * b).moment = a.moment * b.mass + a.mass * b.moment := by
  rw [moment, integral_mul a b (a * b).integrable, integral_add
    (a.integrable.comp_fst _) (b.integrable.comp_snd _),
    integral_fun_fst (fun x ↦ x), integral_fun_snd (fun x ↦ x),
    mul_comm a.moment]
  rfl

@[simp] lemma reflect_mul : (a * b).reflect = a.reflect * b.reflect :=
  ext (Measure.map_conv_addMonoidHom (-AddMonoidHom.id ℝ) measurable_neg)

lemma integral_mul_iter {f : ℝ → ℝ} (hf : Integrable f (a * b).μ) :
    ∫ z, f z ∂(a * b).μ = ∫ x, ∫ y, f (x + y) ∂b.μ ∂a.μ := by
  rw [a.integral_mul b hf]
  exact integral_prod _ (a.prod_int b hf)

lemma call_mul (t) : (a * b).call t = ∫ x, b.call (t - x) ∂a.μ := by
  rw [call, a.integral_mul_iter b ((a * b).call_int t)]
  simp only [call, show ∀ x y, x + y - t = y - (t - x) by intros; ring]

lemma call_mul_int (t) : Integrable (fun x ↦ b.call (t - x)) a.μ := by
  simpa only [call, show ∀ x y, x + y - t = y - (t - x) by intros; ring]
    using (a.prod_int b ((a * b).call_int t)).integral_prod_left

lemma put_mul (t) : (a * b).put t = ∫ x, b.put (t - x) ∂a.μ := by
  rw [put, a.integral_mul_iter b ((a * b).put_int t)]
  simp only [put, ← sub_sub]

lemma put_mul_int (t) : Integrable (fun x ↦ b.put (t - x)) a.μ := by
  simpa only [put, ← sub_sub] using (a.prod_int b ((a * b).put_int t)).integral_prod_left

lemma dev_mul (t) : (a * b).dev t = ∫ x, b.dev (t - x) ∂a.μ := by
  rw [dev, a.integral_mul_iter b ((a * b).dev_int t)]
  simp only [dev, show ∀ x y, x + y - t = y - (t - x) by intros; ring]

lemma dev_mul_int (t) : Integrable (fun x ↦ b.dev (t - x)) a.μ := by
  simpa only [dev, show ∀ x y, x + y - t = y - (t - x) by intros; ring]
    using (a.prod_int b ((a * b).dev_int t)).integral_prod_left

lemma call_mul_le (s t) :
    (a * b).call (s + t) ≤ a.call s * b.mass + a.mass * b.call t := by
  rw [call, integral_mul _ _ ((a * b).call_int _), call, call,
    mul_comm _ b.mass, mass, mass, ← smul_eq_mul, ← smul_eq_mul,
    ← integral_fun_fst, ← integral_fun_snd, ← integral_add
      ((a.call_int s).comp_fst _) ((b.call_int t).comp_snd _)]
  refine integral_mono (a.prod_int b ((a * b).call_int _)) ?_ ?_
  · exact ((a.call_int s).comp_fst _).add ((b.call_int t).comp_snd _)
  · intro p; grind

lemma put_mul_le (s t) :
    (a * b).put (s + t) ≤ a.put s * b.mass + a.mass * b.put t := by
  simpa only [← reflect_mul, call_reflect, ← neg_add, neg_neg, mass_reflect]
    using a.reflect.call_mul_le b.reflect (-s) (-t)

lemma dev_mul_le (s t) :
    (a * b).dev (s + t) ≤ a.dev s * b.mass + a.mass * b.dev t := by
  simp only [← call_add_put]
  exact (add_le_add (a.call_mul_le b s t) (a.put_mul_le b s t)).trans_eq (by ring)

lemma le_call_mul (s) (ht : b.mass * t ≤ b.moment) :
    a.call s * b.mass ≤ (a * b).call (s + t) := by
  rw [call_mul, call, ← integral_mul_const]
  refine integral_mono ((a.call_int _).mul_const _) (a.call_mul_int ..) ?_
  intro x
  dsimp only
  rw [max_mul_of_nonneg _ _ b.mass_nonneg, zero_mul]
  refine max_le ?_ (b.call_nonneg _)
  linarith [b.moment_sub_le_call (s + t - x)]

lemma le_put_mul (s) (ht : b.moment ≤ b.mass * t) :
    a.put s * b.mass ≤ (a * b).put (s + t) := by
  have h : b.reflect.mass * -t ≤ b.reflect.moment := by simpa
  simpa only [← reflect_mul, call_reflect, ← neg_add, neg_neg, mass_reflect]
    using a.reflect.le_call_mul b.reflect (-s) h

lemma le_dev_mul (s) (ht : b.moment = b.mass * t) :
    a.dev s * b.mass ≤ (a * b).dev (s + t) := by
  rw [← call_add_put, add_mul, ← call_add_put]
  exact add_le_add (a.le_call_mul b s ht.ge) (a.le_put_mul b s ht.le)

lemma call_mul_ge (s t) :
    a.call s * b.mass - a.mass * b.put t ≤ (a * b).call (s + t) := by
  rw [call_mul, call, ← integral_mul_const, show a.mass * b.put t = a.μ.real univ • b.put t by rfl,
    ← integral_const, ← integral_sub ((a.call_int _).mul_const _) (integrable_const _)]
  apply integral_mono (((a.call_int _).mul_const _).sub (integrable_const _))
    (a.call_mul_int ..)
  intro x
  change max (x - s) 0 * b.mass - b.put t ≤ _
  rw [sub_le_iff_le_add, max_mul_of_nonneg _ _ b.mass_nonneg, zero_mul]
  refine max_le ?_ (add_nonneg (b.call_nonneg _) (b.put_nonneg _))
  linarith [b.parity t, b.call_nonneg t, b.moment_sub_le_call (s + t - x)]

lemma Upper.mul {a b : SLaw} (ha : a.Upper s) (hb : b.Upper t) : (a * b).Upper (s + t) := by
  rw [upper_iff]
  exact le_antisymm ((a.call_mul_le b s t).trans_eq (by simp [ha.call, hb.call]))
    ((a * b).call_nonneg _)
lemma Lower.mul {a b : SLaw} (ha : a.Lower s) (hb : b.Lower t) : (a * b).Lower (s + t) := by
  rw [lower_iff]
  exact le_antisymm ((a.put_mul_le b s t).trans_eq (by simp [ha.put, hb.put]))
    ((a * b).put_nonneg _)

lemma CallLE.mul_left {a b : SLaw} (h : a.CallLE b) (c : SLaw) : (c * a).CallLE (c * b) := by
  intro t; rw [call_mul, call_mul]
  exact integral_mono (c.call_mul_int ..) (c.call_mul_int ..) (fun _ ↦ h _)

namespace CallLE
variable {a b : SLaw} {c d : SLaw}

lemma rfl : a.CallLE a := fun _ ↦ le_rfl
lemma trans (h : a.CallLE b) (h' : b.CallLE c) : a.CallLE c :=
  fun _ ↦ le_trans (h _) (h' _)
lemma antisymm (h : a.CallLE b) (h' : b.CallLE a) : a = b :=
  call_ext fun _ ↦ le_antisymm (h _) (h' _)

lemma add (h : a.CallLE b) (k : c.CallLE d) : (a + c).CallLE (b + d) := by
  intro t; rw [call_add, call_add]; exact add_le_add (h _) (k _)

lemma smul (h : a.CallLE b) (r : ℝ≥0) : (r • a).CallLE (r • b) := by
  intro t; rw [call_smul, call_smul]
  exact mul_le_mul_of_nonneg_left (h _) r.coe_nonneg

lemma mul_right (h : a.CallLE b) (c : SLaw) : (a * c).CallLE (b * c) := by
  rw [mul_comm a, mul_comm b]; exact h.mul_left _

lemma mul (h : a.CallLE b) (k : c.CallLE d) : (a * c).CallLE (b * d) :=
  (h.mul_right _).trans (k.mul_left _)

end CallLE

lemma PutLE.mul_left {a b : SLaw} (h : a.PutLE b) (c : SLaw) : (c * a).PutLE (c * b) := by
  intro t; rw [put_mul, put_mul]
  exact integral_mono (c.put_mul_int ..) (c.put_mul_int ..) (fun _ ↦ h _)

namespace PutLE
variable {a b : SLaw} {c d : SLaw}

lemma rfl : a.PutLE a := fun _ ↦ le_rfl
lemma trans (h : a.PutLE b) (h' : b.PutLE c) : a.PutLE c :=
  fun _ ↦ le_trans (h _) (h' _)
lemma antisymm (h : a.PutLE b) (h' : b.PutLE a) : a = b :=
  put_ext fun _ ↦ le_antisymm (h _) (h' _)

lemma add (h : a.PutLE b) (k : c.PutLE d) : (a + c).PutLE (b + d) := by
  intro t; rw [put_add, put_add]; exact add_le_add (h _) (k _)

lemma smul (h : a.PutLE b) (r : ℝ≥0) : (r • a).PutLE (r • b) := by
  intro t; rw [put_smul, put_smul]
  exact mul_le_mul_of_nonneg_left (h _) r.coe_nonneg

lemma mul_right (h : a.PutLE b) (c : SLaw) : (a * c).PutLE (b * c) := by
  rw [mul_comm a, mul_comm b]; exact h.mul_left _

lemma mul (h : a.PutLE b) (k : c.PutLE d) : (a * c).PutLE (b * d) :=
  (h.mul_right _).trans (k.mul_left _)

end PutLE

section
variable {a b}

lemma CallLE.reflect (h : a.CallLE b) : a.reflect.PutLE b.reflect := by
  intro t; simpa only [put_reflect] using h (-t)
lemma PutLE.reflect (h : a.PutLE b) : a.reflect.CallLE b.reflect := by
  intro t; simpa only [call_reflect] using h (-t)

lemma callLE_iff_putLE (hm : a.mass = b.mass) (hM : a.moment = b.moment) :
    a.CallLE b ↔ a.PutLE b := by
  unfold CallLE PutLE
  simp only [put_eq, hm, hM, sub_le_sub_iff_right]

lemma CallLE.mass (h : a.CallLE b) : a.mass ≤ b.mass := by
  by_contra! hlt
  obtain ⟨t, ht, ht'⟩ := (eventually_gt_atTop
    ((b.moment - a.moment + b.put 0) / (a.mass - b.mass)) |>.and (eventually_ge_atTop 0)).exists
  have hmul := (div_lt_iff₀ (sub_pos.mpr hlt)).mp ht
  linarith [a.moment_sub_le_call (-t), h (-t), b.parity (-t),
    b.put_monotone (neg_nonpos.mpr ht')]

lemma CallLE.moment (h : a.CallLE b) (hm : a.mass = b.mass) : a.moment ≤ b.moment := by
  rw [← add_zero b.moment]
  apply ge_of_tendsto (tendsto_const_nhds.add b.put_tail)
  filter_upwards with t
  have := a.moment_sub_le_call t
  rw [hm] at this
  linarith [h t, b.parity t]

lemma PutLE.mass (h : a.PutLE b) : a.mass ≤ b.mass := by
  simpa using h.reflect.mass
lemma PutLE.moment (h : a.PutLE b) (hm : a.mass = b.mass) : b.moment ≤ a.moment := by
  simpa using h.reflect.moment (by simpa)

lemma CallLE.upper (h : a.CallLE b) (hb : b.Upper t) : a.Upper t :=
  (a.upper_iff _).mpr (le_antisymm ((h t).trans_eq hb.call) (a.call_nonneg t))
lemma PutLE.lower (h : a.PutLE b) (hb : b.Lower t) : a.Lower t :=
  (a.lower_iff _).mpr (le_antisymm ((h t).trans_eq hb.put) (a.put_nonneg t))

end

@[simp] lemma mass_shift (s) : (a.shift s).mass = a.mass := by simp [shift]
@[simp] lemma moment_shift (s) : (a.shift s).moment = a.moment + a.mass * s := by simp [shift]
@[simp] lemma call_shift (s t) : (a.shift s).call t = a.call (t - s) := by
  rw [shift, mul_comm, call_mul, μ_dirac, integral_dirac]
@[simp] lemma put_shift (s t) : (a.shift s).put t = a.put (t - s) := by
  rw [shift, mul_comm, put_mul, μ_dirac, integral_dirac]
@[simp] lemma dev_shift (s t) : (a.shift s).dev t = a.dev (t - s) := by
  rw [← call_add_put, call_shift, put_shift, call_add_put]
@[simp] lemma shift_zero : a.shift 0 = a := by simp [shift]
@[simp] lemma shift_shift (s t) : (a.shift s).shift t = a.shift (s + t) := by
  simp [shift, mul_assoc]
lemma shift_mul_shift (s t) : a.shift s * b.shift t = (a * b).shift (s+t) := by
  unfold shift; rw [mul_mul_mul_comm, dirac_mul]

@[simp] lemma μ_shift (t) : (a.shift t).μ = a.μ.map (· + t) := Measure.conv_dirac ..

instance : NoZeroDivisors SLaw where
  eq_zero_or_eq_zero_of_mul_eq_zero h := by simpa using congrArg mass h

lemma scale_mul_scale {s t : ℝ} (h : 0 ≤ s) :
    a.scale s * b.scale t = (a * b).scale (s * t) := by
  unfold scale; rw [Real.toNNReal_mul h, mul_smul, smul_mul_assoc,
    mul_comm a, smul_mul_assoc, mul_comm b]

lemma normalize_mul : (a * b).normalize = a.normalize * b.normalize := by
  unfold normalize
  rw [mass_mul, mul_inv, scale_mul_scale a b (inv_nonneg.mpr a.mass_nonneg)]

@[simp] lemma μ_dilate (c) : (a.dilate c).μ = a.μ.map (c * ·) := rfl
@[simp] lemma mass_dilate (c) : (a.dilate c).mass = a.mass := mass_map ..
@[simp] lemma moment_dilate (c) : (a.dilate c).moment = c * a.moment := by
  rw [dilate, moment_map]; exact integral_const_mul ..

lemma call_dilate {c : ℝ} (hc : 0 ≤ c) (t) :
    (a.dilate c).call (c * t) = c * a.call t := by
  rw [dilate, call_map, call, ← integral_const_mul]
  congr 1; funext x; rw [mul_max_of_nonneg _ _ hc, mul_zero, mul_sub]
lemma put_dilate {c : ℝ} (hc : 0 ≤ c) (t) :
    (a.dilate c).put (c * t) = c * a.put t := by
  rw [dilate, put_map, put, ← integral_const_mul]
  congr 1; funext x; rw [mul_max_of_nonneg _ _ hc, mul_zero, mul_sub]

lemma dev_dilate (c t) : (a.dilate c).dev (c * t) = |c| * a.dev t := by
  rw [dilate, dev_map, dev, ← integral_const_mul]
  congr 1; funext x; rw [← mul_sub, abs_mul]

@[simp] lemma dilate_mul (c) : (a * b).dilate c = a.dilate c * b.dilate c :=
  ext (Measure.map_conv_addMonoidHom (c • AddMonoidHom.id ℝ)
    (show Measurable (c * ·) by fun_prop))

lemma dilate_neg (c) : a.dilate (-c) = (a.dilate c).reflect := by
  apply ext
  rw [μ_dilate, μ_reflect, μ_dilate, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

@[simp] lemma dilate_dilate (c d) : (a.dilate c).dilate d = a.dilate (d * c) := by
  apply ext
  rw [μ_dilate, μ_dilate, μ_dilate, Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, mul_assoc]

@[simp] lemma dilate_one : a.dilate 1 = a := by
  apply ext
  simp

lemma callLE_dirac (t) (h : a.mass * t ≤ a.moment) : ((dirac t).scale a.mass).CallLE a := by
  intro s
  rw [call_scale _ a.mass_nonneg, call_dirac, mul_max_of_nonneg _ _ a.mass_nonneg, mul_zero]
  exact max_le (by rw [mul_sub]; exact le_trans (sub_le_sub_right h _) (a.moment_sub_le_call s))
    (a.call_nonneg s)

lemma CallLE.cancel {a b c : SLaw} (h : a.CallLE b) (hc : c ≠ 0) (hm : c * a = c * b) : a = b := by
  have hae : ∀ᵐ x ∂c.μ, ∀ q : ℚ, b.call (q - x) - a.call (q - x) = 0 := by
    rw [ae_all_iff]
    intro q
    apply (integral_eq_zero_iff_of_nonneg _
      ((c.call_mul_int b q).sub (c.call_mul_int a q))).mp
    · rw [integral_sub' (c.call_mul_int ..) (c.call_mul_int ..),
        ← call_mul, ← call_mul, hm, sub_self]
    · intro x; exact sub_nonneg.mpr (h _)
  have : (ae c.μ).NeBot := ae_neBot.mpr fun H ↦ hc (ext H)
  obtain ⟨x, hx⟩ := hae.exists
  have heq : (fun t ↦ a.call (t - x)) = (fun t ↦ b.call (t - x)) :=
    Rat.denseRange_cast.equalizer (a.call_continuous.comp (continuous_id'.sub (continuous_const (y := x))))
      (b.call_continuous.comp (continuous_id'.sub (continuous_const (y := x))))
      (funext fun q ↦ (sub_eq_zero.mp (hx q)).symm)
  apply call_ext
  intro t; simpa using congrFun heq (t + x)

lemma eq_one_of_mul (ha : a ≠ 0) (h : a * b = a) : b = 1 := by
  have ha' := a.mass_pos.mpr ha
  have hb : b.mass = 1 := mul_left_cancel₀ ha'.ne' (by rw [← mass_mul, h, mul_one])
  have hm : b.moment = 0 := by
    have H := congrArg moment h
    rw [moment_mul, hb, mul_one, add_eq_left] at H
    exact (mul_eq_zero.mp H).resolve_left ha'.ne'
  have hc := b.callLE_dirac 0 (by simp [hm])
  rw [hb, scale, Real.toNNReal_one, one_smul, dirac_zero] at hc
  exact (hc.cancel ha (by rw [h, mul_one])).symm

end OAI.NumberTheory.BSD.RADCOM.SLaw
