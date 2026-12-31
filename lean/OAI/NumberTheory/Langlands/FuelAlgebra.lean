module

public import OAI.NumberTheory.Langlands.FuelProfit

/-!
Fuel is convex and homogeneous of degree two.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory
open scoped ENNReal

variable {L : Type*} [CompleteLattice L] {p : L → Prop} {d e : L → ℝ}

theorem IsRaw.of_le (h : IsRaw p d) (hz : e ⊥ = 0) {r}
    (hr : ∀ x, p x → e x ≤ d x + r) : IsRaw p e where
  bot := h.bot
  top := h.top
  zero := hz
  bounded := by
    obtain ⟨c, hc⟩ := h.bounded
    exact ⟨c+r, fun x hx => (hr x hx).trans (add_le_add_left (hc x hx) _)⟩

theorem IsRaw.add (h : IsRaw p d) (h' : IsRaw p e) :
    IsRaw p (fun x => d x + e x) := by
  obtain ⟨c, hc⟩ := h'.bounded
  exact h.of_le (by simp [h.zero, h'.zero]) (fun x hx => add_le_add_right (hc x hx) _)

theorem IsRaw.mul (h : IsRaw p d) {a} (ha : 0 ≤ a) :
    IsRaw p (fun x => a * d x) where
  bot := h.bot
  top := h.top
  zero := by simp [h.zero]
  bounded := by
    obtain ⟨c, hc⟩ := h.bounded
    exact ⟨_, fun x hx => mul_le_mul_of_nonneg_left (hc x hx) ha⟩

theorem GoodRaw.add (h : GoodRaw p d) (h' : GoodRaw p e) :
    GoodRaw p (fun x => d x + e x) where
  toIsRaw := h.toIsRaw.add h'.toIsRaw
  sup := h.sup
  inf := h.inf
  supermod hx hy := by linarith [h.supermod hx hy, h'.supermod hx hy]

theorem GoodRaw.mul (h : GoodRaw p d) {a} (ha : 0 ≤ a) :
    GoodRaw p (fun x => a * d x) where
  toIsRaw := h.toIsRaw.mul ha
  sup := h.sup
  inf := h.inf
  supermod hx hy := by
    linarith [mul_le_mul_of_nonneg_left (h.supermod hx hy) ha]

variable [Ranked L] [CutOK L]

omit [CutOK L] in
theorem fuel_le {q : L → Prop}
    (hle : ∀ t, rawProfit p d t ≤ rawProfit q e t)
    (ht : e ⊤ ≤ d ⊤) :
    fuel p d ≤ fuel q e := by
  apply mul_le_mul_right (lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_) _
  unfold fuelKernel
  split
  · exact sub_le_sub (hle _) (sub_le_sub_right ht _)
  · exact sub_le_sub_right (hle _) _

namespace IsRaw

theorem kernel_zero (h : IsRaw p d) (ht : d ⊤ = 0)
    (hle : ∀ x, p x → d x ≤ 0) (t) : fuelKernel p d t = 0 := by
  apply le_antisymm _ (h.kernel_nonneg _)
  apply sub_nonpos.mpr
  refine h.profit_le fun x hx => ?_
  split
  · exact sub_le_sub (by rw [ht]; apply hle _ hx)
      (mul_le_mul_of_nonpos_left (rk_mono le_top) ‹_›)
  · exact sub_nonpos.mpr ((hle x hx).trans (mul_nonneg (le_of_not_ge ‹_›) (rk_nonneg _)))

theorem fuel_zero (h : IsRaw p d) (ht : d ⊤ = 0)
    (hle : ∀ x, p x → d x ≤ 0) :
    fuel p d = 0 := by
  simp [fuel, h.kernel_zero ht hle]

theorem profit_mul (h : IsRaw p d) {a} (ha : 0 ≤ a) (t) :
    rawProfit p (fun x => a * d x) (a*t) = a * rawProfit p d t := by
  apply le_antisymm
  · exact (h.mul ha).profit_le fun x hx => by
      simpa only [mul_assoc, mul_sub] using mul_le_mul_of_nonneg_left (h.net_le hx t) ha
  · rcases ha.eq_or_lt with rfl | ha
    · rw [zero_mul]
      exact (h.mul le_rfl).profit_nonneg _
    rw [← le_div_iff₀' ha]
    exact h.profit_le fun x hx => by
      rw [le_div_iff₀' ha, mul_sub, ← mul_assoc]
      exact (h.mul ha.le).net_le hx _

theorem kernel_mul (h : IsRaw p d) {a} (ha : 0 ≤ a) (t) :
    fuelKernel p (fun x => a * d x) (a*t) = a * fuelKernel p d t := by
  unfold fuelKernel
  rw [h.profit_mul ha]
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have : a*t ≤ 0 ↔ t ≤ 0 := by rw [← le_div_iff₀' ha, zero_div]
  simp only [this, mul_sub, mul_ite, mul_zero, mul_assoc]

theorem fuel_mul (h : IsRaw p d) {a} (ha : 0 ≤ a) :
    fuel p (fun x => a * d x) = (ENNReal.ofReal a) ^ 2 * fuel p d := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [(h.mul ha).fuel_zero (zero_mul _) (fun _ _ => (zero_mul _).le)]
    simp
  unfold fuel
  nth_rw 1 [← Real.smul_map_volume_mul_left ha.ne']
  rw [lintegral_smul_measure, lintegral_map (h.mul ha.le).measurable_kernel.ennreal_ofReal
    (measurable_const_mul _)]
  simp_rw [smul_eq_mul, abs_of_pos ha, h.kernel_mul ha.le, ENNReal.ofReal_mul ha.le]
  rw [lintegral_const_mul _ h.measurable_kernel.ennreal_ofReal]
  ring

variable (h : IsRaw p d) (he : IsRaw p e) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)

include h he ha hb

theorem profit_combo (s t) :
    rawProfit p (fun x => a * d x + b * e x) (a*s + b*t)
      ≤ a * rawProfit p d s + b * rawProfit p e t :=
  ((h.mul ha).add (he.mul hb)).profit_le fun x hx => by
    linarith [mul_le_mul_of_nonneg_left (h.net_le hx s) ha,
      mul_le_mul_of_nonneg_left (he.net_le hx t) hb]

theorem kernel_convex (hab : a + b = 1) (t) :
    fuelKernel p (fun x => a * d x + b * e x) t
      ≤ a * fuelKernel p d t + b * fuelKernel p e t := by
  have := h.profit_combo he ha hb t t
  rw [← add_mul, hab, one_mul] at this
  unfold fuelKernel
  split
  · linarith [congrArg (· * (t * rk (⊤ : L))) hab]
  · simpa

theorem fuel_convex (hab : a + b = 1) :
    fuel p (fun x => a * d x + b * e x) ≤
      ENNReal.ofReal a * fuel p d + ENNReal.ofReal b * fuel p e := by
  unfold fuel
  rw [mul_left_comm (ENNReal.ofReal a), mul_left_comm (ENNReal.ofReal b), ← mul_add,
    ← lintegral_const_mul _ h.measurable_kernel.ennreal_ofReal,
    ← lintegral_const_mul _ he.measurable_kernel.ennreal_ofReal,
    ← lintegral_add_left (h.measurable_kernel.ennreal_ofReal.const_mul _)]
  refine mul_le_mul_right (lintegral_mono fun t => ?_) _
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb]
  exact (ENNReal.ofReal_le_ofReal (h.kernel_convex he ha hb hab t)).trans
    ENNReal.ofReal_add_le

end OAI.NumberTheory.Langlands.IsRaw

namespace OAI.NumberTheory.Langlands.IsRaw

open scoped ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {p : L → Prop} {d e : L → ℝ}

theorem fuel_add_le (hd : IsRaw p d) (he : IsRaw p e) :
    fuel p (fun x => d x + e x) ≤ 2 * (fuel p d + fuel p e) := by
  have h := hd.fuel_convex he (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  simp_rw [← mul_add] at h
  rw [(hd.add he).fuel_mul (by norm_num)] at h
  refine (ENNReal.mul_le_mul_iff_right (a := ENNReal.ofReal (1 / 2) ^ 2)
    (by positivity) (by finiteness)).mp ?_
  refine h.trans (le_of_eq ?_)
  rw [← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem fuel_add_lt_top (hd : IsRaw p d) (he : IsRaw p e)
    (hd' : fuel p d < ⊤) (he' : fuel p e < ⊤) :
    fuel p (fun x => d x + e x) < ⊤ :=
  (hd.fuel_add_le he).trans_lt (ENNReal.mul_lt_top (by norm_num)
    (ENNReal.add_lt_top.mpr ⟨hd', he'⟩))

end OAI.NumberTheory.Langlands.IsRaw
