module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin.Bands

/-!
Vanishing of low horizontal frequencies.
Boundary estimate for regularization via projection.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter UpperHalfPlane
open scoped Topology Real ComplexConjugate ModularForm MatrixGroups
attribute [local instance] seven_prime

section Quiet

open Function.Periodic

def slot7 (m : ℕ) : ZMod 32 := 7 * m

def narrow (r : Color) (m : ℕ) : ℍ → ℂ := slice 7 (slot7 m) (treble r)

private def coeff (r : Color) (m n : ℕ) : ℂ :=
  if (n : ZMod 32) = slot7 m then trebleCoeff r n else 0

private lemma narrow_series (r : Color) (m : ℕ) :
    QSeries 7 (narrow r m) (coeff r m) :=
  (treble_series r).slice (by norm_num) _

private lemma strobe_rest (n : ℕ)
    (h : n = 3 ∨ n = 5 ∨ n = 13 ∨ n = 27 ∨ n = 35 ∨ n = 59 ∨ n = 91) :
    strobe n = 0 := by
  suffices sigma n = 0 by
    unfold strobe
    split
    · rfl
    · rw [normCount, _root_.ite_eq_right (by omega)]
      change 2 * sigma n = 0
      rw [this,mul_zero]
  let χ (a : F7) : ℤ := if a = 0 then 0 else if a = 1 ∨ a = 2 ∨ a = 4 then 1 else -1
  have hc : ∑ d ∈ n.divisors, χ d = 0 := by
    unfold χ
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  simpa [χ,sigma,X_test] using congrArg (Int.cast : ℤ → ℂ) hc

private lemma gap_low (r : Color) {m : ℕ} (hm : Key m) {n} (hn : n ≤ 7 * m) :
    coeff r m n = 0 := by
  rw [coeff]
  split
  case isFalse => rfl
  rename_i he
  have hv : n % 32 = (7 * m) % 32 := by
    have : (n : ZMod 32) = ((7*m:ℕ):ZMod 32) := by rw [he,slot7]; push_cast; rfl
    simpa only [ZMod.val_natCast] using congrArg ZMod.val this
  change m = 5 ∨ m = 13 at hm
  cases r with
  | none =>
    rw [trebleCoeff]
    split
    · apply strobe_rest
      omega
    · rfl
  | some b =>
    rw [trebleCoeff,strobe_rest n (by omega),mul_zero,zero_mul]

open Real in
lemma narrow_decay (r : Color) {m} (hm : Key m) :
    ∃ C, ∀ z : ℍ, 1 ≤ z.im →
      ‖echo m z * narrow r m z‖ ≤ C * exp (-(2*π/7)*z.im) := by
  let w := pt 0 1
  have hw : w.im = 1 := pt_im _ zero_lt_one
  have h := (narrow_series r m w).summable.norm.hasSum
  refine ⟨_, fun z hz => ((narrow_series r m z).mul_left (echo m z)).norm_le_of_bounded
    ((h.mul_right (exp (2*π*(m + (1/7:ℝ))))).mul_right _) (fun n => ?_)⟩
  rw [echo, norm_mul,norm_mul,norm_mul, norm_inv,norm_pow,norm_pow,norm_pow,
    norm_qParam,norm_qParam,norm_qParam,coe_im,coe_im,hw,mul_left_comm (_⁻¹),
    mul_assoc _ _ (exp (-(2*π/7)*z.im)), mul_assoc ‖coeff r m n‖]
  by_cases hn : n ≤ 7*m
  · simp [gap_low r hm hn]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [← exp_nat_mul, ← exp_neg, ← exp_add, exp_le_exp]
  have hn' : (7:ℝ)*m + 1 ≤ n := by exact_mod_cast Nat.lt_of_not_ge hn
  linarith only [mul_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr hz)) (sub_nonneg.mpr hn')]

lemma echo_cont (m : ℕ) : Continuous (echo m) := by
  unfold echo
  exact ((mdifferentiable_qParam _).continuous.pow _).inv₀
    (fun _ => pow_ne_zero _ (Complex.exp_ne_zero _))

lemma echo_period (m : ℕ) : Period 1 (echo m) := by
  intro z
  rw [echo, echo,coe_vadd,qParam_add,qParam_width one_ne_zero, one_mul]

def dash (j : ZMod 32) : ℝ := 7 * j.val / 32

lemma repeat_dash {f : ℍ → ℂ} (h : Period (7/32) f) (j : ZMod 32) : Period (dash j) f := by
  rw [show dash j = (((j.val:ℤ):ℝ))*(7/32) by unfold dash; push_cast; ring]
  exact h.int_mul _

lemma echo_dash (m : ℕ) (z : ℍ) (j : ZMod 32) :
    echo m (dash j +ᵥ z) = echo m z * ZMod.stdAddChar (j * -slot7 m) := by
  have h : qParam 1 (dash j) = ZMod.stdAddChar (7*j) := by
    unfold dash
    push_cast
    simpa using qParam_div (d := 32) (w := 1) one_ne_zero (7*j.val)
  rw [echo,echo,coe_vadd,qParam_add,h,mul_pow,mul_inv_rev, ← AddChar.map_nsmul_eq_pow,
    ← AddChar.map_neg_eq_inv,nsmul_eq_mul,slot7]
  ring_nf

lemma narrow_avg (r : Color) (m : ℕ) (z : ℍ) :
    (∑ j : ZMod 32, echo m (dash j +ᵥ z) * treble r (dash j +ᵥ z)) =
    32 * (echo m z * narrow r m z) := by
  simp only [echo_dash, mul_assoc,← Finset.mul_sum]
  rw [mul_left_comm 32]
  congr 1
  simp [narrow,slice,dash]

end Quiet

section Safe

open MeasureTheory

lemma pt_shift {t : ℝ} (ht : 0 < t) (c x : ℝ) : c +ᵥ pt x t = pt (x+c) t := by
  apply UpperHalfPlane.ext
  rw [coe_vadd,coe_pt _ ht,coe_pt _ ht]
  push_cast; ring

lemma interval_band {f : ℍ → ℂ} {t : ℝ} (ht : 0 < t) (hp : Period 1 f) (a : ℝ) :
    (∫ x in a..a+1, f (pt x t)) = band t f := by
  have hg : Function.Periodic (fun x => f (pt x t)) 1 :=
    fun x => (congrArg f (pt_shift ht 1 x).symm).trans (hp _)
  simpa only [band,show -(1/2:ℝ)+1 = 1/2 by ring] using hg.intervalIntegral_add_eq a (-(1/2))

lemma band_shift {f : ℍ → ℂ} {t : ℝ} (ht : 0 < t) (hp : Period 1 f) (a : ℝ) :
    band t (fun z => f (a +ᵥ z)) = band t f := by
  let g x := f (pt x t)
  rw [band]
  simp only [pt_shift ht]
  change (∫ x in _.._, g (x+a)) = _
  rw [intervalIntegral.integral_comp_add_right,show 1/2+a = -(1/2)+a+1 by ring]
  exact interval_band ht hp _

private lemma band_avg {f g : ℍ → ℂ} {t : ℝ} (ht : 0 < t)
    (hf : Continuous f) (hp : Period 1 f)
    (e : ∀ z, (∑ j, f (dash j +ᵥ z)) = 32 * g z) :
    band t f = band t g := by
  apply mul_left_cancel₀ (by norm_num : (32:ℂ) ≠ 0)
  calc
    _ = ∑ j, band t (fun z => f (dash j +ᵥ z)) := by simp [band_shift ht hp,ZMod.card]
    _ = _ := by
      unfold band
      rw [← intervalIntegral.integral_finsetSum]
      · simp only [e,intervalIntegral.integral_const_mul]
      · intro j _
        apply Continuous.intervalIntegrable
        apply hf.comp
        rw [isEmbedding_coe.continuous_iff]
        simp only [Function.comp_def,coe_vadd]
        exact continuous_const.add (continuous_coe.comp (continuous_pt ht))

lemma exp_tail {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∃ C, ∀ t : ℝ, 0 ≤ t → t^n * Real.exp (-c*t) ≤ C := by
  refine ⟨n.factorial / c^n,fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (c*t) (by positivity) n
  rw [neg_mul, Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm,← mul_pow, mul_comm _ (Real.exp _)]
  exact (div_le_iff₀ (by positivity)).mp h

private lemma roof {v : ℂ → ℍ → ℂ} (h : Calm v) :
    ∃ n : ℕ, ∀ s ∈ sound, ∀ z : ℍ, 1 ≤ z.im → |z.re| ≤ 1 →
      z.im * ‖v s z‖ ≤ (5 * z.im) ^ n := by
  obtain ⟨p,hp⟩ := (Calm.im.mul h).soft.growth
  obtain ⟨n,hn⟩ := p.power
  refine ⟨n, fun s hs z hz hx => ?_⟩
  have ht := z.im_pos
  have hr : 0 ≤ radius z := by unfold radius; positivity
  have h := hp (⟨s,hs⟩,z)
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le,abs_of_nonneg hr] at h
  apply (le_abs_self _).trans
  apply h.trans ((hn _ hr).trans _)
  apply pow_le_pow_left₀ (by positivity)
  have e := Complex.norm_le_abs_re_add_abs_im z
  rw [coe_re,coe_im,abs_of_pos ht] at e
  unfold radius
  linarith [inv_le_one_of_one_le₀ hz]

private lemma word_quiet {v : ℂ → ℍ → ℂ} (h : Calm v)
    (r : Color) {m} (hm : Key m) :
    ∃ C, ∀ s ∈ sound, ∀ z : ℍ, 1 ≤ z.im → |z.re| ≤ 1 →
      z.im * ‖echo m z * narrow r m z * v s z‖ ≤ C := by
  let c := 2*π/7
  obtain ⟨n,hn⟩ := roof h
  obtain ⟨B,hB⟩ := narrow_decay r hm
  obtain ⟨D,hD⟩ := exp_tail (show 0 < c by unfold c; positivity) n
  refine ⟨|B| * 5^n * D,fun s hs z hz hx => ?_⟩
  rw [norm_mul,mul_left_comm]
  have ht := z.im_pos
  calc
    _ ≤ (|B| * Real.exp (-c*z.im)) * (5*z.im)^n :=
      mul_le_mul ((hB z hz).trans (by unfold c; gcongr; exact le_abs_self _))
        (hn s hs z hz hx) (by positivity) (by positivity)
    _ = |B| * 5^n * (z.im^n * Real.exp (-c*z.im)) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hD _ ht.le) (by positivity)

lemma chord_safe {v : Color → ℂ → ℍ → ℂ}
    (h : ∀ r, Calm (v r)) (hp : ∀ r, ∀ s ∈ sound, Period (7/32) (v r s))
    (hc : ∀ s ∈ sound, Period 1 (chord v s)) :
    Safe (fun s : sound => chord v s) := by
  refine ⟨(chord_calm h).soft, fun m hm => ?_⟩
  choose C hC using (fun r => word_quiet (h r) r hm)
  refine ⟨∑ r, C r, ?_⟩
  rintro ⟨s,hs⟩ t ht
  let f z := echo m z * chord v s z
  let g z := ∑ r, echo m z * narrow r m z * v r s z
  have ht' := lt_of_lt_of_le zero_lt_one ht
  have hf : Continuous f :=
    (echo_cont _).mul ((chord_calm h).soft.continuous ⟨s,hs⟩)
  have hf' : Period 1 f := by
    intro z
    unfold f
    rw [echo_period,hc s hs]
  have eq : band t f = band t g := by
    refine band_avg ht' hf hf' (fun z => ?_)
    simp only [f,g,chord, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    simp only [repeat_dash (hp r s hs) _ z, ← mul_assoc, ← Finset.sum_mul,narrow_avg]
  rw [eq, mul_comm t, ← le_div_iff₀ ht']
  have hh (x : ℝ) (hx : x ∈ Set.uIoc (-(1/2)) (1/2)) :
      ‖g (pt x t)‖ ≤ (∑ r, C r) / t := by
    rw [Set.uIoc_of_le (by norm_num)] at hx
    rw [Finset.sum_div]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun r _ => ?_)
    have hv := hC r s hs (pt x t)
    rw [pt_im _ ht',pt_re _ ht'] at hv
    rw [le_div_iff₀ ht',mul_comm]
    exact hv ht (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  apply (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans
  norm_num

lemma F_safe : Safe (fun s : sound => F s) :=
  chord_safe north_calm (fun r _ => north_period r) (fun _ hs => (F_invariant hs).period_one)

lemma P_safe : Safe (fun s : sound => P s) :=
  chord_safe south_calm (fun r _ => south_period r) (fun _ hs => (P_invariant hs).period_one)

end Safe

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin
