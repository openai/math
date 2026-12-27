module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Spikes

/-!
# Safety and spike estimates
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

variable {ι : Type*} {x : ι → ℍ} {w : ι → ℝ} {m : ℕ} {S : ℕ → Set Wire}

/-- Horizontal error after removing exceptions, when all exceptions give a common term. -/
theorem horizontal (hp : Playing x w) (hg : Breaks x S)
    (hm : Key m) (hf : (S m).Finite) (j : Part)
    (r : ι → ℝ → ℂ)
    (he : ∀ M ∈ S m, M.val.det = m ∧ ∀ i t, reply j M (x i) t = r i t) :
    ∃ C, ∀ i t, 1 ≤ t →
      t * ‖(w i : ℂ) * (band t (fun z => echo m z * choir j (x i) z)
        - (Nat.card (S m) : ℂ) * r i t)‖ ≤ C := by
  obtain ⟨ε,hε,g⟩ := hg
  obtain ⟨P,p⟩ := hp.heat j (show 0 < 4*π*ε by positivity)
  refine ⟨(∑' M,weight M) * P 1,fun i t ht => ?_⟩
  have t0 : 0 < t := by linarith
  have e : HasSum ((S m).indicator (fun _ => r i t))
      ((Nat.card (S m) : ℂ) * r i t) := by
    have := hf.fintype
    apply hasSum_subtype_iff_indicator.mp
    simp only [Function.comp_def,Nat.card_eq_fintype_card]
    simpa using hasSum_fintype (fun _ : S m => r i t)

  have nt (y : ℂ) : ‖(t : ℂ) * y‖ = t * ‖y‖ := by simp [abs_of_pos t0]
  rw [← nt]
  refine ((((choir_reply (x i) m j t0).sub e).mul_left (w i : ℂ)).mul_left
    (t : ℂ)).norm_le_of_bounded (weight_sum.hasSum.mul_right _) (fun M => ?_)
  have h0 : 0 ≤ weight M * P 1 := mul_nonneg (weight_pos _).le (P.nonneg _)
  by_cases s : M ∈ S m
  · obtain ⟨d,k⟩ := he M s
    simpa [s,d,k] using h0
  rw [indicator_of_notMem s, sub_zero]
  by_cases d : M.val.det = m
  swap
  · simpa [d] using h0
  rw [_root_.ite_eq_left d,reply,nt,norm_mul,norm_mul, Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply le_trans _ ((p M i t t0).trans
    (mul_le_mul_of_nonneg_left (P.mono (inv_le_one_of_one_le₀ ht)) (weight_pos M).le))
  gcongr ?_ * (_ * (_ * Real.exp ?_))
  · linarith
  · have := mul_le_mul_of_nonneg_right (g i m hm M d s)
      (by positivity : 0 ≤ 4*π*t)
    linarith

theorem safe_weighted (hp : Playing x w) (hg : Breaks x (fun _ => ∅)) (j : Part) :
    Safe (fun i z => w i * choir j (x i) z) := by
  refine ⟨hp.soft _, fun m hm => ?_⟩
  obtain ⟨C,c⟩ := horizontal hp hg hm finite_empty j (fun _ _ => 0) (by simp)
  simp only [mul_zero,sub_zero] at c
  refine ⟨C,fun i t ht => ?_⟩
  simp only [mul_left_comm _ (w i : ℂ),band_mul]
  exact c i t ht

theorem safe_unit (hp : Playing x (fun _ => 1)) (hg : Breaks x (fun _ => ∅)) (j : Part) :
    Safe (fun i => choir j (x i)) := by
  simpa only [Complex.ofReal_one,one_mul] using safe_weighted hp hg j

theorem safe_near {v : ℍ} (hv : Clear v) :
    ∃ K ∈ 𝓝 v, (∀ y ∈ K, Clear y) ∧ ∀ j, Safe (fun y : K => choir j y) := by
  obtain ⟨K,n,c,h⟩ := local_gap v
  have b := h.of_clear hv
  exact ⟨K,n,fun y hy => b.clear ⟨y,hy⟩, safe_unit (Playing.compact c) b⟩

variable {v : ℍ}

def rate (m : ℕ) (v y : ℍ) : ℝ := π*m/(v.im*y.im)

def radic (v y : ℍ) := ‖(y : ℂ)-v‖

def wing (m : ℕ) (v y : ℍ) (t : ℝ) : ℂ :=
  t * (Real.exp (-(rate m v y * radic v y ^ 2)*t) : ℂ)

def amp (m : ℕ) [NeZero m] (v : ℍ) : ℂ := 2 * (mass m v : ℂ)

theorem wing_cont (m v y) : Continuous (wing m v y) := by
  unfold wing; fun_prop

theorem tone_horizontal (hp : Playing x (fun _ => 1))
    (hg : Breaks x (fun m => spike m v)) [NeZero m] (hm : Key m) :
    ∃ C, ∀ i t, 1 ≤ t →
      ‖band t (fun z => echo m z * choir .tone (x i) z)
        - amp m v * wing m v (x i) t‖ ≤ C := by
  obtain ⟨C,h⟩ := horizontal hp hg hm (spike_finite hm v) .tone
    (fun i => wing m v (x i)) (by
      rintro M ⟨d,r⟩
      refine ⟨d,fun i t => ?_⟩
      rw [reply,coeff,wing,pole_shape r,d,Int.cast_natCast,rate,radic]
      ring_nf)

  simp only [Complex.ofReal_one,one_mul,(spike_count hm v).2,Nat.cast_mul,Nat.cast_ofNat] at h
  exact ⟨C,fun i t ht => (le_mul_of_one_le_left (norm_nonneg _) ht).trans (h i t ht)⟩

def accent (v y : ℍ) (t : ℝ) : ℂ :=
  7 * (amp 5 v * wing 5 v y t) - 3 * (amp 13 v * wing 13 v y t)

theorem accent_cont (v y) : Continuous (accent v y) :=
  (continuous_const.mul (continuous_const.mul (wing_cont ..))).sub
    (continuous_const.mul (continuous_const.mul (wing_cont ..)))

theorem accent_horizontal (hp : Playing x (fun _ => 1))
    (hg : Breaks x (fun m => spike m v)) :
    ∃ C, ∀ i t, 1 ≤ t →
      ‖band t (fun z => principal z * choir .tone (x i) z)
        - accent v (x i) t‖ ≤ C := by
  obtain ⟨A,a⟩ := tone_horizontal hp hg (Or.inl rfl)
  obtain ⟨B,b⟩ := tone_horizontal hp hg (Or.inr rfl)
  refine ⟨‖(7:ℂ)‖ * A + ‖(3:ℂ)‖ * B,fun i t ht => ?_⟩
  rw [pp_band (choir_ct ..) (by linarith), accent, sub_sub_sub_comm,
    ← mul_sub, ← mul_sub]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul]
  gcongr
  exact a i t ht
  exact b i t ht

/-! ## The logarithmic singularity of the model -/

variable {a b T : ℝ}

private theorem over_int {F : ℝ → ℂ} (h : Continuous F) (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => F t / (t : ℂ)^2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact h.continuousOn.div (by fun_prop)
    (fun _ ht => pow_ne_zero _ (by exact_mod_cast (ha.trans_le ht.1).ne'))

private theorem wing_split (m v y) (hb : 1 ≤ b) (hT : b ≤ T)
    (ha : 0 < a) (h : rate m v y * radic v y ^ 2 = a) :
    ‖(∫ t : ℝ in 1..T, wing m v y t / (t : ℂ)^2) - Real.log b‖ ≤ a*b + a⁻¹/b := by
  have bp := zero_lt_one.trans_le hb
  have f := over_int (wing_cont m v y) zero_lt_one hb
  have g := over_int (wing_cont m v y) bp hT
  have e t (ht : 0 < t) : wing m v y t / (t : ℂ)^2 = Real.exp (-a*t) / (t : ℂ) := by
    have t0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [wing,h]; field_simp
  rw [← intervalIntegral.integral_add_adjacent_intervals f g, add_sub_right_comm]
  apply (norm_add_le ..).trans
  apply add_le_add

  · have j : IntervalIntegrable (fun t : ℝ => 1/(t : ℂ)) volume 1 b := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hb]
      exact continuousOn_const.div Complex.continuous_ofReal.continuousOn
        (fun t ht => by exact_mod_cast (zero_lt_one.trans_le ht.1).ne')
    have k : (∫ t : ℝ in 1..b, 1/(t : ℂ)) = Real.log b := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => (Real.log t : ℂ)) _ j]
      · simp
      · rw [uIcc_of_le hb]
        intro t ht
        simpa using (Real.hasDerivAt_log (zero_lt_one.trans_le ht.1).ne').ofReal_comp
    rw [← k, ← intervalIntegral.integral_sub f j]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := a) ?_).trans ?_
    · rw [uIoc_of_le hb]
      intro t ht
      have t0 := zero_lt_one.trans ht.1
      rw [e t t0, ← sub_div, norm_div, Complex.norm_real,
        Real.norm_of_nonneg t0.le, div_le_iff₀ t0, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      have := Real.exp_le_one_iff.mpr (show -a*t ≤ 0 by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
      rw [abs_of_nonneg (sub_nonneg.mpr this)]
      linarith [Real.add_one_le_exp (-a*t)]
    · rw [abs_of_nonneg (sub_nonneg.mpr hb)]
      gcongr; linarith

  · refine ceiling bp hT (by positivity) (fun t ht => ?_)
    have t0 := bp.trans ht.1
    rw [e t t0,norm_div,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg t0.le, Real.norm_of_nonneg (Real.exp_pos _).le,
      neg_mul, Real.exp_neg]
    field_simp
    linarith [Real.add_one_le_exp (a*t)]

private theorem wing_near (hm : 0 < m) (v) :
    ∃ C, ∀ᶠ y in 𝓝[≠] v, ∀ᶠ T in atTop,
      ‖(∫ t : ℝ in 1..T, wing m v y t / (t : ℂ)^2)
          + 2 * Real.log ‖(y : ℂ) - v‖‖ ≤ C := by
  have p (y) : 0 < rate m v y := by
    unfold rate
    have := v.im_pos; have := y.im_pos
    positivity
  have ct : Continuous (rate m v) := continuous_const.div
    (continuous_const.mul continuous_im) (fun y => mul_ne_zero v.im_ne_zero y.im_ne_zero)
  let k y := rate m v y + (rate m v y)⁻¹
  have c : Continuous k := ct.add (ct.inv₀ (fun y => (p y).ne'))
  have r : Continuous (radic v) := (continuous_coe.sub continuous_const).norm
  refine ⟨k v+1,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (c.continuousAt.eventually
      (ge_mem_nhds (show k v < k v + 1 by linarith))),
    mem_nhdsWithin_of_mem_nhds (r.continuousAt.eventually
      (ge_mem_nhds (show radic v v < 1 by simp [radic])))] with y hy hb hr

  have r0 : 0 < radic v y := norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun e => hy (isEmbedding_coe.injective e)))
  have s0 := pow_pos r0 2
  have l := (one_le_inv₀ s0).mpr (pow_le_one₀ r0.le hr)
  filter_upwards [eventually_ge_atTop ((radic v y ^ 2)⁻¹)] with T hT
  have h := wing_split m v y l hT (mul_pos (p y) s0) rfl
  rw [Real.log_inv, Real.log_pow,Complex.ofReal_neg,Complex.ofReal_mul,
    mul_inv_cancel_right₀ s0.ne', div_inv_eq_mul,mul_inv,
    inv_mul_cancel_right₀ s0.ne'] at h
  norm_num only [sub_neg_eq_add,Nat.cast_ofNat,Complex.ofReal_ofNat] at h
  exact h.trans hb

theorem accent_near (v) :
    ∃ C, ∀ᶠ y in 𝓝[≠] v, ∀ᶠ T in atTop,
      ‖(∫ t : ℝ in 1..T, accent v y t / (t : ℂ)^2)
          + 4 * (charge v : ℂ) * Real.log ‖(y : ℂ) - v‖‖ ≤ C := by
  obtain ⟨A,a⟩ := wing_near (m := 5) (by decide) v
  obtain ⟨B,b⟩ := wing_near (m := 13) (by decide) v
  refine ⟨‖7 * amp 5 v‖*A + ‖3 * amp 13 v‖*B,?_⟩
  filter_upwards [a,b] with y a b
  filter_upwards [a,b,eventually_ge_atTop 1] with T a b ht

  have e (t : ℝ) : accent v y t / (t : ℂ)^2 =
      7 * amp 5 v * (wing 5 v y t / (t : ℂ)^2) -
      3 * amp 13 v * (wing 13 v y t / (t : ℂ)^2) := by unfold accent; ring
  simp only [e]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · have h := mul_le_mul_of_nonneg_left a (norm_nonneg (7 * amp 5 v))
    have k := mul_le_mul_of_nonneg_left b (norm_nonneg (3 * amp 13 v))
    rw [← norm_mul] at h k
    refine le_trans (le_of_eq ?_) ((norm_sub_le ..).trans (add_le_add h k))
    congr 1
    simp only [charge, amp, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
    ring
  · exact (over_int (wing_cont ..) zero_lt_one ht).const_mul _
  · exact (over_int (wing_cont ..) zero_lt_one ht).const_mul _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
