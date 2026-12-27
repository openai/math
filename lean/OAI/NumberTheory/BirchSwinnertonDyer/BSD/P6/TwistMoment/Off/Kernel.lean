module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.First
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Poisson
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion

/-!
# Poisson kernel H

Log coordinates in t. Archimedean Fourier sign negative. Repeated
integration by parts; log-derivatives via dilation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.TwistMoment.Off

open scoped Real Complex Topology Classical

open Filter MeasureTheory ContDiff
open scoped FourierTransform

/-- A smooth coefficient with the same support constraint as Φ. -/
structure Cap where
  f : ℝ → ℂ
  smooth : ContDiff ℝ ∞ f
  supp {y} : f y ≠ 0 → y ∈ Set.Icc 1 (rexp 1)

def cap (Φ : Weight) : Cap :=
  ⟨fun y => Φ.f y, Complex.ofRealCLM.contDiff.comp Φ.smooth,
   fun h => Φ.supp (Complex.ofReal_ne_zero.mp h)⟩

namespace Cap

variable (p : Cap)

lemma cost : ∃ C, ∀ y, Tab (p.f y) C := by
  have h : HasCompactSupport p.f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun _ => p.supp)
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuous p.smooth.continuous
  exact ⟨C,fun y => (hC y).trans (le_fee _)⟩

private lemma vanishes : ∀ᶠ y in 𝓝 (0:ℝ), p.f y = 0 := by
  filter_upwards [gt_mem_nhds zero_lt_one] with y hy
  exact by_contra fun ne => hy.not_ge (p.supp ne).1

def slope : Cap :=
  ⟨deriv p.f,(contDiff_infty_iff_deriv.mp p.smooth).2,
    fun h => (subset_tsupport _).trans (tsupport_deriv_subset.trans
      (closure_minimal (fun _ => p.supp) isClosed_Icc)) h⟩

private lemma derived (y) : HasDerivAt p.f (p.slope.f y) y :=
  ((contDiff_infty_iff_deriv.mp p.smooth).1 y).hasDerivAt

private def curv : Cap where
  f y := p.f y * -(y : ℂ)⁻¹
  smooth := by
    have := p.smooth
    refine contDiff_iff_contDiffAt.mpr fun y => ?_
    by_cases h : y = 0
    · subst y
      exact contDiffAt_const (c := (0:ℂ)) |>.congr_of_eventuallyEq
        (p.vanishes.mono fun y hy => by simp [hy])
    · change ContDiffAt ℝ ∞ (fun y => _ * -(Complex.ofRealCLM y)⁻¹) y
      fun_prop (disch := simpa)
  supp h := p.supp (left_ne_zero_of_mul h)

/-- Derivative update after dilation. -/
def step : Cap where
  f y := p.f y + y * p.slope.f y
  smooth := p.smooth.add (Complex.ofRealCLM.contDiff.mul p.slope.smooth)
  supp {y} ne := by
    by_cases h : p.f y = 0
    · rw [h,zero_add] at ne
      exact p.slope.supp (right_ne_zero_of_mul ne)
    · exact p.supp h

end Cap

variable (s : Setup) (p : Cap)

private def piece (k : ℕ) (t y : ℝ) :=
  p.f y * iteratedDeriv k s.W (t - Real.log y)

private lemma piece_deriv (k : ℕ) (t y : ℝ) :
    HasDerivAt (piece s p k t)
      (piece s p.slope k t y + piece s p.curv (k+1) t y) y := by
  by_cases e : y = 0
  · subst y
    simp only [piece,p.slope.vanishes.self_of_nhds,p.curv.vanishes.self_of_nhds,zero_mul,add_zero]
    exact (hasDerivAt_const _ (0:ℂ)).congr_of_eventuallyEq
      (p.vanishes.mono fun y h => by simp [piece,h])
  · have lt : (k : ℕ∞ω) < ∞ := WithTop.coe_lt_coe.mpr (_root_.ENat.natCast_lt_top _)
    have f := ((s.W_smooth.differentiable_iteratedDeriv k lt) _).hasDerivAt.scomp y
      ((Real.hasDerivAt_log e).const_sub t)
    unfold piece
    convert! (p.derived y).mul f using 1
    simp [Cap.curv,iteratedDeriv_succ,Complex.real_smul]
    ring

private lemma piece_cont (k t) : Continuous (piece s p k t) :=
  continuous_iff_continuousAt.mpr fun y => (piece_deriv s p k t y).continuousAt

private lemma piece_int (k t) : Integrable (piece s p k t) :=
  (piece_cont ..).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun _ h => p.supp (left_ne_zero_of_mul h)))

private lemma piece_bound (k : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ C, ∀ t y, Tab (piece s p k t y)
      (C + wind t - A * max t 0 - 1*|y|) := by
  obtain ⟨B,b⟩ := p.cost
  obtain ⟨C,c⟩ := s.W_log k
  obtain ⟨D,d⟩ := s.W_decay hA k
  refine ⟨B + max (C+1) (D+A) + rexp 1,fun t y => ?_⟩
  unfold piece
  by_cases ne : p.f y = 0
  · rw [ne,zero_mul]; exact tab_zero _
  obtain ⟨l,r⟩ := p.supp ne
  have yp : 0 < y := lt_of_lt_of_le zero_lt_one l
  rw [abs_of_pos yp]
  have u := (Real.log_le_iff_le_exp yp).mpr r
  by_cases h : t ≤ 0
  · rw [max_eq_right h]
    have w : wind (t - Real.log y) ≤ wind t + 1 := (wind_add ..).trans (by
      rw [wind_neg]
      linarith [show wind (Real.log y) ≤ Real.log y by
        simpa [abs_of_nonneg (Real.log_nonneg l)] using wind_le (Real.log y)])
    exact ((b y).mul (c _)).mono (by linarith [le_max_left (C+1) (D+A)])
  · rw [max_eq_left (not_le.mp h).le]
    exact ((b y).mul (d _)).mono (by
      linarith [mul_le_mul_of_nonneg_left u hA.le, wind_nonneg t, le_max_right (C+1) (D+A)])

private lemma ibp (k : ℕ) (t ν : ℝ) :
    2 * π * Complex.I * ν * 𝓕 (piece s p k t) ν =
      𝓕 (piece s p.slope k t) ν + 𝓕 (piece s p.curv (k+1) t) ν := by
  have e : deriv (piece s p k t) = piece s p.slope k t + piece s p.curv (k+1) t :=
    funext fun y => (piece_deriv ..).deriv
  calc
    _ = 𝓕 (deriv (piece s p k t)) ν :=
      (congrFun (Real.fourier_deriv (piece_int ..) (fun _ => (piece_deriv ..).differentiableAt)
        (by rw [e]; exact (piece_int ..).add (piece_int ..))) ν).symm
    _ = _ := by
      rw [e]
      conv => rhs; rw [← Pi.add_apply]
      refine congrFun ?_ ν
      apply VectorFourier.fourierIntegral_add Real.continuous_fourierChar _ (piece_int ..)
        (piece_int ..)
      exact continuous_fst.inner continuous_snd

lemma earn {x z : ℂ} {t A : ℝ} (h : Tab z A) (g : Tab (x*z) A) (k : |t| ≤ ‖x‖) :
    Tab z (Real.log 2 + A - wind t) := by
  rw [Tab, Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num), exp_wind,
    le_div_iff₀ (by positivity)]
  rw [Tab,norm_mul] at g
  linarith [h.le,mul_le_mul_of_nonneg_right k (norm_nonneg z)]

private lemma rapid (n k : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ C, ∀ t ν, Tab (𝓕 (piece s p k t) ν)
      (C + wind t - A*max t 0 - n*wind ν) := by
  induction n generalizing p k with
  | zero =>
    obtain ⟨B,b⟩ := piece_bound s p k hA
    refine ⟨2+B,fun t ν => ?_⟩
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine (tab_integral zero_lt_one (B+wind t-A*max t 0) (fun y =>
      ((tab_exp _).mul (b t y)).mono (by simp))).mono ?_
    rw [Nat.cast_zero]; linarith
  | succ n ih =>
    obtain ⟨B,b⟩ := ih p k
    obtain ⟨C,c⟩ := ih p.slope k
    obtain ⟨D,d⟩ := ih p.curv (k+1)
    let E := max B (Real.log 2 + max C D)
    refine ⟨Real.log 2 + E,fun t ν => (earn (A := E + wind t - A*max t 0 - n*wind ν)
      (x := 2 * π * Complex.I * ν) (t:=ν) ?_ ?_ ?_).mono ?_⟩
    · exact (b t ν).mono (by gcongr; exact le_max_left ..)
    · rw [ibp]
      refine (((c t ν).mono (b := max C D + wind t - A*max t 0 - n*wind ν)
        (by gcongr; exact le_max_left ..)).add
        ((d t ν).mono (by gcongr; exact le_max_right ..))).mono ?_
      linarith [show Real.log 2 + max C D ≤ E from le_max_right ..]
    · norm_num [abs_of_pos Real.pi_pos]
      nlinarith [Real.two_le_pi, abs_nonneg ν]
    · push_cast; linarith

def packet (t y : ℝ) := p.f y * s.W (t - Real.log y)

private lemma packet_eq (t) : packet s p t = piece s p 0 t := by
  funext y; simp [packet,piece]

lemma packet_ok (t : ℝ) :
    Continuous (packet s p t) ∧ Decay (packet s p t) ∧ Decay (𝓕 (packet s p t)) := by
  rw [packet_eq]
  refine ⟨piece_cont .., ?_, ?_⟩
  · have hs : HasCompactSupport (piece s p 0 t) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (fun _ h => p.supp (left_ne_zero_of_mul h))
    obtain ⟨C,h⟩ := ((hs.norm).mul_right (f' := fun y => y^2)).exists_bound_of_continuous
      ((piece_cont ..).norm.mul (by fun_prop))
    exact ⟨C,fun y => (le_abs_self _).trans (h y)⟩
  · obtain ⟨C,h⟩ := rapid s p 2 0 zero_lt_one
    refine ⟨rexp (C + wind t - 1*max t 0), fun y => ?_⟩
    have b := (h t y).le
    rw [Real.exp_sub, le_div_iff₀ (by positivity), Real.exp_nat_mul,exp_wind] at b
    rw [← sq_abs]
    exact le_trans (by gcongr; simp) b

def ν (a : ℕ+) (ℓ : ℤ) (t : ℝ) := (ℓ:ℝ) * rexp (-ht s.M0 - 2*ht a - t)

def H (a : ℕ+) (ℓ : ℤ) (t : ℝ) := 𝓕 (packet s p t) (ν s a ℓ t)

lemma H_bound {A : ℝ} (hA : 0 < A) (R : ℝ) :
    ∃ C, ∀ a ℓ t, Tab (H s p a ℓ t)
      (C + wind t - A*max t 0 - R*wind (ν s a ℓ t)) := by
  obtain ⟨C,h⟩ := rapid s p ⌈R⌉₊ 0 hA
  refine ⟨C,fun a ℓ t => ?_⟩
  rw [H,packet_eq]
  exact (h t _).mono (by gcongr; exact wind_nonneg _; exact Nat.le_ceil _)

lemma H_zero (Φ : Weight) (a t) :
    H s (cap Φ) a 0 t = s.Hzero Φ t := by
  rw [H,Real.fourier_real_eq_integral_exp_smul]
  simp [ν,packet,cap,Setup.Hzero]

/-! ## Dilation -/

variable (a : ℕ+) (ℓ : ℤ)

private def drive (t x : ℝ) :=
  (rexp t : ℂ) * (cexp ((-2*π*x*ν s a ℓ 0 : ℝ) * Complex.I) *
    packet s p t (rexp t * x))

private lemma H_drive (t) : H s p a ℓ t = ∫ x, drive s p a ℓ t x := by
  have h := fourier_scale (packet s p t) (Real.exp_pos t) (ν s a ℓ 0)
  rw [show (rexp t)⁻¹ * ν s a ℓ 0 = ν s a ℓ t by
    rw [ν,ν,sub_zero,Real.exp_sub _ t]
    ring, Real.fourier_real_eq_integral_exp_smul] at h
  unfold drive H
  rw [integral_const_mul]
  simp only [smul_eq_mul] at h
  rw [h,mul_inv_cancel_left₀ (by simp)]

private lemma drive_cont (t) : Continuous (drive s p a ℓ t) := by
  have := (packet_ok s p t).1
  unfold drive; fun_prop

private lemma drive_bound (B : ℝ) :
    ∃ C, ∀ t, |t| ≤ B → ∀ x,
      Tab (drive s p a ℓ t x) (C - rexp (-B) * |x|) := by
  obtain ⟨C,h⟩ := piece_bound s p 0 zero_lt_one
  refine ⟨C+2*B,fun t ht x => ?_⟩
  rw [drive,packet_eq,Complex.ofReal_exp]
  refine ((tab_exp _).mul ((tab_exp _).mul (h t _))).mono ?_
  rw [abs_mul,abs_of_pos (Real.exp_pos t)]
  simp
  linarith [le_abs_self t, wind_le t, le_max_right t 0,
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp ht).1) (abs_nonneg x)]

private lemma drive_fixed (t x) : drive s p a ℓ t x =
    (rexp t : ℂ) * p.f (rexp t * x) *
      (cexp ((-2*π*x*ν s a ℓ 0 : ℝ) * Complex.I) * s.W (-Real.log x)) := by
  unfold drive packet
  by_cases hx : x = 0
  · simp [hx,p.vanishes.self_of_nhds]
  rw [Real.log_mul (Real.exp_ne_zero _) hx, Real.log_exp, show t-(t+Real.log x) = -Real.log x by ring]
  ring

private lemma drive_deriv (t x) :
    HasDerivAt (fun u => drive s p a ℓ u x) (drive s p.step a ℓ t x) t := by
  simp_rw [drive_fixed]
  apply HasDerivAt.mul_const
  convert! (Real.hasDerivAt_exp t).ofReal_comp.mul
    ((p.derived _).scomp t ((Real.hasDerivAt_exp t).mul_const x)) using 1
  rw [Function.comp_apply,Complex.real_smul,Cap.step]
  ring

lemma H_deriv (t) : HasDerivAt (H s p a ℓ) (H s p.step a ℓ t) t := by
  obtain ⟨C,c⟩ := drive_bound s p a ℓ |t|
  obtain ⟨D,d⟩ := drive_bound s p.step a ℓ (|t|+1)
  have v : {u | |u| ≤ |t|+1} ∈ 𝓝 t :=
    continuous_abs.continuousAt.preimage_mem_nhds (ge_mem_nhds (lt_add_one _))
  rw [funext (H_drive s p a ℓ),H_drive s p.step]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := drive s p a ℓ) v
    (Eventually.of_forall fun _ => (drive_cont ..).aestronglyMeasurable)
    (tab_integrable (Real.exp_pos _) C (drive_cont ..) (c _ le_rfl))
    (drive_cont ..).aestronglyMeasurable
    (Eventually.of_forall fun x u hu => d u hu x)
    (tail_cost (Real.exp_pos _) D)
    (Eventually.of_forall fun _ _ _ => drive_deriv ..)).2

lemma H_cont : Continuous (H s p a ℓ) :=
  continuous_iff_continuousAt.mpr fun _ => (H_deriv ..).continuousAt

end BSD.P6.TwistMoment.Off

/-! ## Mellin transform of H -/

namespace BSD.P6.TwistMoment.Off

open scoped Real Complex Topology Classical

open Filter MeasureTheory
open scoped FourierTransform

variable (s : Setup) (p : Cap)

private lemma wind_cost {L : ℝ} (h : 0 < L) :
    ∃ C, ∀ t, wind t - (L+1)*max t 0 ≤ C - L*t := by
  refine ⟨1/L + L,fun t => ?_⟩
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht]
    linarith [show 0 ≤ 1/L by positivity, show wind t ≤ t by simpa [abs_of_nonneg ht] using wind_le t]
  · rw [max_eq_right (not_le.mp ht).le]
    have v := lose_exp (1/L) (by positivity) (wind t)
    rw [exp_wind, abs_of_neg (not_le.mp ht)] at v
    have := mul_le_mul_of_nonneg_left v h.le
    rw [mul_sub,← mul_assoc, sq (1/L),← mul_assoc L (1/L), one_div, mul_inv_cancel₀ h.ne'] at this
    rw [one_div]
    linarith

lemma H_cost {L : ℝ} (h : 0 < L) :
    ∃ C, ∀ a ℓ t, Tab (H s p a ℓ t) (C - L*t) := by
  obtain ⟨C,c⟩ := H_bound s p (A:=L+1) (by positivity) 0
  obtain ⟨D,d⟩ := wind_cost h
  exact ⟨C+D,fun a ℓ t => (c a ℓ t).mono (by linarith [d t])⟩

lemma H_trade {L R : ℝ} (hr : 0 ≤ R) (h : 0 < L+R) :
    ∃ C, ∀ {ℓ : ℤ} {j : ℕ+}, (ℓ = j ∨ ℓ = -j) → ∀ a t,
      Tab (H s p a ℓ t) (C - L*t - R*(ht j - 2*ht a)) := by
  obtain ⟨C,c⟩ := H_bound s p (A:=L+R+1) (by linarith) R
  obtain ⟨D,d⟩ := wind_cost h
  refine ⟨C+D+R*ht s.M0,?_⟩
  intro ℓ j hℓ a t
  refine (c a ℓ t).mono ?_
  have hf : ht j + (-ht s.M0 - 2*ht a - t) ≤ wind (ν s a ℓ t) := by
    rw [← Real.exp_le_exp,exp_wind, ν, Real.exp_add, exp_ht,abs_mul,
      abs_of_pos (Real.exp_pos _)]
    rcases hℓ with rfl|rfl <;> simp
  linarith [mul_le_mul_of_nonneg_left hf hr, d t]

private def kernel (a : ℕ+) (ℓ : ℤ) (z : ℂ) (t : ℝ) :=
  H s p a ℓ t * cexp (z*t)

def star (a : ℕ+) (ℓ : ℤ) (z : ℂ) :=
  ∫ t, H s p a ℓ t * cexp (z*t)

private lemma kernel_cont (a ℓ z) : Continuous (kernel s p a ℓ z) :=
  (H_cont ..).mul (by fun_prop)

private lemma kernel_bound {R x y : ℝ} (hr : 0 ≤ R)
    (hx : 0 < x+R) (hy : x ≤ y) :
    ∃ δ > 0, ∃ C, ∀ {ℓ : ℤ} {j : ℕ+}, (ℓ = j ∨ ℓ = -j) → ∀ a (z : ℂ),
      x ≤ z.re → z.re ≤ y → ∀ t,
      Tab (kernel s p a ℓ z t) (C + 2*R*ht a - δ*|t|) := by
  let δ := (x+R)/2
  have hd : 0 < δ := half_pos hx
  obtain ⟨C,c⟩ := H_trade s p hr (L:=x-δ) (by unfold δ; linarith)
  obtain ⟨D,d⟩ := H_trade s p hr (L:=y+δ) (by linarith)
  refine ⟨δ,hd,max C D,?_⟩
  intro ℓ j hℓ a z l r t
  by_cases ht : 0 ≤ t
  · refine ((d hℓ a t).mul (tab_exp _)).mono ?_
    simp [abs_of_nonneg ht]
    nlinarith [le_max_right C D, ht_nonneg j]
  · refine ((c hℓ a t).mul (tab_exp _)).mono ?_
    simp [abs_of_neg (not_le.mp ht)]
    nlinarith [le_max_left C D, ht_nonneg j]

variable (a : ℕ+) {ℓ : ℤ} {j : ℕ+}

private lemma kernel_int (hℓ : ℓ = j ∨ ℓ = -j) (z : ℂ) :
    Integrable (kernel s p a ℓ z) := by
  obtain ⟨δ,h,C,c⟩ := kernel_bound s p (R:=1+|z.re|) (by positivity)
    (by linarith [neg_abs_le z.re]) (le_refl z.re)
  exact tab_integrable h _ (kernel_cont ..) (c hℓ a z le_rfl le_rfl)

lemma star_diff (hℓ : ℓ = j ∨ ℓ = -j) :
    Differentiable ℂ (star s p a ℓ) := by
  intro z
  obtain ⟨δ,h,C,c⟩ := kernel_bound s p (R:=2+|z.re|) (by positivity)
    (x:=z.re-1) (by linarith [neg_abs_le z.re]) (y:=z.re+1) (by linarith)
  refine integral_diff (F:=kernel s p a ℓ) h (C + 2*(2+|z.re|)*ht a) ?_
  filter_upwards [Complex.continuous_re.continuousAt (x:=z) |>.eventually
    (Icc_mem_nhds (sub_one_lt _) (lt_add_one _))] with w hw
  exact ⟨kernel_cont .., fun t =>
    ⟨by unfold kernel; fun_prop, c hℓ a w hw.1 hw.2 t⟩⟩

private lemma star_step (hℓ : ℓ = j ∨ ℓ = -j) (z : ℂ) :
    (-z) * star s p a ℓ z = star s p.step a ℓ z := by
  have h := kernel_int s p a hℓ z
  have k := kernel_int s p.step a hℓ z
  have e := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun t => ?_) (k.add (h.const_mul z)) h
  · rw [integral_add' k (h.const_mul z),integral_const_mul] at e
    change star s p.step a ℓ z + z * star s p a ℓ z = 0 at e
    linear_combination -e
  · simp only [kernel,Pi.add_apply]
    convert! (H_deriv s p a ℓ t).mul
      (((hasDerivAt_id' t).ofReal_comp.const_mul z).cexp) using 1
    push_cast
    ring

lemma star_bound {x y : ℝ} (hx : -(1/2) < x) (hy : x ≤ y) (n : ℕ) :
    ∃ C, ∀ {ℓ : ℤ} {j : ℕ+}, (ℓ = j ∨ ℓ = -j) → ∀ a (z : ℂ), x ≤ z.re → z.re ≤ y →
      Tab (star s p a ℓ z) (C + ht a - n*wind z.im) := by
  induction n generalizing p with
  | zero =>
    obtain ⟨δ,h,C,c⟩ := kernel_bound s p (R:=1/2) (by norm_num)
      (by linarith) hy
    refine ⟨2/δ+C,fun hℓ a z l r =>
      (tab_integral h _ (c hℓ a z l r)).mono ?_⟩
    rw [Nat.cast_zero]
    linarith
  | succ n ih =>
    obtain ⟨C,c⟩ := ih p
    obtain ⟨D,d⟩ := ih p.step
    refine ⟨Real.log 2 + max C D,?_⟩
    intro ℓ j hℓ a z l r
    refine (earn (A:=max C D + ht a - n*wind z.im)
      (t:=z.im) (x:=-z) ?_ ?_ ?_).mono ?_
    · exact (c hℓ a z l r).mono (by gcongr; exact le_max_left ..)
    · rw [star_step _ _ _ hℓ]
      exact (d hℓ a z l r).mono (by gcongr; exact le_max_right ..)
    · rw [norm_neg]; exact Complex.abs_im_le_norm _
    · push_cast; linarith

/-- Inversion on Re=2. -/
lemma star_inverse (hℓ : ℓ = j ∨ ℓ = -j) (t : ℝ) :
    Line 2 (damp (star s p a ℓ) t) (H s p a ℓ t) := by
  let K := kernel s p a ℓ 2
  let F := star s p a ℓ
  have fc := (star_diff s p a hℓ).continuous
  obtain ⟨C,c⟩ := star_bound s p (by norm_num) (le_refl 2) 2
  have b (z : ℂ) (hz : z.re = 2) :
      Tab (F z) (C + ht a - 2*wind z.im) := by
    simpa using c hℓ a z hz.ge hz.le
  constructor
  · refine (line_scan (C+ht a-2*t) ?_ ?_).1
    · exact (fc.mul (show Continuous (fun z => cexp (-(t:ℂ)*z)) by fun_prop)).comp (yard_cont _)
    · intro z hz
      refine ((b z hz).mul (tab_exp _)).mono ?_
      simp [hz]; linarith
  have four (u : ℝ) : 𝓕 K u = F (yard 2 (-(2*π)*u)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    unfold F star
    congr 1; funext x
    rw [smul_eq_mul]
    unfold K kernel yard
    rw [mul_left_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  have int : Integrable (𝓕 K) := by
    rw [funext four]
    exact (line_scan _ (fc.comp (yard_cont 2)) b).1.comp_mul_left' (by simp [Real.pi_ne_zero])
  apply mul_right_cancel₀ (Complex.exp_ne_zero (2*(t:ℂ)))
  change scan 2 (damp F t) * _ = K t
  have k : Integrable K := kernel_int _ _ _ hℓ _
  rw [← k.fourierInv_fourier_eq int (kernel_cont .. |>.continuousAt),
      Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  have sc : scan 2 (damp F t) = ∫ u, damp F t (yard 2 (-(2*π)*u)) := by
    rw [Measure.integral_comp_mul_left (fun u => damp F t (yard 2 u)),
      abs_inv, abs_neg, abs_of_pos (by positivity), Complex.real_smul]
    unfold scan
    push_cast
    ring
  rw [sc,← integral_mul_const]
  congr 1; funext u
  rw [damp,mul_assoc,← Complex.exp_add,smul_eq_mul,four,mul_comm (F _)]
  unfold yard
  push_cast
  ring_nf

end BSD.P6.TwistMoment.Off

end OAI.NumberTheory.BirchSwinnertonDyer
