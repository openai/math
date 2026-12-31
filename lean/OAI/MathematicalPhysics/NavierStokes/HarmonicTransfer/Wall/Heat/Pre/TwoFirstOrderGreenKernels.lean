module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.Heat.Pre.LogarithmicTimeAndOpticalEstimates
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# The two first-order Green kernels

Construction of `Pair`. Stable branch uses past alone, unstable branch
uses past in the low-`P` zone of the source and future in the
high-`P` zone (cf. A13.4). `H` gives the propagation factor, based
on the decaying Bessel solution. Its exponential is clipped to allow
symbol estimates even off the half-line required in the PDE.
-/

open OAI.Analysis AsymptoticField AsymptoticField.FourierTransform
open StandardScale
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Wall.Heat.Pre
open AsymptoticField Set FocusingFixedPoint
open scoped FastCol

variable [Scale]

/-!
## Construction of the homogeneous profile

Up to normalization, this gives the decaying solution from the modified
Bessel function of order 2/3. All we need is an elementary integral,
essentially

    ∫₀^∞ exp(−v) (v(v + 2x))^(1/6) dv.

Use v = t^6 to make the integrand smooth at the endpoint.
-/

namespace Bessel

variable {x t : 𝓡}

def D (x t : 𝓡) := t ^ 6 + 2 * x
def F (x t : 𝓡) := (cexp (-(t ^ 6)) * t ^ 6) * crpow (D x t) (1 / 6)
def F₁ (x t : 𝓡) := F x t / D x t / 3
def F₂ (x t : 𝓡) := -(5 / 3) * (F₁ x t / D x t)

def L (x : 𝓡) := intervalIntegral 0 clogN (F x)
def L₁ (x : 𝓡) := intervalIntegral 0 clogN (F₁ x)
def L₂ (x : 𝓡) := intervalIntegral 0 clogN (F₂ x)
def g (x : 𝓡) := 1 - L₁ x / L x

lemma v_nonneg (t : 𝓡) : 0 ≤ t ^ 6 := by positivity

lemma Dpos (hx : 0 < x) (t) : 0 < D x t :=
  add_pos_of_nonneg_of_pos (v_nonneg t) (mul_pos (by norm_num) hx)

lemma ok (t) : ExpOK (-(t ^ 6)) :=
  .of_nonpos (neg_nonpos.mpr (v_nonneg t))

def Family (f : 𝓡 → 𝓡 → 𝓡) : Prop :=
  RegularOn (fun p => f p.1 p.2) (Ioi 0 ×ˢ univ)

lemma Family.row {f} (hf : Family f) (hx : 0 < x) : NearlyInternal (f x) :=
  (hf.comp (f := fun t => (x, t)) (by fun_prop)
    (S := univ) (fun _ _ => ⟨hx, trivial⟩)).ni

lemma Family.on {f} (hf : Family f) :
    RegularOn (fun p => f p.1 p.2) (Ioi 0 ×ˢ uIcc 0 clogN) :=
  hf.mono (prod_mono Subset.rfl (subset_univ _))

lemma reg_D : Family D := by unfold Family D; fun_prop

lemma reg_F : Family F := by
  unfold Family F
  exact (((by fun_prop : RegularOn (fun p : 𝓡 × 𝓡 => -(p.2 ^ 6)) (Ioi 0 ×ˢ univ)).cexp
    (fun _ _ => ok _)).mul (by fun_prop)).mul
      (reg_D.crpow (fun _ h => (Dpos h.1 _).ne') _)

lemma reg₁ : Family F₁ :=
  (reg_F.div reg_D (fun _ h => (Dpos h.1 _).ne')).div (.const 3) (by norm_num)

lemma reg₂ : Family F₂ :=
  (RegularOn.const _).mul (reg₁.div reg_D (fun _ h => (Dpos h.1 _).ne'))

lemma reg_L : RegularOn L (Ioi 0) := reg_F.on.intervalIntegral_const_open isOpen_Ioi
lemma reg_L₁ : RegularOn L₁ (Ioi 0) := reg₁.on.intervalIntegral_const_open isOpen_Ioi

/-! ## Size and regularity -/

lemma norm_D (hx : 0 < x) (t) : ‖D x t‖ = max ‖t ^ 6‖ ‖x‖ := by
  rw [D, norm_add_of_nonneg (v_nonneg t) (mul_nonneg zero_le_two hx.le),
    norm_mul, norm_ofNat_col, one_mul]

abbrev box (x : 𝓡) := {u : 𝓡 | ‖u‖ ≤ ‖x‖}

lemma jet_D (hx : 0 < x) (t) :
    JetBound (box x) (fun y => D y t) x ‖D x t‖ := by
  rw [norm_D hx]
  refine (JetBound.const _).add (((JetBound.const 2).mul (JetBound.id le_rfl (fun _ h => h))).mono ?_)
  rw [norm_ofNat_col, one_mul]

def amp (x : 𝓡) : ℝ := max 1 ‖x‖ ^ (1 / 6 : ℝ)

lemma jet_F (hx : 0 < x) (ht : ‖t ^ 6‖ ≤ 1) :
    JetBound (box x) (fun y => F y t) x (‖t ^ 6‖ * amp x) := by
  refine ((JetBound.const _).mono ?_).mul ?_
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_cexp_le (neg_nonpos.mpr (v_nonneg t)))
  · refine ((jet_D hx t).crpow (Dpos hx _).ne' le_rfl _).mono ?_
    rw [norm_crpow, norm_D hx]
    exact Real.rpow_le_rpow (by positivity) (max_le_max ht le_rfl) (by norm_num)

lemma amp_pos (x) : 0 < amp x := by unfold amp; positivity

lemma v_le (ht : t ∈ uIcc 0 clogN) : ‖t ^ 6‖ ≤ 1 := by
  rw [uIcc_of_le clogN_pos.le] at ht
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) ((AsymptoticField.norm_mono ht.1 ht.2).trans_eq norm_clogN)

lemma jet_L (hx : 0 < x) : JetBound (box x) L x (amp x) := by
  refine (JetBound.ci reg_F.on isOpen_Ioi hx (A := amp x) ?_).mono ?_
  · exact fun _ ht => (jet_F hx (v_le ht)).mono (mul_le_of_le_one_left (amp_pos _).le (v_le ht))
  · rw [sub_zero, norm_clogN, one_mul]

lemma jet_L₁ (hx : 0 < x) : JetBound (box x) L₁ x (amp x) := by
  refine (JetBound.ci reg₁.on isOpen_Ioi hx (A := amp x) ?_).mono ?_
  · intro t ht
    refine (((jet_F hx (v_le ht)).div (jet_D hx t) (Dpos hx t).ne' le_rfl).div
      (.const 3) (by norm_num) le_rfl).mono ?_
    rw [norm_ofNat_col, div_one, div_le_iff₀ (norm_pos_iff.mpr (Dpos hx t).ne'),
      mul_comm, norm_D hx]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (amp_pos _).le
  · rw [sub_zero, norm_clogN, one_mul]

lemma norm_L (hx : 0 < x) : ‖L x‖ = amp x := by
  apply (jet_L hx).norm.antisymm
  have hh : ‖(1 / 2 : 𝓡)‖ = 1 := by rw [norm_div, norm_one, norm_ofNat_col, div_one]
  rw [← one_mul (amp x), ← hh, ← sub_half (1 : 𝓡)]
  refine ((reg_F.row hx).mono (subset_univ _)).norm_intervalIntegral_rect
    (fun _ _ => mul_nonneg (mul_nonneg (cexp_nonneg _) (v_nonneg _)) (crpow_nonneg ..))
    (half_pos zero_lt_one).le (half_le_self zero_le_one) one_lt_clogN.le ?_
  intro t ht
  have h0 := (half_pos zero_lt_one).le.trans ht.1
  have nt : ‖t‖ = 1 :=
    ((AsymptoticField.norm_mono h0 ht.2).trans_eq norm_one).antisymm <|
      hh.symm.trans_le (AsymptoticField.norm_mono (half_pos zero_lt_one).le ht.1)
  have he := norm_cexp_mono (ok t) (neg_le_neg (pow_le_one₀ h0 ht.2 (n := 6)))
  rw [← fixed_one, ← fixed_neg, cexp_fixed, norm_fixed (Real.exp_pos _).ne'] at he
  rw [F, norm_mul, norm_mul, norm_crpow, norm_D hx, norm_pow, nt, one_pow, mul_one]
  exact le_mul_of_one_le_left (amp_pos x).le he

lemma nz (hx : 0 < x) : L x ≠ 0 :=
  norm_pos_iff.mp ((norm_L hx).symm ▸ amp_pos x)

lemma comparable {y} (hx : 0 < x) (hy : 0 < y) (h : ‖x - y‖ ≤ 1) :
    ‖L x‖ = ‖L y‖ := by
  have aux {x y : 𝓡} (h : ‖x - y‖ ≤ 1) : max 1 ‖x‖ ≤ max 1 ‖y‖ := by
    rw [← sub_add_cancel x y]
    exact max_le (le_max_left ..)
      ((IsUltrametricDist.norm_add_le_max ..).trans (max_le_max h le_rfl))
  rw [norm_L hx, norm_L hy, amp, amp, (aux h).antisymm (aux ((norm_sub_rev y x).trans_le h))]

lemma jet_g (hx : 0 < x) : JetBound (box x) g x 1 :=
  ((JetBound.const _).sub ((jet_L₁ hx).div (jet_L hx) (nz hx) (norm_L hx).ge)).mono
    (by rw [norm_one, div_self (amp_pos _).ne', max_self])

/-! ## ODE -/

lemma family_deriv {f} (hf : Family f) (hx : 0 < x) (k)
    (h : ∀ t, HasDerivAt (fun y => f y t) (k t) x) :
    HasDerivAt (fun y => intervalIntegral 0 clogN (f y)) (intervalIntegral 0 clogN k) x := by
  have hd := (((hf.on.intervalIntegral_const_open isOpen_Ioi).regAt
    (isOpen_Ioi.mem_nhds hx)).diff).hasDerivAt
  have he := hf.on.cds_intervalIntegral_const_open isOpen_Ioi hx [1]
  simp only [cds, dirDerivWithin_one, derivWithin_univ] at he
  rw [he, show (fun t => deriv (fun y => f y t) x) = k from funext (fun t => (h t).deriv)] at hd
  exact hd

lemma root_deriv {f : 𝓡 → 𝓡} {f'}
    (h : HasDerivAt f f' x) (hn : f x ≠ 0) :
    HasDerivAt (fun y => crpow (f y) (1 / 6))
      (crpow (f x) (1 / 6) * ((f x)⁻¹ * (1 / 6)) * f') x := by
  have e : (fixed 6 : 𝓡) = 6 := by exact_mod_cast (fixed_natCast (𝕜 := ℝ) 6)
  have q := (hasDerivAt_crpow hn (1 / 6)).comp x h
  rw [fixed_div, fixed_one, e] at q
  exact q

lemma D_deriv (x t) : HasDerivAt (fun y => D y t) 2 x := by
  have h := ((hasDerivAt_id' x).const_mul 2).const_add (t ^ 6)
  rw [mul_one] at h
  exact h

lemma F_deriv (hx : 0 < x) (t) : HasDerivAt (fun y => F y t) (F₁ x t) x := by
  have h := root_deriv (D_deriv x t) (Dpos hx _).ne'
  unfold F₁ F
  refine (h.const_mul _).congr_deriv ?_
  ring

lemma F₁_deriv (hx : 0 < x) (t) : HasDerivAt (fun y => F₁ y t) (F₂ x t) x := by
  have hn := (Dpos hx t).ne'
  refine (((F_deriv hx t).div (D_deriv x t) hn).div_const 3).congr_deriv ?_
  unfold F₂ F₁
  field_simp
  ring

lemma L_deriv (hx : 0 < x) : HasDerivAt L (L₁ x) x :=
  family_deriv reg_F hx _ (F_deriv hx)

lemma L₁_deriv (hx : 0 < x) : HasDerivAt L₁ (L₂ x) x :=
  family_deriv reg₁ hx _ (F₁_deriv hx)

-- Integration by parts.
def prim (x t : 𝓡) := -(t * F x t / D x t) / 6

lemma prim_ni (hx : 0 < x) : NearlyInternal (prim x) := by
  unfold prim
  have hF := reg_F.row hx
  have hD := reg_D.row hx
  exact (((NearlyInternalOn.id.mul hF).div hD (fun t _ => (Dpos hx t).ne')).neg).div
    (.const 6) (by norm_num)

lemma prim_deriv (hx : 0 < x) (t) :
    HasDerivAt (prim x) (3 * x * F₂ x t - (6 * x + 1) * F₁ x t + F x t) t := by
  have hi := hasDerivAt_id' t
  have hv : HasDerivAt (fun t => t ^ 6) (6 * t ^ 5) t := by
    have h := hi.pow 6
    norm_num at h
    exact h
  have hd : HasDerivAt (D x) _ t := hv.add_const (2 * x)
  have hn := (Dpos hx t).ne'
  have hv' : HasDerivAt (fun t => -(t ^ 6)) _ t := hv.neg
  have he := (hasDerivAt_cexp (ok t)).comp t hv'
  have hf : HasDerivAt (F x) _ t := (he.fun_mul hv).fun_mul (root_deriv hd hn)
  refine (((hi.mul hf).div hd hn).neg.div_const 6).congr_deriv ?_
  simp only [F₂, F₁, F, Function.comp_apply, Pi.mul_apply]
  field_simp
  unfold D
  ring

lemma ode (hx : 0 < x) : 3 * x * L₂ x - (6 * x + 1) * L₁ x + L x = 0 := by
  have hz : cexp (-(clogN ^ 6)) = 0 := by
    have h := neg_nonpos.mpr (v_nonneg clogN)
    rw [← Symbol.E_cexp (h.trans zero_le_two)]
    by_contra hne
    have hc := Symbol.not_too_late h hne
    rw [neg_neg] at hc
    exact hc.not_gt (pow_lt_pow_right₀ one_lt_clogN (by decide))
  let J := uIcc (0 : 𝓡) clogN
  have h₂ := ((reg₂.row hx).mono (subset_univ J)).hasCI
  have h₁ := ((reg₁.row hx).mono (subset_univ J)).hasCI
  have h₀ := ((reg_F.row hx).mono (subset_univ J)).hasCI
  refine ((h₂.smul (3 * x)).sub (h₁.smul (6 * x + 1)) |>.add h₀).eq.symm.trans ?_
  simp only [smul_eq_mul]
  rw [intervalIntegral_eq_sub ((prim_ni hx).mono (subset_univ J))
        (fun t _ => (prim_deriv hx t).hasDerivWithinAt)]
  simp [prim, F, hz]

lemma ode_L (hx : 0 < x) : HasDerivAt L ((1 - g x) * L x) x := by
  rw [g, sub_sub_cancel, div_mul_cancel₀ _ (nz hx)]
  exact L_deriv hx

lemma ode_g (hx : 0 < x) : HasDerivAt g ((g x) ^ 2 + g x / (3 * x) - 1) x := by
  refine ((hasDerivAt_const x 1).sub ((L₁_deriv hx).div (L_deriv hx) (nz hx))).congr_deriv ?_
  rw [g]
  have h := nz hx
  field_simp
  linear_combination - L x * ode hx

lemma reg_g : RegularOn g (Ioi 0) :=
  (RegularOn.const _).sub (reg_L₁.div reg_L (fun _ hx => nz hx))

lemma jet_rel (hx : 0 < x) : JetBound (box x) L x ‖L x‖ :=
  (jet_L hx).mono (norm_L hx).ge

end Bessel

/-! ## Propagators -/

namespace Symbols
open Symbol

variable {r v d k : 𝓡}

lemma K_emissionTimescale : frame.freq < ‖emissionTimescale‖ := by tfast

lemma gap_emissionTimescale : ‖gap‖ ≤ ‖emissionTimescale‖ := by tfast

lemma cut_jet {c : 𝓡} (hc : 0 < c) (hb : ‖gap‖ ≤ ‖c‖) (r k) :
    JetBound (dirs k) (fun u => ccut c u.2) (r, k) 1 := by
  apply JetBound.comp _ (jet_snd r k)
  apply (cjet_ccut hc _).mono_set
  intro v hv
  exact le_trans hv (max_le_max le_rfl hb)

lemma toBand {f : 𝓡 → 𝓡 → 𝓒} {A}
    (h : ∀ k, JetBound (dirs k) (fun u => f u.1 u.2) (r, k) A) :
    FourierTransform.Band (f r) ‖gap‖⁻¹ := by
  refine ⟨A, fun k => (h k).right fun v hv => ⟨norm_zero.trans_le zero_le_one, ?_⟩⟩
  change ‖v‖ * _ ≤ 1 at hv
  rw [← div_eq_mul_inv, div_le_one ngap_pos] at hv
  exact hv.trans (le_max_right ..)

lemma shrink (k : 𝓡) :
    testBall frame.width ×ˢ testBall ‖k‖ ⊆ dirs k :=
  fun u h => ⟨h.1, show ‖u.2‖ ≤ _ from le_trans h.2 (le_max_left ..)⟩

variable (m : Mode)

def a (r k) := m.P r k * Bessel.g (m.x r k)

lemma jet_a (hr : r ∈ logs) (k) :
    JetBound (dirs k) (fun u => a m u.1 u.2) (r, k) (m.load r k) :=
  ((m.jet_P hr k).mul ((Bessel.jet_g (m.x_pos hr k)).comp_ball
    (x := (r, k)) (f := fun u : Space => m.x u.1 u.2) (m.jet_x hr k))).mono (by rw [mul_one, m.nP])

lemma der_a (hr : r ∈ logs) (k) :
    HasDerivAt (fun r => a m r k)
      (m.P r k ^ 2 - a m r k ^ 2 - a m r k) r := by
  unfold a
  have h := (m.der_P hr k).mul
    ((Bessel.ode_g (m.x_pos hr k)).comp r (m.der_x hr k))
  refine HasDerivAt.congr_deriv h ?_
  simp only [Function.comp_apply]
  ring

def q (r k : 𝓡) : 𝓒 := ((ccut Dawn k * a m r k : 𝓡) : 𝓒)

lemma jet_q (hr : r ∈ logs) (k) :
    JetBound (dirs k) (fun u => q m u.1 u.2) (r, k) (m.load r k) :=
  (((cut_jet (cpowN_pos _) (gap_emissionTimescale.trans norm_emissionTimescale_lt_Dawn.le) _ _).mul
    (jet_a m hr k)).mono (one_mul _).le).ofReal

lemma q_short (r) : Short (q m r) ‖Dawn‖ :=
  fun k hk => by rw [q, short_ccut (cpowN_pos _) hk, zero_mul, map_zero]

lemma q_family : TestOn (q m) logs where
  reg := ((regular_ccut _ |>.after RegularOn.id.snd).mul
    (m.reg_P.mul (Bessel.reg_g.comp m.reg_x (fun _ hu => m.x_pos hu.1 _)))).ofReal
  exists_short := ⟨_, fun r _ => q_short m r⟩
  exists_band := by
    refine ⟨_, fun r hr => toBand (A := m.load r Dawn) (fun k => ?_)⟩
    rcases le_or_gt ‖k‖ ‖Dawn‖ with h | h
    · exact (jet_q m hr k).mono
        (mul_le_mul_of_nonneg_left (max_le_max (pow_le_pow_left₀ (norm_nonneg _) h _) le_rfl)
          (norm_nonneg _))
    apply ((JetBound.const 0).mono (norm_zero.trans_le (m.load_pos hr Dawn).le)).congr
    filter_upwards [(continuous_snd.norm.continuousAt (x := (r, k))).eventually
      (lt_mem_nhds h)] with u hu using q_short m _ hu

lemma q_eq (r) (hk : ‖k‖ ≤ ‖emissionTimescale‖) : q m r k = a m r k := by
  rw [q, ccut_eq_one_of_lt (cpowN_pos _) (hk.trans_lt norm_emissionTimescale_lt_Dawn), one_mul]

lemma riccati (hr : r ∈ logs) (hk : ‖k‖ ≤ frame.freq) :
    dirDerivWithin univ 1 (fun v => q m v k) r + q m r k + q m r k ^ 2 =
      (m.R r : 𝓒) ^ 2 * (((k : 𝓒) ^ m.n) ^ 2 + (gap : 𝓒) ^ 2) := by
  simp only [q_eq m _ (hk.trans K_emissionTimescale.le)]
  rw [dirDerivWithin_one, derivWithin_univ,
    (cOfReal_hasDerivAt (der_a m hr k)).deriv, map_sub, map_sub,
    map_pow _ (a m r k), sub_add_cancel, sub_add_cancel, Mode.P, mul_pow, m.p_sq,
    map_mul, map_add]
  simp only [map_pow]

/-! ## Propagation ratio -/

def H (r v k : 𝓡) :=
  E (m.x v k - m.x r k) * (Bessel.L (m.x r k) / Bessel.L (m.x v k))

lemma H_same (hr : r ∈ logs) (k) : H m r r k = 1 := by
  rw [H, sub_self, E_cexp zero_le_two, cexp_zero, one_mul,
    div_self (Bessel.nz (m.x_pos hr k))]

lemma H_gate (h : H m r v k ≠ 0) : ‖m.x v k - m.x r k‖ ≤ 1 := by
  refine le_of_not_gt fun g => h ?_
  rw [H, norm_le_zero_iff.mp (jet_E_large g).norm, zero_mul]

lemma H_neg (r v k) : H m r v (-k) = H m r v k := by
  simp only [H, Mode.x, Mode.coeff, m.p_neg]

lemma ratio_jet {X Y : Space → 𝓡} {S : Set Space} {u}
    (hX : 0 < X u) (hY : 0 < Y u)
    (jx : JetBound S X u ‖X u‖) (jy : JetBound S Y u ‖Y u‖)
    (jd : JetBound S (fun u => Y u - X u) u ‖Y u - X u‖) :
    JetBound S (fun u => E (Y u - X u) * (Bessel.L (X u) / Bessel.L (Y u))) u 1 := by
  have j := ((Bessel.jet_rel hX).comp_ball jx).div ((Bessel.jet_rel hY).comp_ball jy)
    (Bessel.nz hY) le_rfl
  have je := jd.mono (le_max_right 1 _)
  rcases le_or_gt ‖Y u - X u‖ 1 with h | h
  · refine (((jet_E_small h).comp_ball (x := u) (f := fun u => Y u - X u) je).mul j).mono ?_
    rw [one_mul, ← Bessel.comparable hY hX h, div_self (norm_ne_zero_iff.mpr (Bessel.nz hY))]
  exact (((jet_E_large h).comp_ball (x := u) (f := fun u => Y u - X u) je).mul j).mono
    (by rw [zero_mul]; exact zero_le_one)

lemma lag_jet {f : Space → 𝓡} {A}
    (h : JetBound (dirs k) f (r - d, k) A) :
    JetBound (dirs k) (fun u => f (u.1 - d, u.2)) (r, k) A := by
  apply JetBound.comp (x := (r, k)) (f := fun u : Space => (u.1 - d, u.2)) h
  exact jet_lag r d k

lemma H_swap (hr : r ∈ logs) (hd : d ∈ logs) (k) :
    JetBound (dirs k) (fun u => H m (u.1 - d) u.1 u.2) (r, k) 1 := by
  unfold H
  apply ratio_jet
  · exact m.x_pos (sub_logs hr hd) k
  · exact m.x_pos hr k
  · exact lag_jet (m.jet_x (sub_logs hr hd) k)
  · exact m.jet_x hr k
  · exact m.jet_diff hr hd k

lemma H_forward (hr : r ∈ logs) (hd : d ∈ logs) (k) :
    JetBound (dirs k) (fun u => H m u.1 (u.1 - d) u.2) (r, k) 1 := by
  unfold H
  apply ratio_jet
  · exact m.x_pos hr k
  · exact m.x_pos (sub_logs hr hd) k
  · exact m.jet_x hr k
  · exact lag_jet (m.jet_x (sub_logs hr hd) k)
  · rw [norm_sub_rev]
    simpa only [neg_sub] using! (m.jet_diff hr hd k).neg

lemma H_left (hr : r ∈ logs) (h : m.x v k - m.x r k < 2) :
    HasDerivAt (fun r => H m r v k) (a m r k * H m r v k) r := by
  have hl := (Bessel.ode_L (m.x_pos hr k)).comp r (m.der_x hr k)
  have he := (deriv_E h).comp r ((m.der_x hr k).const_sub (m.x v k))
  refine HasDerivAt.congr_deriv (he.mul (hl.div_const (Bessel.L (m.x v k)))) ?_
  simp only [Function.comp_apply, a, H]
  ring

lemma H_right (hv : v ∈ logs) (h : m.x v k - m.x r k < 2) :
    HasDerivAt (fun v => H m r v k) (-a m v k * H m r v k) v := by
  have hl := (Bessel.ode_L (m.x_pos hv k)).comp v (m.der_x hv k)
  have he := (deriv_E h).comp v ((m.der_x hv k).sub_const (m.x r k))
  have hn := Bessel.nz (m.x_pos hv k)
  refine HasDerivAt.congr_deriv (he.mul ((hasDerivAt_const v (Bessel.L (m.x r k))).div hl hn)) ?_
  simp only [Function.comp_apply, a, H]
  field_simp
  ring

/-! ## Regularity on lag domains -/

abbrev Env := (logs ×ˢ logs) ×ˢ (univ : Set 𝓡)
abbrev Pt := Space × 𝓡
def out (x : Pt) := x.1.1
def src (x : Pt) := x.1.1 - x.1.2

structure Nice (t : Pt → 𝓡) : Prop where
  reg : RegularOn t Env
  mem : MapsTo t Env logs

lemma out_nice : Nice out :=
  ⟨RegularOn.id.fst.fst, fun _ h => h.1.1⟩

lemma src_nice : Nice src :=
  ⟨RegularOn.id.fst.fst.sub RegularOn.id.fst.snd, fun _ h => sub_logs h.1.1 h.1.2⟩

lemma Nice.lift {t} (ht : Nice t) {f : Space → 𝓡} (hf : RegularOn f (logs ×ˢ univ)) :
    RegularOn (fun x => f (t x, x.2)) Env :=
  hf.comp (ht.reg.prod RegularOn.id.snd) (fun _ h => ⟨ht.mem h, trivial⟩)

lemma H_reg {t u} (ht : Nice t) (hu : Nice u) :
    RegularOn (fun x => H m (t x) (u x) x.2) Env :=
  (regular_E.after ((hu.lift m.reg_x).sub (ht.lift m.reg_x))).mul
    ((Bessel.reg_L.comp (ht.lift m.reg_x) (fun _ h => m.x_pos (ht.mem h) _)).div
      (Bessel.reg_L.comp (hu.lift m.reg_x) (fun _ h => m.x_pos (hu.mem h) _))
      (fun _ h => Bessel.nz (m.x_pos (hu.mem h) _)))

lemma cut_reg : RegularOn (fun x : Pt => ccut emissionTimescale x.2) Env :=
  (regular_ccut _).after RegularOn.id.snd

/-! ## Stable branch -/

def st : Side → 𝓡 → 𝓡 → 𝓡 → 𝓒
  | .past, r, d, k => (ccut emissionTimescale k * (s r / s (r - d)) * H m (r - d) r k : 𝓡)
  | .future, _, _, _ => 0

lemma st_short (b r d) : Short (st m b r d) ‖emissionTimescale‖ := by
  intro k hk
  cases b
  · rw [st, short_ccut (cpowN_pos _) hk, zero_mul, zero_mul, map_zero]
  · rfl

lemma st_jet (hr : r ∈ logs) (hd : d ∈ logs) (k) :
    JetBound (dirs k) (fun u => st m .past u.1 d u.2) (r, k) (‖s r‖ / ‖s (r - d)‖) := by
  have hv := sub_logs hr hd
  have js (x : 𝓡) (hx : x ∈ logs) :
      JetBound (dirs k) (fun u => s u.1) (x, k) ‖s x‖ :=
    (jet_s hx).comp (jet_fst _ _)
  have j := (js _ hr).div (lag_jet (js _ hv)) (s_pos hv).ne' le_rfl
  exact ((((cut_jet (cpowN_pos _) gap_emissionTimescale _ _).mul j).mul
    (H_swap m hr hd k)).mono (by rw [mul_one, one_mul])).ofReal

lemma st_family (b) : TestOn (fun x => st m b x.1 x.2) (logs ×ˢ logs) where
  reg := by
    cases b
    · exact ((cut_reg.mul ((reg_s.comp out_nice.reg out_nice.mem).div
        (reg_s.comp src_nice.reg src_nice.mem)
        (fun _ h => (s_pos (src_nice.mem h)).ne'))).mul
        (H_reg m src_nice out_nice)).ofReal
    · exact RegularOn.const _
  exists_short := ⟨_, fun _ _ => st_short m _ _ _⟩
  exists_band := by
    refine ⟨‖gap‖⁻¹, ?_⟩
    rintro ⟨r, d⟩ ⟨hr, hd⟩
    cases b
    · exact toBand (f := fun r => st m .past r d) (st_jet m hr hd)
    · exact ⟨_, fun _ => JetBound.const 0⟩

lemma st_eq {d : 𝓡} (hr : r ∈ logs) (hd : d ∈ frame.interval .past) :
    ‖s r‖ ≤ ‖s (r - d)‖ :=
  AsymptoticField.norm_mono (s_pos hr).le
    (s_anti (sub_logs hr (lag_logs hd)) (sub_le_self _ (past hd)))

def stable : Kernel m where
  sym := st m
  family := st_family m
  jet b r d hr hd k := by
    cases b
    · exact ((st_jet m hr (lag_logs hd) k).mono
        (div_le_one_of_le₀ (st_eq hr hd) (norm_nonneg _))).mono_set (shrink _)
    · exact (JetBound.const (0 : 𝓒)).mono (norm_zero.trans_le zero_le_one)
  jump := by
    intro r hr k hk
    change st m .past r 0 k + st m .future r 0 k = _
    rw [st, st, add_zero, sub_zero, H_same m hr, div_self (s_pos hr).ne', mul_one, mul_one,
      ccut_eq_one_of_lt (cpowN_pos _) (hk.trans_lt K_emissionTimescale), map_one]
  star_sym b r d k := by cases b <;> simp [st, ccut_neg, H_neg]
  gate := by
    intro r d k b hr hd hn
    refine (m.gate hr (lag_logs hd) k).trans ?_
    cases b
    · apply H_gate m
      exact fun h => hn (by rw [st, h, mul_zero, map_zero])
    · exact (hn rfl).elim
  advance := by
    intro r d b hr hd hn
    cases b
    · exact st_eq hr hd
    · exact (hn rfl).elim

lemma stable_ode {b} (hr : r ∈ logs) (hd : d ∈ frame.interval b) (k) :
    (stable m).dsym b r d k =
      -(st m b r d k + q m r k * st m b r d k) := by
  unfold Duhamel.dsym
  apply HasDerivAt.deriv
  change HasDerivAt (fun u => st m b u (u - (r - d)) k) _ r
  rcases le_or_gt ‖k‖ ‖emissionTimescale‖ with hk | hk
  swap
  · simp only [st_short m b _ _ hk, mul_zero, add_zero, neg_zero]
    exact hasDerivAt_const _ _
  rw [q_eq m _ hk]
  cases b
  case future =>
    simp only [st, mul_zero, add_zero, neg_zero]
    exact hasDerivAt_const _ _
  simp only [st, sub_sub_cancel, ← map_mul, ← map_add, ← map_neg]
  apply cOfReal_hasDerivAt
  have h := (m.x_inc (sub_logs hr (lag_logs hd)) hr (sub_le_self _ (past hd)) k).1
  refine HasDerivAt.congr_deriv
    ((((der_s hr).div_const (s (r - d))).const_mul (ccut emissionTimescale k)).mul
    (H_right m hr ((sub_nonpos.mpr (sub_nonneg.mp h)).trans_lt zero_lt_two))) ?_
  ring

/-! ## Unstable branch -/

def un (b : Side) (r d k : 𝓡) : 𝓒 :=
  (ccut emissionTimescale k * branch b (2 * m.P (r - d) k) * H m r (r - d) k : 𝓡)

lemma un_short (b r d) : Short (un m b r d) ‖emissionTimescale‖ :=
  fun _ hk => by rw [un, short_ccut (cpowN_pos _) hk, zero_mul, zero_mul, map_zero]

lemma un_jet (b) (hr : r ∈ logs) (hd : d ∈ logs) (k) :
    JetBound (dirs k) (fun u => un m b u.1 d u.2) (r, k) 1 := by
  have jp : JetBound (dirs k) (fun u => branch b (2 * m.P (u.1 - d) u.2)) (r, k) 1 := by
    apply JetBound.comp_ball (jet_branch b _)
    exact ((JetBound.const _).rel_mul (lag_jet (m.jet_P (sub_logs hr hd) k))).mono
      (le_max_right ..)
  exact ((((cut_jet (cpowN_pos _) gap_emissionTimescale _ _).mul jp).mul
    (H_forward m hr hd k)).mono (by rw [mul_one, mul_one])).ofReal

lemma un_family (b) : TestOn (fun x => un m b x.1 x.2) (logs ×ˢ logs) where
  reg :=
    ((cut_reg.mul ((regular_branch _).after
      ((RegularOn.const _).mul (src_nice.lift m.reg_P)))).mul
        (H_reg m out_nice src_nice)).ofReal
  exists_short := ⟨_, fun _ _ => un_short m _ _ _⟩
  exists_band :=
    ⟨‖gap‖⁻¹, fun x hx =>
      toBand (f := fun r => un m b r x.2) (un_jet m b hx.1 hx.2)⟩

lemma un_low (h : m.load (r - d) k < 1) : un m .future r d k = 0 := by
  have hp : 2 * m.P (r - d) k ≤ 1 := by
    refine (col_lt zero_le_one ?_).le
    rwa [norm_one, norm_mul, norm_ofNat_col, one_mul, m.nP]
  rw [un, branch, far_zero hp, mul_zero, zero_mul, map_zero]

lemma un_gate {b} (hr : r ∈ logs) (hd : d ∈ logs) (h : un m b r d k ≠ 0) :
    ‖d‖ * m.load r k ≤ 1 := by
  refine (m.gate hr hd k).trans ?_
  rw [norm_sub_rev]
  exact H_gate m (fun hc => h (by rw [un, hc, mul_zero, map_zero]))

def unstable : Kernel m where
  sym := un m
  family := un_family m
  jet b r d hr hd k := (un_jet m b hr (lag_logs hd) k).mono_set (shrink _)
  jump := by
    intro r hr k hk
    change un m .past r 0 k + un m .future r 0 k = _
    rw [un, un, sub_zero, H_same m hr, branch, branch, mul_one, mul_one,
      ccut_eq_one_of_lt (cpowN_pos _) (hk.trans_lt K_emissionTimescale), one_mul, one_mul,
      ← map_add, near, sub_add_cancel, map_one]
  star_sym b r d k := by simp [un, H_neg, ccut_neg, Mode.P, m.p_neg]
  gate := by
    intro _ _ _ _ hr hd
    exact un_gate m hr (lag_logs hd)
  advance := by
    intro r d b hr hd h
    cases b
    · exact st_eq hr hd
    by_contra! hc
    apply h
    funext k
    change un m .future r d k = 0
    by_contra hn
    have hv := sub_logs hr (lag_logs hd)
    have hlag := norm_lag_one hr hv hc
    rw [sub_sub_cancel] at hlag
    have hg := un_gate m hr (lag_logs hd) hn
    rw [hlag, one_mul] at hg
    apply hn
    apply un_low
    exact (mul_lt_mul_of_pos_right (m.nR_lt hv hr hc)
      (ngap_pos.trans_le (le_max_right ..))).trans_le hg

lemma unstable_ode {b} (hr : r ∈ logs) (hd : d ∈ frame.interval b) (k) :
    (unstable m).dsym b r d k =
      q m r k * un m b r d k := by
  unfold Duhamel.dsym
  apply HasDerivAt.deriv
  change HasDerivAt (fun u => un m b u (u - (r - d)) k) _ r
  rcases le_or_gt ‖k‖ ‖emissionTimescale‖ with hk | hk
  swap
  · simp only [un_short m b _ _ hk, mul_zero]
    exact hasDerivAt_const _ _
  rw [q_eq m _ hk]
  simp only [un, sub_sub_cancel, ← map_mul]
  apply cOfReal_hasDerivAt
  by_cases hp : branch b (2 * m.P (r - d) k) = 0
  · simp only [hp, mul_zero, zero_mul]; exact hasDerivAt_const _ _
  have hv := sub_logs hr (lag_logs hd)
  have hh : m.x (r - d) k - m.x r k < 2 := by
    cases b
    · refine (m.x_inc hv hr (sub_le_self _ (past hd)) k).2.trans_lt ?_
      have : 2 * m.P (r - d) k < 2 := lt_of_not_ge fun hc => hp (near_zero hc)
      linarith only [this]
    · have := (m.x_inc hr hv (by linarith only [future hd]) k).1
      exact (sub_nonpos.mpr (sub_nonneg.mp this)).trans_lt zero_lt_two
  refine HasDerivAt.congr_deriv
    ((H_left m hr hh).const_mul (ccut emissionTimescale k * branch b _)) ?_
  ring

public def pair : Pair m where
  st := stable m
  un := unstable m
  q := q m
  family := q_family m
  qjet hr k := (jet_q m hr k).right fun v h =>
    ⟨norm_zero.trans_le zero_le_one, show ‖v‖ ≤ _ from le_trans h (le_max_left ..)⟩
  riccati := riccati m
  stable := stable_ode m
  unstable := unstable_ode m
  retarded _ _ := rfl
  causal_low _ _ := un_low m

end Symbols

end HarmonicTransfer.Wall.Heat.Pre

end

end OAI.MathematicalPhysics.NavierStokes
