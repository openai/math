module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Estimates for the long reversal scales

Here we check timing, global and joint amplitude/frequency bounds,
and the slow drift properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.Clock

set_option autoImplicit false

section

open Ultra Filter
open scoped TimePrice ContDiff

noncomputable section

variable [Request] [Design]

lemma tiny [Scene] : Ev (100 * d ≤ Real.log 2) := by
  price [Real.log_pos (show (1 : ℝ) < 2 from one_lt_two)]

section General

variable [Scene] [sparse : Sparse] [Pace] [paceOK : PaceOK]
include sparse paceOK

lemma speed : Ev (M ^ (1.0001 : ℝ) ≤ sigma ∧ sigma ≤ M ^ (0.9999 : ℝ)) := by
  obtain ⟨q, hq⟩ := PaceOK.speed
  price [hq]

lemma positive : Ev (0 < sigma) :=
  speed.mono fun h => (Real.rpow_pos_of_pos M_pos _).trans_le h.1

omit [Pace] paceOK in
lemma log_bound : Ev (1 ≤ -Real.log m ∧ -Real.log m ≤ d ^ (-0.001 : ℝ)) := by
  have h : Ev (-Real.log m = (S 800 : ℝ) * (-Real.log d)) := by
    apply Ev.of_forall
    intro
    rw [m, Real.log_rpow d_pos, mul_neg]
  have h' : Ev (1 ≤ (S 800 : ℝ) * (-Real.log d) ∧
      (S 800 : ℝ) * (-Real.log d) ≤ d ^ (-0.001 : ℝ)) := by price []
  exact (h.and h').mono fun t => t.1.symm ▸ t.2

lemma duration : Ev (M ^ (-0.999 : ℝ) ≤ fullT ∧ fullT ≤ M ^ (-1.001 : ℝ)) := by
  unfold fullT
  price [speed, log_bound]

lemma full_ok : Ev (10 * L ≤ fullT) := by price [duration]

lemma room_all : Ev (∀ [Horizon], TimeOK → Room) := by
  have hy : Ev (fullT + 7 * L < Yperiod / 4) := by price [duration, Yperiod_bounds]
  filter_upwards [hy] with i hi _ ht
  exact ⟨(mul_pos (by norm_num) L_pos).trans_le ht.1,
    (add_le_add_left ht.2 _).trans_lt hi⟩

lemma room [Span] [GoodSpan] : Ev Room :=
  (room_all.and GoodSpan.timeOK).mono fun h => h.1 h.2

end General

/-! ### Slow time excursion -/

lemma line_bound [Moment] [Tempo] [Horizon]
    (hs : 0 < sigma) (hs' : 7 * (sigma * L) ≤ d) (ht : 0 < tT) (t : ℝ) :
    -d ≤ slowLine t ∧ slowLine t ≤ sigma * tT + d := by
  have hb : 0 < sigma * tT + d := add_pos (mul_pos hs ht) d_pos
  by_cases hor : t ≤ -(5 * L) ∨ tT + 7 * L ≤ t
  · rw [slowLine_zero hor]
    exact ⟨neg_nonpos.mpr d_pos.le, hb.le⟩
  push Not at hor
  have hl : -d ≤ sigma * t := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hor.1.le hs.le)
    linarith only [hs', d_pos]
  have hr : sigma * t ≤ sigma * tT + d := by
    apply le_trans (mul_le_mul_of_nonneg_left hor.2.le hs.le)
    linarith only [hs']
  unfold slowLine
  rw [mul_assoc (sigma * t)]
  constructor
  · exact (ge_of_eq (mul_one _)).trans <|
      (mul_le_mul_of_nonpos_left
        ((mul_le_of_le_one_left (Ramp.step_nonneg _) (Ramp.step_le_one _)).trans (Ramp.step_le_one _))
        (neg_nonpos.mpr d_pos.le)).trans
        (mul_le_mul_of_nonneg_right hl (mul_nonneg (Ramp.step_nonneg _) (Ramp.step_nonneg _)))
  · exact (mul_le_mul_of_nonneg_right hr (mul_nonneg (Ramp.step_nonneg _) (Ramp.step_nonneg _))).trans
      (mul_le_of_le_one_right hb.le
        ((mul_le_of_le_one_left (Ramp.step_nonneg _) (Ramp.step_le_one _)).trans (Ramp.step_le_one _)))

section Values

variable [Scene] [sparse : Sparse] [Pace] [paceOK : PaceOK]
include sparse paceOK

lemma full_exact : Ev (sigma * fullT = (1 - gam) * (-Real.log m)) :=
  positive.mono fun h => mul_div_cancel₀ _ h.ne'

variable [Span] [good : GoodSpan]
include good

lemma end_bound : Ev (0 ≤ sigma * tT ∧ sigma * tT ≤ (1 - gam) * (-Real.log m)) := by
  filter_upwards [room, GoodSpan.timeOK, positive, full_exact] with i hr ht hs he
  exact ⟨(mul_pos hs hr.1).le, (mul_le_mul_of_nonneg_left ht.2 hs.le).trans he.le⟩

variable (t : Hy ℝ)

lemma slow_bound : Ev (-d ≤ slow t ∧ slow t ≤ sigma * tT + d) := by
  have h : Ev (7 * (sigma * L) ≤ d) := by price [speed]
  filter_upwards [positive, h, room] with i hs hs' hr
  exact line_bound hs hs' hr.1 _

lemma g_bound : Ev (0.89 * slow t - d ≤ g * slow t ∧ g * slow t ≤ 0.954 * slow t + d) := by
  filter_upwards [slow_bound t, PaceOK.rate] with i h hg
  have hx : 0 ≤ slow t + d := by linarith only [h.1]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hg.1.le hx,
      mul_le_mul_of_nonneg_right hg.2.le d_pos.le, d_pos]
  · linarith only [mul_le_mul_of_nonneg_right hg.2.le hx,
      mul_le_mul_of_nonneg_right hg.1.le d_pos.le, d_pos]

lemma P_bound : Ev (m ^ (-gam) ≤ P t ∧ P t ≤ 2 * N ^ b / m) := by
  unfold P
  price [slow_bound t, end_bound, tiny]

lemma mu_bound : Ev (m / 2 ≤ mu t ∧ mu t ≤ m ^ (0.046 : ℝ)) := by
  unfold mu
  price [slow_bound t, g_bound t, end_bound, tiny]

lemma mu_P_bound : Ev (mu t * P t ≤ 2 * N ^ b) := by
  unfold mu P
  price [slow_bound t, g_bound t, end_bound, tiny]

lemma mu_cool (ht : Ev (P t ≤ N ^ (-0.001 : ℝ) / m)) :
    Ev (mu t * P t ≤ N ^ (-0.00001 : ℝ)) := by
  unfold P at ht
  unfold mu P
  price [ht, slow_bound t, g_bound t, end_bound, tiny]

/-! ### The amplitude

Off the terminal transition this is just `mu`.
Where the transition matters, we are at low frequency:
we can afford the classical cap and still have
a strong, even joint, bound.
-/

lemma amp_lower : Ev (mu t ≤ amp t) := by
  have h : Ev (1 ≤ P t) := by price [P_bound t]
  exact h.mono fun ht =>
    le_min ((le_inv_comm₀ (mu_pos _) (W_pos _)).mpr (W_le _))
      (le_mul_of_one_le_right (mu_pos _).le (one_le_pow₀ ht))

lemma main (ht : Ev (W t * mu t = 1)) : Ev (amp t = mu t) := by
  filter_upwards [amp_lower t, ht] with i hl he
  exact le_antisymm ((min_le_left _ _).trans_eq (inv_eq_of_mul_eq_one_right he)) hl

lemma low (ht : Ev (W t * mu t ≠ 1)) :
    Ev (P t ≤ 2 * N ^ b * m ^ (-gam)) := by
  filter_upwards [positive, room, ht] with i hs hr hx
  have hh : ¬ (foldTime t ≤ tT ∨ tT + 5 * L ≤ foldTime t) := by
    intro h
    apply hx
    rw [W, dropOff, dropLine_zero h, neg_zero, Real.exp_zero, mul_one,
      inv_mul_cancel₀ (mu_pos _).ne']
  push Not at hh
  have h : sigma * tT ≤ slow t := by
    rw [slow, slowLine_eq (by linarith only [L_pos, hr.1, hh.1])
      (by linarith only [L_pos, hh.2])]
    exact mul_le_mul_of_nonneg_left hh.1.le hs.le
  rw [P, mul_assoc (2 : ℝ), mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((Real.exp_le_one_iff.mpr (sub_nonpos.mpr h)).trans one_le_two)
    (mul_nonneg (Real.rpow_pos_of_pos N_pos _).le (Real.rpow_pos_of_pos m_pos _).le)

lemma late (ht : Ev (W t * mu t ≠ 1)) :
    Ev (amp t ≤ m ^ (0.045 : ℝ) ∧ amp t * P t ≤ N ^ (-0.00001 : ℝ)) := by
  have hc : Ev (amp t ≤ mu t * P t ^ (D + 500)) := by
    apply Ev.of_forall
    intro
    exact min_le_right _ _
  price [hc, mu_bound t, low t ht]

lemma both :
    Ev (amp t ≤ m ^ (0.045 : ℝ) ∧ amp t * P t ≤ 2 * N ^ b) := by
  by_cases ht : Ev (W t * mu t = 1)
  · have h : Ev (m ^ (0.046 : ℝ) ≤ m ^ (0.045 : ℝ)) := by price []
    filter_upwards [main t ht, mu_bound t, mu_P_bound t, h] with i he hb hj hc
    rw [he]
    exact ⟨hb.2.trans hc, hj⟩
  · have h : Ev (N ^ (-0.00001 : ℝ) ≤ 2 * N ^ b) := by price []
    exact ((late t (ev_not.mpr ht)).and h).mono fun g => ⟨g.1.1, g.1.2.trans g.2⟩

lemma cool (ht : Ev (P t ≤ N ^ (-0.001 : ℝ) / m)) :
    Ev (amp t * P t ≤ N ^ (-0.00001 : ℝ)) := by
  by_cases hx : Ev (W t * mu t = 1)
  · filter_upwards [main t hx, mu_cool t ht] with i he hb
    rwa [he]
  exact (late t (ev_not.mpr hx)).mono fun h => h.2

lemma hot (ht : Ev (N ^ (-10 * eps) ≤ P t * amp t)) :
    Ev (N ^ (-0.001 : ℝ) / m ≤ P t ∧ W t * mu t = 1) := by
  have hgap : Ev (N ^ (-0.00001 : ℝ) < N ^ (-10 * eps)) := by price []
  have hn : ¬ Ev (amp t * P t ≤ N ^ (-0.00001 : ℝ)) := by
    rw [← ev_not]
    filter_upwards [hgap, ht] with i hg hi
    rw [mul_comm]
    exact not_le.mpr (hg.trans_le hi)
  have h₁ : Ev (¬ P t ≤ N ^ (-0.001 : ℝ) / m) := ev_not.mpr (mt (cool t) hn)
  have h₂ : Ev (W t * mu t = 1) := by
    by_contra h
    exact hn ((late t (ev_not.mpr h)).mono fun g => g.2)
  exact (h₁.mono fun h => le_of_not_ge h).and h₂

lemma cool_full (hf : Ev (tT = fullT))
    (ht : Ev (P t * amp t ≤ N ^ (-10 * eps))) :
    Ev (W t * m ≤ N ^ (-50 * eps)) := by
  have hc : Ev (P t * mu t ≤ N ^ (-10 * eps)) :=
    (ht.and (amp_lower t)).mono fun h =>
      le_trans (mul_le_mul_of_nonneg_left h.2 (P_pos _).le) h.1
  have he : Ev (sigma * tT = (1 - gam) * (-Real.log m)) := by
    filter_upwards [hf, full_exact] with i hi hj
    rwa [hi]
  have hg : Ev ((mu t)⁻¹ * m ≤ N ^ (-50 * eps)) := by
    unfold mu P at hc
    unfold mu
    price [he, hc, g_bound t, tiny]
  exact hg.mono fun h => le_trans (mul_le_mul_of_nonneg_right (W_le _) m_pos.le) h

omit good in
lemma short :
    Ev (tT = 10 * L → ∀ t : ℝ, m / 2 ≤ mu t ∧ mu t ≤ 2 * m ∧
      P t ≤ 2 * N ^ b * m ^ (-gam)) := by
  refine ev_imp.mpr fun ht => ev_forall.mpr fun t => ?_
  have : GoodSpan := ⟨by
    filter_upwards [ht, full_ok] with i hi hj
    rw [TimeOK, hi]
    exact ⟨le_rfl, hj⟩⟩
  have h : Ev (sigma * tT ≤ d) := by price [speed, ht]
  unfold mu P
  price [slow_bound t, g_bound t, h, tiny]

omit good in
lemma full_P :
    Ev (tT = fullT → ∀ t, P t = N ^ b * m⁻¹ * Real.exp (-slow t)) := by
  filter_upwards [full_exact] with i hi ht t
  rw [P, ht, hi, sub_eq_add_neg, Real.exp_add, Real.rpow_def_of_pos m_pos]
  rw [← mul_assoc, mul_assoc (N ^ b), ← Real.exp_add]
  rw [show Real.log m * -gam + (1 - gam) * -Real.log m = -Real.log m by ring,
    Real.exp_neg, Real.exp_log m_pos]

lemma suppress (ht : Ev (tT + L ≤ t ∧ t ≤ tT + 3 * L)) (C : ℝ) :
    Ev (W t ≤ m ^ C) := by
  have hd : Ev (dropOff t = d⁻¹) := by
    filter_upwards [ht, room] with i hi hr
    have hu : t ∈ hearth := ⟨by linarith only [hi.1, hr.1, L_pos], hi.2⟩
    rw [hr.drop_eq hu, Ramp.step_one ((le_div_iff₀ L_pos).mpr (by linarith only [hi.1])), mul_one]
  have he : Ev ((-Real.log m) * (C + 2) ≤ dropOff t) := by price [hd, log_bound]
  unfold W
  price [he, mu_bound t]

end Values

/-! ### Slow functions of time

It's useful to look at jets on scale `L`. The logarithms of
the weights have these jets of size `d⁻¹`, even with
the terminal suppression and across the periodic extension.
This gives both the slow drift and derivative estimates.
-/

open scoped Topology

section Fold
variable [Moment]

def Supported (f : ℝ → ℝ) : Prop :=
  ∀ t, t ≤ -(Yperiod / 4) ∨ Yperiod / 4 ≤ t → f t = 0

/-- Locally a translate of the function on the line. -/
lemma germ {f : ℝ → ℝ} (hf : Supported f) (t : ℝ) :
    ∀ᶠ y in 𝓝 (0 : ℝ), f (foldTime (t + y)) = f (foldTime t + y) := by
  have h : ∀ᶠ y in 𝓝 (0 : ℝ), |foldTime t + y| < 3 * Yperiod / 4 := by
    refine (continuousAt_const.add continuousAt_id).abs.eventually_lt continuousAt_const ?_
    change |foldTime t + 0| < 3 * Yperiod / 4
    rw [add_zero]
    exact (foldTime_bound t).trans_lt (by linarith only [Yperiod_pos])
  filter_upwards [h] with y hy
  rw [← fold_support f hf _ hy]
  unfold foldTime
  rw [← self_sub_toIcoDiv_zsmul Yperiod_pos (-(Yperiod / 2)) t,
    sub_add_eq_add_sub, toIcoMod_sub_zsmul]

lemma fold_cd {f : ℝ → ℝ} (hf : Supported f) (hc : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t => f (foldTime t)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have g : ContDiff ℝ ∞ (fun y => f (foldTime t + (y - t))) :=
    hc.comp (contDiff_const.add (contDiff_id.sub contDiff_const))
  refine g.contDiffAt.congr_of_eventuallyEq ?_
  have h : Tendsto (fun y => y - t) (𝓝 t) (𝓝 0) :=
    sub_self t ▸ (continuousAt_id.sub continuousAt_const).tendsto
  filter_upwards [h.eventually (germ hf t)] with y hy
  rwa [add_sub_cancel] at hy

lemma length_iter (k : ℕ) {f : ℝ → ℝ} (hc : ContDiff ℝ ∞ f) (t : ℝ) :
    L ^ k * |iteratedDeriv k f t| ≤ jnorm k (fun y => f (t + L * y)) (0 : ℝ) := by
  have h := iteratedFDeriv_le_jnorm (k := k) (f := fun y => f (t + L * y)) (x := 0) le_rfl
  have g : ContDiff ℝ k (fun y => f (t + y)) :=
    (hc.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_const.add contDiff_id)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_const_mul g,
    iteratedDeriv_comp_const_add] at h
  beta_reduce at h
  rwa [mul_zero, add_zero, Real.norm_eq_abs, abs_mul,
    abs_of_pos (pow_pos L_pos _)] at h

end Fold

section Guard
variable [Scene]

structure Guard (A : Hy ℝ) (f : Hy (ℝ → ℝ)) : Prop where
  smooth : Ev (ContDiff ℝ ∞ f)
  periodic : Ev (Function.Periodic f Yperiod)
  scale (t : Hy ℝ) : AllJetAt .base A (fun y => f (t + L * y)) 0

variable {A : Hy ℝ} {f g : Hy (ℝ → ℝ)}

lemma fold_guard (h : Ev (Supported f)) (hc : Ev (ContDiff ℝ ∞ f))
    (hb : ∀ t : Hy ℝ, AllJetAt .base A (fun y => f (t + L * y)) 0) :
    Guard A (fun t => f (foldTime t)) where
  smooth := (h.and hc).mono fun h => fold_cd h.1 h.2
  periodic := by apply Ev.of_forall; intro; exact foldTime_periodic.comp _
  scale t := (hb (foldTime t)).congr (by
    filter_upwards [h] with i hi
    have hu : Tendsto (fun y => L * y) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq, mul_zero] using (tendsto_const_nhds (x := L)).mul
        (tendsto_id (x := (𝓝 (0 : ℝ))))
    exact hu.eventually (germ hi t))

lemma Guard.neg (hf : Guard A f) : Guard A (fun x => -f x) where
  smooth := hf.smooth.mono fun h => h.neg
  periodic := hf.periodic.mono fun h => h.comp Neg.neg
  scale t := (hf.scale t).neg

lemma Guard.const {c : Hy ℝ} (hc : c ≲[Budget.base] A) : Guard A (fun _ => c) where
  smooth := by apply Ev.of_forall; intro; exact contDiff_const
  periodic := by apply Ev.of_forall; intros; exact fun _ => rfl
  scale _ := .const (by price [hc])

lemma Guard.add (hf : Guard A f) (hg : Guard A g) : Guard A (fun x => f x + g x) where
  smooth := (hf.smooth.and hg.smooth).mono fun h => h.1.add h.2
  periodic := (hf.periodic.and hg.periodic).mono fun h => h.1.add h.2
  scale t := (hf.scale t).add (hg.scale t)

lemma Guard.mul_left {c : Hy ℝ} (hf : Guard A f) (hc : c ≲[Budget.base] 1) :
    Guard A (fun x => c * f x) where
  smooth := hf.smooth.mono fun h => contDiff_const.mul h
  periodic := hf.periodic.mono fun h => h.comp _
  scale t := ((hf.scale t).const_smul hc).mono (by price [])

lemma Guard.bound (hf : Guard A f) (k : ℕ) (t : Hy ℝ) :
    L ^ k * |iteratedDeriv k f t| ≲[Budget.base] A :=
  (.trans (.of_le (.of_forall (mul_nonneg (pow_pos L_pos _).le (abs_nonneg _)))
    (hf.smooth.mono fun hc => length_iter k hc _)) (hf.scale t k).bound)

lemma Guard.derivatives (hf : Guard d⁻¹ f) (k : ℕ) (hk : k ≠ 0) :
    Ev (∀ t, |iteratedDeriv k f t| ≤ d ^ 6) :=
  ev_forall.mpr fun t => by price [hf.bound k t, hk]

omit [Request] [Design] [Scene] in
lemma exp_jnorm (k : ℕ) (x : ℝ) : jnorm k Real.exp x ≤ Real.exp x := by
  have h (j : ℕ) : iteratedDeriv j Real.exp = Real.exp := by
    induction j with
    | zero => exact iteratedDeriv_zero
    | succ j ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
  exact jnorm_le_iff.mpr fun j _ => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, h, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]

lemma Guard.derivatives_exp (hf : Guard d⁻¹ f)
    (hg : Ev (∀ t, Real.exp (f t) = g t))
    (k : ℕ) (hk : k ≠ 0) :
    Ev (∀ t, |iteratedDeriv k g t| ≤ d ^ 6 * g t) := by
  refine ev_forall.mpr fun t => ?_
  -- The k-jet of the exponent is controlled at scale L.
  have hz : Ev (max 1 (jnorm k (fun y => f (t + L * y)) 0) ≤ d ^ (-2 : ℝ)) := by
    have bound (x : Hy ℝ) (hx : x ≲[Budget.base] d⁻¹) :
        Ev (max 1 x ≤ d ^ (-2 : ℝ)) := by price [hx]
    exact bound _ (hf.scale t k).bound
  have hk' : Ev ((k.factorial : ℝ) * (d ^ (-2 : ℝ)) ^ k ≤ L ^ k * d ^ 6) := by
    price [hk]
  filter_upwards [hz, hk', hf.smooth, hg, (hf.scale t k).cd] with i hz hk' hs hg hc
  rw [← funext hg]
  apply le_of_mul_le_mul_left _ (pow_pos L_pos k)
  refine (length_iter k hs.exp _).trans
    ((jnorm_comp Real.contDiff_exp.contDiffAt hc).trans ?_)
  rw [mul_zero, add_zero, mul_right_comm]
  refine (mul_le_mul ?_ (exp_jnorm _ _) (jnorm_nonneg ..)
    (mul_nonneg (pow_pos L_pos k).le (pow_pos d_pos 6).le)).trans ?_
  · exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) hz k)
      (Nat.cast_nonneg _)).trans hk'
  · rw [mul_assoc]

lemma Guard.drift (hf : Guard d⁻¹ f) (s t : Hy ℝ)
    (h : Ev (|foldTime (s - t)| ≤ d ^ (-4 : ℝ))) :
    Ev (|f s - f t| ≤ d) := by
  have he : Ev (d ^ 6 * d ^ (-4 : ℝ) ≤ d) := by price []
  filter_upwards [hf.derivatives 1 one_ne_zero, hf.smooth, hf.periodic, h, he] with i hb hc hp hi he
  let u := t + foldTime (s - t)
  have hu : f u = f s := by
    rw [show u = t + foldTime (s - t) from rfl, foldTime, ← self_sub_toIcoDiv_zsmul,
      ← add_sub_assoc, add_sub_cancel, hp.sub_zsmul_eq]
  rw [iteratedDeriv_one] at hb
  rw [← hu]
  refine (convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hc.differentiable (by simp) x)
    (fun x _ => hb x) (Set.mem_univ t) (Set.mem_univ u)).trans ?_
  rw [show u - t = foldTime (s - t) by exact add_sub_cancel_left ..]
  exact (mul_le_mul_of_nonneg_left hi (pow_pos d_pos _).le).trans he

lemma Guard.drift_exp (hf : Guard d⁻¹ f) (hg : Ev (∀ t, Real.exp (f t) = g t))
    (s t : Hy ℝ) (h : Ev (|foldTime (s - t)| ≤ d ^ (-4 : ℝ))) :
    Ev (g s ≤ 2 * g t) := by
  have he : Ev (Real.exp (f s) ≤ 2 * Real.exp (f t)) := by price [hf.drift s t h, tiny]
  filter_upwards [he, hg] with i hi hj
  rwa [← hj, ← hj]

end Guard

section Ramp
omit [Request] [Design]

lemma ramp_jet {r : ℝ → ℝ} {a b : ℝ} (hr : ContDiff ℝ ∞ r)
    (hl : ∀ x, x ≤ 0 → r x = a) (hu : ∀ x, 1 ≤ x → r x = b) (t : Hy ℝ) :
    AllJetAt .base 1 r t := by
  by_cases h : Ev (t < 0)
  · refine (AllJetAt.const (c := a) (.const _)).congr ?_
    exact h.mono fun ht => (gt_mem_nhds ht).mono fun x hx => hl x hx.le
  by_cases h' : Ev (1 < t)
  · refine (AllJetAt.const (c := b) (.const _)).congr ?_
    exact h'.mono fun ht => (lt_mem_nhds ht).mono fun x hx => hu x hx.le
  apply AllJetAt.of_compact (s := Set.Icc 0 1) isCompact_Icc (fun _ _ => hr.contDiffAt)
  exact ((ev_not.mpr h).and (ev_not.mpr h')).mono fun h => ⟨not_lt.mp h.1, not_lt.mp h.2⟩

lemma step_jet (t : Hy ℝ) : AllJetAt .base 1 Ramp.step t :=
  ramp_jet Ramp.step_smooth (fun _ => Ramp.step_zero) (fun _ => Ramp.step_one) t

lemma root_jet (t : Hy ℝ) : AllJetAt .base 1 Ramp.root t :=
  ramp_jet Ramp.root_smooth (fun _ h => Ramp.root_zero (.inl h))
    (fun _ h => Ramp.root_zero (.inr h)) t

lemma id_jet : AllJetAt .base 1 (fun y : ℝ => y) 0 :=
  .id (.const _)

end Ramp

section Guarded

variable [Scene] [sparse : Sparse] [Pace] [paceOK : PaceOK] [Span] [good : GoodSpan]
include sparse paceOK good

lemma slow_guard : Guard d⁻¹ slow := by
  refine fold_guard (f := slowLine) ?_ ?_ ?_
  · filter_upwards [room] with i hr t ht
    exact slowLine_zero (ht.imp (fun h => by linarith only [h, hr.1, hr.2, L_pos])
      (fun h => hr.2.le.trans h))
  · apply Ev.of_forall
    intro
    have h : ContDiff ℝ ∞ (fun t => Ramp.step ((t + 5 * L) / L)) :=
      Ramp.step_smooth.comp ((contDiff_id.add contDiff_const).div_const L)
    have h' : ContDiff ℝ ∞ (fun t => Ramp.step ((tT + 7 * L - t) / L)) :=
      Ramp.step_smooth.comp ((contDiff_const.sub contDiff_id).div_const L)
    exact ((contDiff_const.mul contDiff_id).mul h).mul h'
  intro t
  by_cases hout : Ev (t < -(5 * L) ∨ tT + 7 * L < t)
  · refine AllJetAt.zero.congr ?_
    filter_upwards [hout] with i hi
    have c := (show ContinuousAt (fun y => t + L * y) 0 from
      continuousAt_const.add (continuousAt_const.mul continuousAt_id))
    rcases hi with h | h
    · exact (c.eventually (gt_mem_nhds (by simpa only [mul_zero, add_zero] using h))).mono
        fun _ hy => slowLine_zero (.inl hy.le)
    · exact (c.eventually (lt_mem_nhds (by simpa only [mul_zero, add_zero] using h))).mono
        fun _ hy => slowLine_zero (.inr hy.le)
  have hT : sigma * tT ≲[Budget.base] d⁻¹ := by price [end_bound, log_bound]
  have hL : sigma * L ≲[Budget.base] d⁻¹ := by price [speed]
  have h : AllJetAt .base d⁻¹ (fun y => sigma * (t + L * y)) 0 := by
    simp only [mul_add, ← mul_assoc]
    exact .add (.const (by price [hT, hL, ev_not.mpr hout]))
      (by simpa only [mul_one] using! id_jet.const_smul hL)
  have h₁ : AllJetAt .base 1
      (fun y => Ramp.step ((t + L * y + 5 * L) / L)) 0 := by
    refine (step_jet _).comp_centered ?_
    refine id_jet.congr ?_
    apply Ev.of_forall
    intro
    exact Eventually.of_forall fun y => by
      beta_reduce
      rw [← sub_div]
      exact (div_eq_iff L_pos.ne').mpr (by ring)
  have h₂ : AllJetAt .base 1
      (fun y => Ramp.step ((tT + 7 * L - (t + L * y)) / L)) 0 := by
    refine (step_jet _).comp_centered ?_
    refine id_jet.neg.congr ?_
    apply Ev.of_forall
    intro
    exact Eventually.of_forall fun y => by
      beta_reduce
      rw [← sub_div]
      exact (div_eq_iff L_pos.ne').mpr (by ring)
  simpa only [mul_one] using! (h.mul h₁).mul h₂

omit sparse paceOK good [Pace] in
lemma transition_jet (t : Hy ℝ) :
    AllJetAt .base 1
      (fun y => (t + L * y - tT) / L - (t + L * 0 - tT) / L) 0 := by
  refine id_jet.congr ?_
  apply Ev.of_forall
  intro
  exact Eventually.of_forall fun y => by
    beta_reduce
    rw [← sub_div]
    exact (div_eq_iff L_pos.ne').mpr (by ring)

lemma drop_guard : Guard d⁻¹ dropOff := by
  refine fold_guard (f := dropLine) ?_ ?_ ?_
  · filter_upwards [room] with i hr t ht
    exact dropLine_zero (ht.imp (fun h => by linarith only [h, hr.1, Yperiod_pos])
      (fun h => by linarith only [h, hr.2, L_pos]))
  · apply Ev.of_forall
    intro
    have h : ContDiff ℝ ∞ (fun t => (t - tT) / L) :=
      (contDiff_id.sub contDiff_const).div_const L
    exact contDiff_const.mul ((Ramp.step_smooth.comp h).sub
      (Ramp.step_smooth.comp (h.sub (contDiff_const (c := 4)))))
  intro t
  have h₁ : AllJetAt .base 1
      (fun y => Ramp.step ((t + L * y - tT) / L)) 0 :=
    (step_jet _).comp_centered (transition_jet t)
  have h₂ : AllJetAt .base 1
      (fun y => Ramp.step ((t + L * y - tT) / L - 4)) 0 := by
    refine (step_jet _).comp_centered ?_
    simp only [sub_sub_sub_cancel_right]
    exact transition_jet t
  simpa only [mul_one] using! (h₁.sub h₂).const_smul (.refl d⁻¹)

lemma hinge_guard : Guard (d ^ (4.5 : ℝ)) hinge := by
  refine fold_guard (f := fun t => Real.sqrt (d⁻¹ / L) * Ramp.root ((t - tT) / L)) ?_ ?_ ?_
  · filter_upwards [room] with i hr t ht
    have hz : (t - tT) / L ≤ 0 ∨ 1 ≤ (t - tT) / L :=
      ht.imp (fun h => (div_le_iff₀ L_pos).mpr (by linarith only [h, hr.1, Yperiod_pos]))
        (fun h => (le_div_iff₀ L_pos).mpr (by linarith only [h, hr.2, L_pos]))
    beta_reduce
    rw [Ramp.root_zero hz, mul_zero]
  · apply Ev.of_forall
    intro
    exact contDiff_const.mul
      (Ramp.root_smooth.comp ((contDiff_id.sub contDiff_const).div_const L))
  intro t
  have h : AllJetAt .base 1
      (fun y => Ramp.root ((t + L * y - tT) / L)) 0 :=
    (root_jet _).comp_centered (transition_jet t)
  exact (h.const_smul (.refl (Real.sqrt (d⁻¹ / L)))).mono (by price [])

end Guarded

section Logs
variable [Moment] [Tempo] [Horizon]

def pHead : ℝ := -Real.log m * (alpha * b + gam) + sigma * tT

def pLog (t : ℝ) := pHead + -slow t
def mLog (t : ℝ) := Real.log m + g * slow t
def wLog (t : ℝ) := -mLog t + -dropOff t

lemma p_exp (t : ℝ) : Real.exp (pLog t) = P t := by
  rw [P, Real.rpow_def_of_pos N_pos, Real.rpow_def_of_pos m_pos,
    ← Real.exp_add, ← Real.exp_add, N, Real.log_rpow m_pos, pLog, pHead]
  congr 1
  ring

lemma m_exp (t : ℝ) : Real.exp (mLog t) = mu t := by
  rw [mLog, Real.exp_add, Real.exp_log m_pos]
  rfl

lemma w_exp (t : ℝ) : Real.exp (wLog t) = W t := by
  rw [wLog, Real.exp_add, Real.exp_neg, m_exp]
  rfl

lemma w_inv_exp (t : ℝ) : Real.exp (-wLog t) = (W t)⁻¹ := by rw [Real.exp_neg, w_exp]

lemma cap_exp (t : ℝ) :
    Real.exp (mLog t + ((D + 500 : ℕ) : ℝ) * pLog t) = mu t * P t ^ (D + 500) := by
  rw [Real.exp_add, Real.exp_nat_mul, p_exp, m_exp]

end Logs

section Weights
variable [Scene] [sparse : Sparse] [Pace] [paceOK : PaceOK] [Span] [good : GoodSpan]
include sparse paceOK good

lemma p_guard : Guard d⁻¹ pLog :=
  (Guard.const (c := pHead) (by unfold pHead; price [log_bound, end_bound])).add slow_guard.neg

lemma m_guard : Guard d⁻¹ mLog :=
  (Guard.const (c := Real.log m) (by price [log_bound])).add
    (slow_guard.mul_left (c := g) (by price [PaceOK.rate]))

lemma w_guard : Guard d⁻¹ wLog := m_guard.neg.add drop_guard.neg

lemma amp_drift (s t : Hy ℝ) (h : Ev (|foldTime (s - t)| ≤ d ^ (-4 : ℝ))) :
    Ev (amp s ≤ 2 * amp t) := by
  have h₁ : Ev ((W s)⁻¹ ≤ 2 * (W t)⁻¹) :=
    w_guard.neg.drift_exp (g := fun t => (W t)⁻¹) (.of_forall w_inv_exp) s t h
  have h₂ := (m_guard.add (p_guard.mul_left (.const ((D + 500 : ℕ) : ℝ)))).drift_exp
    (g := fun t => mu t * P t ^ (D + 500)) (.of_forall cap_exp) s t h
  filter_upwards [h₁, h₂] with i h₁ h₂
  unfold amp
  rw [mul_min_of_nonneg _ _ zero_le_two]
  exact min_le_min h₁ h₂

lemma hinge_bound (k : ℕ) : Ev (∀ t, |iteratedDeriv k hinge t| ≤ d ^ 4) :=
  ev_forall.mpr fun t => by price [hinge_guard.bound k t]

end Weights

/-! ### Exact weight derivative on the slab -/

lemma deriv_W [Moment] [Tempo] [Horizon] (hr : Room) (hw : ContDiff ℝ ∞ W)
    (t : ℝ) (ht : t ∈ hearth) :
    deriv W t = -(g * sigma + hinge t ^ 2) * W t := by
  have hs : HasDerivWithinAt slow sigma hearth t := by
    have h := (hasDerivAt_id' t).const_mul sigma
    rw [mul_one] at h
    exact h.hasDerivWithinAt.congr_of_mem (fun _ => hr.slow_eq) ht
  have hd : HasDerivWithinAt dropOff (hinge t ^ 2) hearth t := by
    have h := ((Ramp.step_deriv _).comp t
      (((hasDerivAt_id' t).sub_const tT).div_const L)).const_mul d⁻¹
    rw [show hinge t ^ 2 =
      d⁻¹ * (Ramp.root ((t - tT) / L) ^ 2 * (1 / L)) by
      rw [hinge, hr.fold_eq ht, mul_pow,
        Real.sq_sqrt (div_pos (inv_pos.mpr d_pos) L_pos).le]
      ring]
    exact h.hasDerivWithinAt.congr_of_mem (fun _ => hr.drop_eq) ht
  have hm : HasDerivWithinAt mLog (g * sigma) hearth t :=
    (hs.const_mul g).const_add _
  have hl : HasDerivWithinAt wLog (-(g * sigma + hinge t ^ 2)) hearth t := by
    rw [neg_add]
    exact hm.neg.add hd.neg
  have hx : HasDerivWithinAt W (W t * -(g * sigma + hinge t ^ 2)) hearth t := by
    rw [← funext w_exp]
    exact hl.exp
  have hu : UniqueDiffWithinAt ℝ hearth t :=
    uniqueDiffOn_Icc (by linarith only [hr.1, L_pos]) t ht
  rw [← (hw.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.derivWithin hu,
    hx.derivWithin hu, mul_comm]

lemma Guard.smooth_exp [Scene] {A : Hy ℝ} {f g : Hy (ℝ → ℝ)}
    (hf : Guard A f) (hg : Ev (∀ t, Real.exp (f t) = g t)) :
    Ev (ContDiff ℝ ∞ g) := by
  filter_upwards [hf.smooth, hg] with i hi hj
  rw [← funext hj]
  exact hi.exp

variable [Scene] [sparse : Sparse] [Pace] [paceOK : PaceOK]
include sparse paceOK

public theorem timing : Timing where
  full_ok := full_ok
  full := duration
  room := room
  room_all := room_all
  rates := speed.left.and (speed.right.and PaceOK.rate)
  envelope t := by
    filter_upwards [P_bound t, mu_bound t, amp_lower t, both t] with i hp hm hl hb
    exact ⟨hp.1, hp.2, hm.1, hm.2, hl, hb.1,
      (le_inv_mul_iff₀ (W_pos _)).mp (by rw [mul_one]; exact min_le_left _ _)⟩
  daylight t := (both t).right
  cool := cool
  main := main
  low := low
  hot := hot
  cool_full := cool_full
  short := short
  full_P := full_P
  suppress := suppress
  slow_bound := slow_bound
  drift s t h := by
    exact (p_guard.drift_exp (.of_forall p_exp) s t h).and <|
      (m_guard.drift_exp (.of_forall m_exp) s t h).and <|
      (amp_drift s t h).and <|
      (w_guard.drift_exp (.of_forall w_exp) s t h).and
      (slow_guard.drift s t h)
  smooth :=
    slow_guard.smooth.and <|
    (p_guard.smooth_exp (.of_forall p_exp)).and <|
    (m_guard.smooth_exp (.of_forall m_exp)).and <|
    (w_guard.smooth_exp (.of_forall w_exp)).and <|
    hinge_guard.smooth.and hinge_guard.periodic
  deriv_W :=
    (room.and (w_guard.smooth_exp (g := W) (.of_forall w_exp))).mono fun h => deriv_W h.1 h.2
  hinge_bound := hinge_bound
  derivatives k hk := by
    filter_upwards [slow_guard.derivatives k hk,
      p_guard.derivatives_exp (g := P) (.of_forall p_exp) k hk,
      m_guard.derivatives_exp (g := mu) (.of_forall m_exp) k hk,
      w_guard.derivatives_exp (g := W) (.of_forall w_exp) k hk,
      w_guard.neg.derivatives_exp (g := fun t => (W t)⁻¹) (.of_forall w_inv_exp) k hk]
      with i hs hp hm hw hv t
    exact ⟨hs t, hp t, hm t, hw t, hv t⟩

end
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Years.Clock.timing

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.Clock
