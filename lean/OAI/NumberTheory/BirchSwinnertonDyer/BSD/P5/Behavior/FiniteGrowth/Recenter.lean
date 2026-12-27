module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.FiniteGrowth.Tail


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open BSDSpec.Track
namespace FiniteGrowth

variable {P : ℂ → ℝ} (h : FiniteGrowth P)
variable {x z w : ℂ} {k n : ℕ} {R : ℝ}

open BSDSpec.P5 (initial)

def Decay (L : ℂ → ℂ) : Prop :=
  ∀ σ : ℝ, 1/2 < σ → ∃ C > 0, ∀ z : ℂ, σ ≤ z.re → ‖L z‖ ≤ C * (2:ℝ)^(-z.re)

structure Faint (P : ℂ → ℝ) (L : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ L initial
  matches_ae : AEOn P (fun z => (L z).re) initial
  decay : Decay L

variable {L : ℂ → ℂ} {σ T : ℝ}

lemma open_initial : IsOpen initial := isOpen_lt continuous_const Complex.continuous_re

lemma Faint.initial (g : Faint P L) (hz : z ∈ initial) :
    residue P z = 0 ∧ regular P z = (L z).re :=
  (AtomicAt.of_harmonic_eq (g.analytic z hz).harmonicAt_re
    (g.matches_ae.germ open_initial hz)).2

lemma Faint.Q (g : Faint P L) (hz : z ∈ BSDSpec.P5.initial) : Q P z = deriv L z :=
  (Q_of_harmonic (g.analytic z hz).harmonicAt_re
    (g.matches_ae.germ open_initial hz)).trans
    (twPartial_eq_deriv (g.analytic z hz).differentiableAt.hasDerivAt)

lemma Decay.limit (d : Decay L) : Tendsto (fun t : ℝ => L t) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := d 1 (by norm_num)
  have ht : Tendsto (fun t : ℝ => (2:ℝ)^(-t)) atTop (𝓝 0) := by
    simp_rw [rpow_def_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.const_mul_atBot (log_pos (by norm_num)))
  have hm := ht.const_mul C
  rw [mul_zero] at hm
  exact squeeze_zero_norm' ((eventually_ge_atTop (1:ℝ)).mono (fun t h => hC t h)) hm

lemma disk_decay (a : AnalyticOnNhd ℂ L initial) (d : Decay L) (hs : 1/2 < σ) :
    ∃ C > 0, ∀ z : ℂ, ∀ r : ℝ, 0 < r → σ ≤ z.re-r → ∀ j,
      ‖iteratedDeriv j L z‖ ≤ j.factorial * (C * (2:ℝ)^(r-z.re)) / r^j := by
  obtain ⟨C,hc,hC⟩ := d σ hs
  refine ⟨C,hc,fun z r hr hz j => ?_⟩
  have lower w (hw : w ∈ closedBall z r) : z.re-r ≤ w.re := by
    rw [mem_closedBall, dist_comm, dist_eq_norm] at hw
    have h := Complex.re_le_norm (z-w)
    rw [Complex.sub_re] at h
    linarith
  refine cauchy j hr (a.mono ?_) ?_
  · exact fun w hw => hs.trans_le (hz.trans (lower w hw))
  · intro w hw
    apply (hC w (hz.trans (lower w hw))).trans
    gcongr
    · norm_num
    · linarith [lower w hw]

lemma Decay.derivatives (d : Decay L) (a : AnalyticOnNhd ℂ L initial)
    (j : ℕ) : Decay (iteratedDeriv j L) := by
  intro σ hs
  obtain ⟨τ,hl,hu⟩ := exists_between hs
  obtain ⟨C,hc,hC⟩ := disk_decay a d hl
  have hr : 0 < σ - τ := by linarith
  refine ⟨j.factorial * (C * (2:ℝ)^(σ-τ)) / (σ-τ)^j, by positivity,
    fun z hz => (hC z _ hr (by linarith) j).trans ?_⟩
  rw [sub_eq_add_neg _ z.re, rpow_add (by positivity)]
  exact le_of_eq (by ring)

lemma Faint.calm (g : Faint P L) : Calm P where
  zero hz := (g.initial hz).1
  decay := by
    have d := g.decay.derivatives g.analytic 1
    rw [iteratedDeriv_one] at d
    apply d.limit.congr'
    filter_upwards [eventually_gt_atTop (1/2)] with x hx
    exact (g.Q hx).symm

private lemma jet_factor (rp : 0 ≤ R) (tp : 0 < T) (hk : (k:ℝ) ≤ T) :
    ((T+R)/(T/2))^k ≤ exp R * 2^k := by
  rw [div_div_eq_mul_div, mul_div_right_comm, mul_pow]
  gcongr
  have le : (T+R)/T ≤ exp (R/T) := by
    rw [add_div, div_self tp.ne', add_comm]
    exact add_one_le_exp _
  apply (pow_le_pow_left₀ (by positivity) le k).trans
  rw [← exp_nat_mul, exp_le_exp, ← mul_div_assoc, div_le_iff₀ tp]
  nlinarith

private lemma jet_term {C : ℝ} (g : Faint P L)
    (rp : 0 ≤ R) (ht : 6 ≤ T) (hz : ‖z‖ ≤ R)
    (hc : 0 ≤ C) (hd : ∀ j, ‖iteratedDeriv j L T‖ ≤
      j.factorial * (C * (2:ℝ)^(-T/2)) / (T/2)^j)
    (k : ℕ) (hk : (k:ℝ) ≤ T) :
    ‖jet k (regular P) T z‖ ≤
      C * (2:ℝ)^(-T/2) * exp R * 2^(k+1) := by
  have tp : 0 < T := by linarith
  have hT : (T:ℂ) ∈ initial := by show 1/2 < T; linarith
  have e : (fun w => (L w).re) =ᶠ[𝓝 (T:ℂ)] regular P :=
    (open_initial.eventually_mem hT).mono fun _ hw => (g.initial hw).2.symm
  let B := C * (2:ℝ)^(-T/2)
  have bp : 0 ≤ B := by unfold B; positivity
  induction k with
  | zero =>
    have le : ‖L T‖ ≤ B := by simpa [B] using hd 0
    have le' : B ≤ B*exp R * 2^(0+1) :=
      (le_mul_of_one_le_right bp (one_le_exp rp)).trans
        (le_mul_of_one_le_right (by positivity) (by norm_num))
    rw [jet, (g.initial hT).2, Finset.sum_range_zero, add_zero,
      Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (le.trans le')
  | succ k ih =>
    have hk' : (k:ℝ) ≤ T := by push_cast at hk; linarith
    rw [jet, Finset.sum_range_succ, ← add_assoc, ← jet]
    have fac : 0 < ((k+1).factorial : ℝ) := by positivity
    calc
      _ ≤ B*exp R * 2^(k+1) + ‖term k (regular P) T z‖ :=
        (norm_add_le ..).trans (add_le_add (ih hk') le_rfl)
      _ ≤ B*exp R * 2^(k+1) + B*((T+R)/(T/2))^(k+1) := by
        apply add_le_add le_rfl
        rw [term, norm_div,norm_mul,norm_pow, Complex.norm_natCast,
          yaw_re (g.analytic _ hT) e]
        calc
          _ ≤ ((k+1).factorial * B / (T/2)^(k+1)) * (T+R)^(k+1) / (k+1).factorial := by
            gcongr
            · exact hd _
            · rw [norm_sub_rev]; exact numerator tp.le hz
          _ = _ := by rw [div_pow (T+R)]; field_simp
      _ ≤ B*exp R * 2^(k+1) + B*(exp R * 2^(k+1)) := by
        gcongr
        exact jet_factor rp tp hk
      _ = _ := by unfold B; ring

lemma jet_decay (g : Faint P L) (rp : 0 ≤ R) :
    ∃ C : ℝ, ∀ T : ℝ, 6 ≤ T → ∀ z, ‖z‖ ≤ R →
      ‖jet (m T) (regular P) T z‖ ≤ C * rate T := by
  obtain ⟨C,hc,hC⟩ := disk_decay g.analytic g.decay (show (1:ℝ)/2 < 1 by norm_num)
  refine ⟨C * exp R * 2, fun T ht z hz => ?_⟩
  have tp : 0 ≤ T := by linarith
  have km := m_high tp
  have hd := hC T (T/2) (by linarith) (by rw [Complex.ofReal_re]; linarith)
  rw [Complex.ofReal_re, show T/2 - T = -T/2 by ring] at hd
  apply (jet_term g rp ht hz hc.le hd _ (km.trans (by linarith))).trans
  calc
    _ ≤ C * (2:ℝ)^(-T/2) * exp R * (2:ℝ)^(T/3+1) := by
      rw [← rpow_natCast]
      gcongr
      · norm_num
      · push_cast; linarith
    _ = C * exp R * 2 * ((2:ℝ)^(-T/2) * (2:ℝ)^(T/3)) := by
      rw [rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
      ring
    _ = _ := by rw [← rpow_add (by positivity), rate, show -T/2+T/3 = -T/6 by ring]

def burst (h : FiniteGrowth P) (T : ℝ) (z : ℂ) :=
  ∑ w ∈ h.atoms T, residue P w * raw T w z

lemma burst_decay (g : Faint P L) (hl : Loud P) (rp : 0 ≤ R) :
    ∃ C : ℝ, ∀ᶠ T in atTop, ∀ z, ‖z‖ ≤ R → residue P z = 0 →
      |regular P z - h.burst T z| ≤ C * rate T := by
  obtain ⟨A,hA⟩ := jet_decay g rp
  obtain ⟨B,hB⟩ := h.raw_tail g.calm hl R rp
  refine ⟨B+A, ?_⟩
  filter_upwards [hB,eventually_ge_atTop 6] with T far ht z hz hr
  have hT : (T:ℂ) ∈ initial := by show 1/2 < T; linarith
  have e : centered P T = regular P := by ext; simp [centered,(g.initial hT).1]
  have hrad := h.radial_log (x := T) (m_two ht) hr
  rw [e] at hrad
  let J := jet (m T) (regular P) T z
  have far' : |regular P z - J.re - h.burst T z| ≤ B * rate T := by
    refine le_of_tendsto (hrad.sub_const (h.burst T z)).abs ?_
    filter_upwards [eventually_ge_atTop T] with X hX
    have cost := far z hz X
    rw [Finset.sum_sdiff_eq_sub (h.atoms_mono hX)] at cost
    exact cost
  calc
    _ = |regular P z - J.re - h.burst T z + J.re| := by ring_nf
    _ ≤ _ := by
      rw [add_mul]
      exact (abs_add_le ..).trans (add_le_add far'
        ((Complex.abs_re_le_norm _).trans (hA T ht z hz)))

end FiniteGrowth
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
