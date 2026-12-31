module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBump
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Integral tests for needles and oscillations

A point-evaluation stencil used in Bus resets. All-scale cancellation
makes tests on arcs particularly simple. Also a soft endpoint asymptotic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false
noncomputable section
open scoped Accelerate FastAdditive

section

open MeasureTheory

section

variable {n : ℕ} (K : Scale)

private def windowBump : ContDiffBump (0 : X n) := ⟨1/2, 1, by norm_num, by norm_num⟩

/-- Spatial cutoff, 1 on half radius. -/
public def window [Cur] (r : ℝ) (x : X n) : ℝ :=
  windowBump (K.val ^ r • x)

public lemma window_one [Cur] {r : ℝ} {x : X n} (hx : ‖K.val ^ r • x‖ ≤ 1/2) :
    K.window r x = 1 :=
  windowBump.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_zero_right]; exact hx)

public lemma window_supp [Cur] {r : ℝ} {x : X n} (hx : K.window r x ≠ 0) :
    ‖x‖ < K.val ^ (-r) := by
  have hp := Real.rpow_pos_of_pos K.pos r
  have h : K.val ^ r • x ∈ Function.support windowBump := hx
  rw [windowBump.support_eq, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg hp.le] at h
  rw [Real.rpow_neg K.pos.le, ← one_div, lt_div_iff₀' hp]
  exact h

public lemma sym_window (r : ℝ) (x : ℋ (X n)) :
    K.Sym r 0 (K.window r) x := by
  simpa only [sub_zero] using! Bump.sym K windowBump r 0 x

end

@[expose] public section

/-- Properties of a one-dimensional needle at exponent r ≥ 0. -/
structure IsNeedle (K : Scale) (r : ℝ) (p : ℋ (ℝ → ℝ)) : Prop where
  nonneg : 0 ≤ r
  support (t : ℋ ℝ) : Ev (p t ≠ 0) → K.Bd (-r) t
  sym (t : ℋ ℝ) : K.Sym r r p t
  compact : Ev (Continuous p ∧ HasCompactSupport p)
  moment (n : ℕ) : Ev ((∫ t, p t * t ^ n) = 0 ^ n)

end

variable {K : Scale} {r : ℝ} {p : ℋ (ℝ → ℝ)}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

public lemma IsNeedle.size (h : K.IsNeedle r p) (t : ℋ ℝ) : K.Bd r (p t) :=
  Bd.of_dom (h.sym t).val

private def ReadsZero (p : ℋ (ℝ → ℝ)) (g : ℋ (ℝ → E)) : Prop :=
  Ev (Integrable (fun t => p t • g t) ∧ (∫ t, p t • g t) = g 0)

private lemma IsNeedle.reads_power (h : K.IsNeedle r p) (n : ℕ) (a : ℋ E) :
    ReadsZero p (fun t => t ^ n • a) := by
  evt [h.compact, h.moment n] with hp hm
  simp only [smul_smul]
  have hi : Integrable (fun t => p t * t ^ n) :=
    (hp.1.mul (continuous_id'.pow n)).integrable_of_hasCompactSupport hp.2.mul_right
  exact ⟨hi.smul_const _, by rw [integral_smul_const, hm]⟩

private lemma IsNeedle.reads_mono (h : K.IsNeedle r p) {i : ℤ}
    (hi : PlotKind.arc.adm i) (a : ℋ E) (u : ℋ ℝ) :
    ReadsZero p (fun t => PlotKind.arc.mono i (t * u) • a) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (hi.resolve_left (by decide))
  simpa only [PlotKind.mono, zpow_natCast, mul_pow, mul_smul] using
    h.reads_power n (u ^ n • a)

private lemma IsNeedle.reads_sum (h : K.IsNeedle r p) {s : Finset ℤ}
    (hs : ∀ i ∈ s, PlotKind.arc.adm i) (a : ℋ (ℤ → E)) (u : ℋ ℝ) :
    ReadsZero p (fun t => ∑ i ∈ s, PlotKind.arc.mono i (t * u) • a i) := by
  evt [(Ev.forall_mem_finite s.finite_toSet).mpr
    (fun i hi => h.reads_mono (hs i hi) (a i) u)] with hh
  simp only [Finset.smul_sum]
  refine ⟨integrable_finsetSum _ (fun i hi => (hh i hi).1), ?_⟩
  rw [integral_finsetSum _ (fun i hi => (hh i hi).1)]
  exact Finset.sum_congr rfl (fun i hi => (hh i hi).2)

private lemma IsNeedle.reads_approx (h : K.IsNeedle r p) (a : ℋ (ℝ → E))
    (ha : K.Plot .arc (fun t => a (K.val ^ (-r) * t))) (b : ℝ) :
    ∃ g : ℋ (ℝ → E), ReadsZero p g ∧ ∀ t : ℋ ℝ, K.Bd (-r) t → K.Bd b (a t - g t) := by
  obtain ⟨s, hs, c, hc⟩ := ha.approx b
  refine ⟨_, h.reads_sum hs c (K.val ^ r), ?_⟩
  intro t ht
  have htu : K.Bd 0 (t * K.val ^ r) := (ht.mul (K.pow_mag r).bd).mono (neg_add_cancel r).le
  refine (hc _ htu).congr ?_
  evt []
  rw [mul_comm t, ← mul_assoc, ← Real.rpow_add K.pos, neg_add_cancel, Real.rpow_zero, one_mul]

omit [CompleteSpace E] in
private lemma int_bd {b : ℝ} (f : ℋ (ℝ → E))
    (h : ∀ t : ℋ ℝ, K.Bd b ((1+|t|)^2 • f t)) : K.Bd b (∫ t, f t) := by
  let w (t : ℝ) := ((1 + |t|)^2)⁻¹
  refine (bd_integral_density (w := w)
    (.all (fun x => by dsimp [w]; positivity)) (.all ?_)
    (K.const_bd _) (b := b) ?_).mono (zero_add _).le
  · have hw (t : ℝ) : w t = (1 + ‖t‖)^(-(2 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]
      rfl
    simp_rw [show w = _ from funext hw]
    intro; apply integrable_one_add_norm; norm_num
  · simpa only [w, inv_inv] using h

/-- Delta collapse without any measurability assumption on the tested profile.
The integrand need only approximate the desired one on subpower intervals. -/
public lemma IsNeedle.test (h : K.IsNeedle r p) {b : ℝ}
    {f : ℋ (ℝ → E)} (hi : Ev (Integrable f))
    (htail : ∀ t : ℋ ℝ, ¬K.Bd 0 t → K.Bd b ((1+|t|)^2 • f t))
    (a : ℋ (ℝ → E)) (ha : K.Plot .arc (fun t => a (K.val ^ (-r) * t)))
    (he : ∀ t : ℋ ℝ, K.Bd 0 t → K.Bd b (f t - p t • a t)) :
    K.Bd b ((∫ t, f t) - a 0) := by
  obtain ⟨g, hg, hh⟩ := h.reads_approx a ha (b - r)
  have hw : K.Bd b (∫ t, f t - p t • g t) := by
    apply int_bd
    intro t
    by_cases ht : K.Bd 0 t
    · have hr : K.Bd b (p t • (a t - g t)) := by
        by_cases hp : Ev (p t ≠ 0)
        · exact ((h.size t).smul (hh t (h.support t hp))).mono (add_sub_cancel ..).le
        have : Ev (p t = 0) := not_not.mp (mt Ev.not_iff.mpr hp)
        exact Bd.zero.congr (by evt [this]; rw [this, zero_smul])
      have hb : K.Bd b (f t - p t • g t) :=
        ((he t ht).add hr).congr (by evt []; rw [smul_sub, sub_add_sub_cancel])
      have ho : K.Bd 0 ((1+|t|)^2) :=
        ((K.const_bd (1 : ℝ)).add ht.norm).pow 2 |>.mono (zero_mul _).le
      exact (ho.smul hb).mono (zero_add b).le
    · have : Ev (p t = 0) := by
        by_contra hf
        exact ht ((h.support t (Ev.not_iff.mpr hf)).mono (neg_nonpos.mpr h.nonneg))
      exact (htail t ht).congr (by evt [this]; rw [this, zero_smul, sub_zero])
  refine (hw.sub ((hh 0 Bd.zero).mono (sub_le_self _ h.nonneg))).congr ?_
  evt [hi, hg]
  rw [integral_sub hi hg.1, hg.2, sub_sub_sub_cancel_right]

namespace Needle

private def bump : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
private def ψ := bump.normed volume

private def cut (d t : ℝ) := d⁻¹ * ψ (d⁻¹ * t)

private lemma cut_support {d t : ℝ} (hd : 0 < d) (h : cut d t ≠ 0) : |t| < d := by
  have hm : d⁻¹ * t ∈ Function.support (bump.normed volume) := by
    exact (mul_ne_zero_iff.mp h).2
  rw [bump.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul,
      abs_inv, abs_of_pos hd, inv_mul_lt_iff₀ hd] at hm
  exact (mul_one d) ▸ hm

private lemma cut_cont (d : ℝ) : Continuous (cut d) :=
  continuous_const.mul (bump.continuous_normed.comp (continuous_const.mul continuous_id'))

private lemma cut_compact {d : ℝ} (hd : 0 < d) : HasCompactSupport (cut d) :=
  .of_support_subset_isCompact (K := Set.Icc (-d) d) isCompact_Icc
    (fun _ h => abs_le.mp (cut_support hd h).le)

private lemma cut_moment {d : ℝ} (hd : 0 < d) (n : ℕ) :
    (∫ t, cut d t * t ^ n) = d ^ n * ∫ t, ψ t * t ^ n := by
  have h := Measure.integral_comp_mul_left (fun t => cut d t * t ^ n) d
  rw [abs_inv, abs_of_pos hd, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hd.ne'] at h
  rw [← h, ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext t
  rw [cut, inv_mul_cancel_left₀ hd.ne', ← mul_assoc, mul_inv_cancel_left₀ hd.ne', mul_pow]
  ring

variable (K) (r : ℝ)

private def δ [Cur] := K.val ^ (-r)

end Needle

/-- Moment-canceling aperture. Use `pcoeff` (a weighted sum) to extrapolate
a normalized smooth cutoff of radius `s * K^(-r)` to radius zero. For each
ordinary monomial the moment of this cutoff is polynomial in s on the
sampling nodes, so the needle gets exactly the desired moment eventually
(Ev; separately per monomial). -/
public def needle (K : Scale) [Cur] (r : ℝ) (t : ℝ) : ℝ :=
  K.pcoeff .arc (fun s => Needle.cut (s * Needle.δ K r) t) 0

namespace Needle

private lemma node [Cur] {s : ℝ} (hs : s ∈ K.plotNodes) :
    s ∈ Set.Icc (0.8 : ℝ) 1.2 := K.plotNodes_mem _ hs

variable (K) (r : ℝ)

section

variable [Cur]

private lemma δ_pos : 0 < δ K r := Real.rpow_pos_of_pos K.pos _

private lemma sd_pos {s : ℝ} (hs : s ∈ K.plotNodes) : 0 < s * δ K r :=
  mul_pos (lt_of_lt_of_le (by norm_num) (node hs).1) (δ_pos ..)

private lemma needle_support {t : ℝ} (ht : K.needle r t ≠ 0) :
    |t| ≤ 1.2 * δ K r := by
  obtain ⟨s, hs, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  exact (cut_support (sd_pos _ _ hs) (smul_ne_zero_iff.mp h).2).le.trans
    (mul_le_mul_of_nonneg_right (node hs).2 (δ_pos ..).le)

private lemma needle_compact : Continuous (K.needle r) ∧ HasCompactSupport (K.needle r) := by
  constructor
  · exact continuous_finsetSum _ (fun _ _ => continuous_const.mul (cut_cont _))
  · exact .of_support_subset_isCompact (K := Set.Icc _ _) isCompact_Icc
      (fun _ h => abs_le.mp (needle_support K r h))

private lemma needle_moment (n : ℕ) :
    (∫ t, K.needle r t * t ^ n) =
      K.pcoeff .arc (fun s => s ^ n) 0 * ((δ K r) ^ n * ∫ t, ψ t * t ^ n) := by
  simp only [needle, pcoeff, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [integral_const_mul, cut_moment (sd_pos _ _ hs), mul_pow, mul_assoc]
  · intro s hs
    exact (((cut_cont _).mul (continuous_id'.pow n)).integrable_of_hasCompactSupport
      (cut_compact (sd_pos _ _ hs)).mul_right).const_mul _

end

private lemma needle_moment_ev (n : ℕ) :
    Ev ((∫ t, K.needle r t * t ^ n) = 0 ^ n) := by
  have h : Ev (K.pcoeff .arc (fun s => s ^ n) 0 = (0 : ℝ) ^ n) := by
    evt [K.pcoeff_mono (k := n) (m := .arc) (.inr (Int.natCast_nonneg _)) (1 : ℋ ℝ)] with hh
    simpa [PlotKind.mono, zero_pow_eq] using hh 0
  evt [h]
  rw [needle_moment, h]
  by_cases hn : n = 0
  · simp [hn, ψ, bump.integral_normed]
  · rw [zero_pow hn, zero_mul]

private lemma needle_sym (t : ℋ ℝ) :
    K.Sym r r (K.needle r) t := by
  -- Clamp the radius parameter off the sampling nodes.
  let f : ℋ (ℝ → ℝ → ℝ) := fun s => cut (max 0.8 s * δ K r)
  have hf (s : ℋ ℝ) (_ : K.PlotDom .arc s) : K.Sym r r (f s) t := by
    have hm : K.Lo 0 (max 0.8 s) :=
      (K.const_mag (by norm_num : (0.8 : ℝ) ≠ 0)).lo.mono_left (by
        evt []
        rw [Real.norm_of_nonneg (by norm_num)]
        exact le_trans (le_max_left ..) (le_abs_self _))
    have h : K.Bd r (max 0.8 s * δ K r)⁻¹ := by
      simpa only [δ, zero_add, neg_neg] using (hm.mul (K.pow_mag (-r)).lo).inv
    have hw := ((Gauge.Drift.kid t).ksmul h).kmono (add_neg_cancel r).le
    have hz := hw.kcutoff (g := ψ) bump.hasCompactSupport_normed bump.contDiff_normed
    exact ((Gauge.Sym.kconst h).kmul hz).kmono (add_zero r).le
  have he [Cur] : K.needle r = K.pcoeff .arc f 0 := by
    ext x
    rw [needle, pcoeff_apply]
    exact Finset.sum_congr rfl fun s hs => by simp [f, (node hs).1]
  simp only [he]
  exact sym_pcoeff hf _

end Needle

public lemma needle_isNeedle (K : Scale) {r : ℝ} (hr : 0 ≤ r) :
    K.IsNeedle r (K.needle r) where
  nonneg := hr
  support t ht := by
    have hb : K.Bd (-r) (1.2 * Needle.δ K r) :=
      ((K.const_bd (1.2 : ℝ)).mul (K.pow_mag (-r)).bd).mono (zero_add _).le
    exact hb.mono_left (by
      evt [ht]
      exact le_trans (Needle.needle_support K r ht) (le_abs_self _))
  sym := Needle.needle_sym K r
  compact := by evt []; exact Needle.needle_compact K r
  moment n := Needle.needle_moment_ev K r n

end

namespace Endpoint

open intervalIntegral
open Complex (I)
local notation "π" => Real.pi

@[expose] public def osc (B : ℝ) (H : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x : ℝ in 0..B, I * Complex.exp (I * x) * H (t + x)

private lemma osc_shift (B : ℝ) {H : ℝ → ℂ} (hc : Continuous H) (t : ℝ)
    (hz : ∀ x ∈ Set.Icc 0 π, H (B + (t + x)) = 0) :
    osc B H t + osc B H (t + π) = osc π H t := by
  let f (x : ℝ) := I * Complex.exp (I * x) * H (t + x)
  have hf : Continuous f := by fun_prop
  have he (x : ℝ) : I * Complex.exp (I * x) * H (t + π + x) = - f (π + x) := by
    dsimp [f]
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm I (π : ℂ), Complex.exp_pi_mul_I,
        add_assoc, neg_one_mul, mul_neg, neg_mul, neg_neg]
  have hb : (∫ x in B..π+B, f x) = 0 := by
    have e := integral_comp_add_left (a := 0) (b := π) f B
    rw [add_zero, add_comm B π] at e
    rw [← e]
    calc
      _ = ∫ _x : ℝ in 0..π, (0 : ℂ) := by
        apply integral_congr
        rw [Set.uIcc_of_le Real.pi_pos.le]
        intro x hx
        dsimp [f]
        rw [add_left_comm t, hz x hx, mul_zero]
      _ = 0 := by simp
  unfold osc
  simp only [he, integral_neg, integral_comp_add_left, add_zero]
  exact sub_eq_iff_eq_add.mpr (by
    change (∫ x in 0..B, f x) = (∫ x in 0..π, f x) + (∫ x in π..π+B, f x)
    rw [integral_add_adjacent_intervals (hf.intervalIntegrable ..) (hf.intervalIntegrable ..),
        ← integral_add_adjacent_intervals (hf.intervalIntegrable _ B)
          (hf.intervalIntegrable _ (π+B)),
        hb, add_zero])

private lemma osc_bound (B : ℝ) {H : ℝ → ℂ} (hc : Continuous H) (t : ℝ)
    (hz : ∀ x ∈ Set.Icc 0 π, H (B + (t + x)) = 0)
    {z : ℂ} {M : ℝ} (hm : ∀ x ∈ Set.Icc 0 π, ‖H (t + x) - z‖ ≤ M) :
    ‖osc B H t + osc B H (t + π) + 2 * z‖ ≤ M * π := by
  have h : osc π (fun _ => z) t = -(2 * z) := by
    rw [osc, integral_mul_const, integral_const_mul, integral_exp_mul_complex Complex.I_ne_zero,
        mul_comm I (π : ℂ), Complex.exp_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        mul_div_cancel₀ _ Complex.I_ne_zero]
    ring
  rw [osc_shift B hc t hz, ← neg_neg (2*z), ← h, ←sub_eq_add_neg, osc, osc, ← integral_sub]
  · conv => rhs; rhs; rw [← abs_of_pos Real.pi_pos]; rw [← sub_zero π]
    apply norm_integral_le_of_norm_le_const
    rw [Set.uIoc_of_le Real.pi_pos.le]
    intro x hx
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_I, Complex.norm_exp]
    simpa using hm x ⟨hx.1.le, hx.2⟩
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

variable {K : Scale} {b : ℝ}

/-- Oscillatory endpoint evaluation by arc rigidity, in frequency-scaled
units. Requires slow-amplitude modulation (`hp`, typically by translating
the integral argument), vanishing near the far end and closeness to constant
on subpower intervals at the near end. -/
public lemma endpoint {B : ℋ ℝ} {H : ℋ (ℝ → ℂ)}
    (hc : Ev (Continuous H))
    (hp : K.Plot .arc (osc B H))
    (hz : ∀ t : ℋ ℝ, K.Bd 0 t → Ev (H (B + t) = 0))
    {z : ℋ ℂ} (he : ∀ t : ℋ ℝ, K.Bd 0 t → K.Bd b (H t - z)) :
    K.Bd b (osc B H 0 + z) := by
  have hπ := K.const_bd π
  have ha (t : ℋ ℝ) (ht : K.Bd 0 t) :
      K.Bd b (osc B H t + osc B H (t+π) + 2*z) := by
    have hw (x : ℋ ℝ) (hx : Ev (x ∈ Set.Icc 0 π)) : K.Bd 0 (t+x) :=
      ht.add (hπ.mono_left (by
        evt [hx]
        rw [Real.norm_of_nonneg hx.1]
        exact le_trans hx.2 (le_abs_self _)))
    have hhz : Ev (∀ x ∈ Set.Icc 0 π, H (B + (t + x)) = 0) := by
      rw [Ev.forall_iff]
      intro x
      rw [Ev.imp_iff]
      intro hx
      exact hz _ (hw x hx)
    apply Bd.close
    intro d hd
    have hh : Ev (∀ x ∈ Set.Icc 0 π, ‖H (t + x) - z‖ ≤ K.val ^ d) :=
      Bd.uniform (x := fun x => H (t+x)-z) (p := fun x => x ∈ Set.Icc 0 π)
        (fun x hx => he _ (hw x hx)) d hd
    refine (((K.pow_mag d).bd.mul hπ).mono (add_zero d).le).mono_left ?_
    evt [hc, hhz, hh]
    exact le_trans (osc_bound B hc t hhz hh) (le_abs_self _)
  have hb (t : ℋ ℝ) (ht : K.Bd 0 t) :
      K.Bd b (osc B H (t + (π+π)) - osc B H t) := by
    refine ((ha (t+π) (ht.add hπ)).sub (ha t ht)).congr ?_
    evt []
    rw [add_assoc t]; abel
  have hd : K.Bd b (osc B H π - osc B H 0) :=
    (hp.period_bd (K.const_mag (add_pos Real.pi_pos Real.pi_pos).ne')
      le_rfl hb hπ).mono (sub_zero b).le
  refine ((((ha 0 Bd.zero).sub hd).mul (K.const_bd (1/2 : ℂ))).mono (add_zero b).le).congr ?_
  evt []
  rw [zero_add]; ring

end Endpoint

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
