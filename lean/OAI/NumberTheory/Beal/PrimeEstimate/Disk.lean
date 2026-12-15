/-
Compare Mathlib.Analysis.Complex.Harmonic.Analytic.
Differentiability after isExactOn_ball.

Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives

/-! # Local logarithmic derivative bounds

Classical ingredients of the de la Vallée Poussin argument. We can get a
one-sided bound, saving the contribution of any one nearby zero, by an induction:
divide off the zero; the disk norm / value-at-center ratio drops by a factor ≥2.
When there are no zeros nearby, just use Borel–Carathéodory on a log.
-/

noncomputable section

open Complex Metric

namespace OAI.NumberTheory.Beal.PrimeEstimate

variable {f : ℂ → ℂ} {c : ℂ} {R L : ℝ}

/-- Full derivative bound in the zero-free case. -/
public theorem disk_free (hR : 0 < R) (hL : 0 < L)
    (hf : DifferentiableOn ℂ f (ball c R)) (hn : ∀ z ∈ ball c R, f z ≠ 0)
    (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ Real.exp L * ‖f c‖)
    {z : ℂ} (hz : dist z c ≤ R/4) :
    ‖logDeriv f z‖ ≤ 16 * L / R := by
  have hc : c ∈ ball c R := mem_ball_self hR
  have hd : DifferentiableOn ℂ (logDeriv f) (ball c R) :=
    (hf.deriv isOpen_ball).div hf hn
  obtain ⟨g,hc0,hg⟩ := hd.isExactOn_ball.with_val_at c 0
  have hgd : DifferentiableOn ℂ g (ball c R) :=
    fun w hw => (hg w hw).differentiableAt.differentiableWithinAt
  have hlog : Set.EqOn (logDeriv f) (logDeriv (fun w => exp (g w))) (ball c R) := by
    intro w hw
    symm
    rw [logDeriv_apply,(hg w hw).cexp.deriv]
    exact mul_div_cancel_left₀ _ (exp_ne_zero _)
  obtain ⟨a,ha,he⟩ := (logDeriv_eqOn_iff hf hgd.cexp isOpen_ball
    (convex_ball ..).isPreconnected (fun _ _ => exp_ne_zero _) hn).mp hlog
  have hre (w : ℂ) (hw : w ∈ ball c R) : (g w).re ≤ L := by
    have h := hb w hw
    rw [he hw,he hc] at h
    simp only [Pi.smul_apply, smul_eq_mul, hc0, exp_zero, mul_one, norm_mul, norm_exp] at h
    rw [mul_comm (Real.exp L)] at h
    exact Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ (norm_pos_iff.mpr ha)).mp h)
  have hsub : ball z (R/4) ⊆ ball c R :=
    fun w hw => mem_ball.mpr (by linarith [mem_ball.mp hw,dist_triangle w z c])
  have hz' : z ∈ ball z (R/4) := mem_ball_self (by positivity)
  have hnorm (w : ℂ) (hw : w ∈ ball z (R/4)) : ‖g w‖ ≤ 2*L := by
    have hw' : ‖w-c‖ < R/2 := by
      rw [← dist_eq_norm_sub]
      linarith [mem_ball.mp hw,dist_triangle w z c]
    have hm : Set.MapsTo (· + c) (ball 0 R) (ball c R) := by
      intro u hu
      simpa [mem_ball,dist_eq_norm_sub] using hu
    have hh := borelCaratheodory_zero hL
      (hgd.comp (by fun_prop) hm) (fun u hu => hre _ (hm hu)) hR
      (show w-c ∈ ball 0 R from mem_ball_zero_iff.mpr (by linarith)) (by simpa)
    rw [Function.comp_apply,sub_add_cancel] at hh
    exact hh.trans ((div_le_iff₀ (by linarith)).mpr
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  rw [← (hg z (hsub hz')).deriv, show 16 * L / R = 4 * L / (R/4) by field_simp; ring]
  apply norm_deriv_le_div_of_mapsTo_ball (hgd.mono hsub) _ (by positivity)
  intro w hw
  rw [mem_closedBall, dist_eq_norm_sub]
  linarith [hnorm z hz', hnorm w hw, norm_sub_le (g w) (g z)]

lemma peel_bound (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R))
    {m : ℝ} (hm : 0 < m) (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ m * ‖f c‖)
    {ρ : ℂ} (hr : ρ ∈ ball c (R/4)) (h0 : f ρ = 0) :
    ∀ z ∈ ball c R, ‖dslope f ρ z‖ ≤ (m/2) * ‖dslope f ρ c‖ := by
  intro z hz
  have hn (w : ℂ) : ‖f w‖ = dist w ρ * ‖dslope f ρ w‖ := by
    rw [dist_eq_norm_sub, ← norm_smul, sub_smul_dslope, h0, sub_zero]
  have hr := mem_ball.mp hr
  calc
    _ ≤ m * ‖f c‖ / (R/2) := by
      by_cases h : z ∈ ball ρ (R/2)
      · have hsub : ball ρ (R/2) ⊆ ball c R :=
          fun w hw => mem_ball.mpr (by linarith [mem_ball.mp hw,dist_triangle w ρ c])
        refine norm_dslope_le_div_of_mapsTo_ball (hf.mono hsub) ?_ h
        intro w hw
        rw [mem_closedBall,h0,dist_zero_right]
        exact hb w (hsub hw)
      · rw [le_div_iff₀ (by positivity),mul_comm]
        refine (mul_le_mul_of_nonneg_right (not_lt.mp (mt mem_ball.mpr h)) (norm_nonneg _)).trans ?_
        rw [← hn]
        exact hb z hz
    _ ≤ m * ((R/4) * ‖dslope f ρ c‖) / (R/2) := by
      rw [hn,dist_comm]
      gcongr
    _ = _ := by field_simp; ring

/-- The real part bound, with a saving for any given nearby zero. -/
public theorem disk_lower (hR : 0 < R) (hL : 0 < L)
    (hf : DifferentiableOn ℂ f (ball c R)) (hc : f c ≠ 0)
    (hl : ∀ z ∈ ball c R, f z = 0 → z.re ≤ c.re)
    (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ Real.exp L * ‖f c‖) :
    -(64 * L / R) ≤ (logDeriv f c).re ∧
      ∀ ρ ∈ ball c (R/4), f ρ = 0 →
      (1 / (c-ρ)).re - 64 * L / R ≤ (logDeriv f c).re := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Real.exp L) (by norm_num : (1:ℝ) < 2)
  have hm : 0 < Real.exp L := Real.exp_pos _
  generalize he : Real.exp L = m at hn hb hm
  replace he := he.symm.le
  have hsub : ball c (R/4) ⊆ ball c R := ball_subset_ball (by linarith)
  induction n generalizing f m with
  | zero =>
    have hh := hb c (mem_ball_self hR)
    rw [pow_zero] at hn
    exact (not_lt_of_ge hh (mul_lt_of_lt_one_left (norm_pos_iff.mpr hc) hn)).elim
  | succ n ih =>
    have bonus (ρ : ℂ) (hr : ρ ∈ ball c (R/4)) (h0 : f ρ = 0) :
        (1 / (c-ρ)).re - 64 * L / R ≤ (logDeriv f c).re := by
      let g := dslope f ρ
      have hprod (w) : (w-ρ) * g w = f w := by
        simpa [h0] using sub_smul_dslope f ρ w
      obtain ⟨hc₁,hc₂⟩ := mul_ne_zero_iff.mp (show (c-ρ) * g c ≠ 0 by rw [hprod]; exact hc)
      have hg : DifferentiableOn ℂ g (ball c R) :=
        (differentiableOn_dslope (isOpen_ball.mem_nhds (hsub hr))).mpr hf
      have hgl (z) (hz : z ∈ ball c R) (h : g z = 0) : z.re ≤ c.re :=
        hl z hz (by rw [← hprod,h,mul_zero])
      rw [pow_succ] at hn
      have hg' := (ih hg hc₂ hgl (m/2) (by linarith)
        (peel_bound hR hf hm hb hr h0) (by positivity) (by linarith)).1
      have heq := logDeriv_mul (f := fun w => w-ρ) c hc₁ hc₂ (by fun_prop)
        (hg.differentiableAt (ball_mem_nhds c hR))
      rw [show (fun w => w - ρ) * g = f from funext hprod] at heq
      rw [heq,add_re,logDeriv_apply,deriv_sub_const,deriv_id'']
      exact add_le_add le_rfl hg'
    refine ⟨?_,bonus⟩
    by_cases hnz : ∀ z ∈ ball c (R/4), f z ≠ 0
    · have h := disk_free (by positivity) hL (hf.mono hsub) hnz
        (fun z hz => (hb z (hsub hz)).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
        (z := c) (by rw [dist_self]; positivity)
      rw [show 64*L/R = 16*L/(R/4) by field_simp; ring]
      exact (abs_le.mp ((abs_re_le_norm _).trans h)).1
    · push Not at hnz
      obtain ⟨ρ,hr,h0⟩ := hnz
      refine le_trans ?_ (bonus ρ hr h0)
      suffices 0 ≤ (1 / (c-ρ)).re by linarith
      rw [one_div,inv_re,sub_re]
      exact div_nonneg (sub_nonneg.mpr (hl ρ (hsub hr) h0)) (normSq_nonneg _)

end OAI.NumberTheory.Beal.PrimeEstimate
