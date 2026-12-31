module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import OAI.NumberTheory.Langlands.EulerData.ZetaReg.ShiftFamily

/-!
# Lerch formula for the Hurwitz determinant

In `lerch` and `lerch_normalized`, the second (shift) argument of Hurwitz
zeta may be complex with positive real part. We deduce this formula by
applying `SequenceHyp.shift` to the Riemann zeta function and using the
gamma product.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Set Filter Complex
open scoped Topology Real

namespace ZetaReg

open Canonical

private def succSeq (n : ℕ) : ℂ := n + 1

private lemma hyp_succ : SequenceHyp (fun _ ↦ 1) succSeq where
  ne i _ := by unfold succSeq; exact_mod_cast i.succ_ne_zero
  re i _ := by simp [succSeq]; positivity
  count := by
    intro a ha
    have h : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-a)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine ((summable_nat_add_iff 2).mpr h).congr (fun n ↦ ?_)
    rw [succSeq, ← Nat.cast_add_one, norm_natCast]
    push_cast
    rw [one_mul]
    congr 1
    ring

private lemma zeta_one {u : ℂ} (hu : u ≠ 1) :
    zeta riemannZeta₁ u = riemannZeta u := by
  rw [riemannZeta_eq_inv_sub_mul hu, zeta, div_eq_mul_inv, mul_comm]

private lemma hasZeta_one : HasZeta (fun _ ↦ 1) succSeq riemannZeta₁ where
  diff := differentiable_riemannZeta₁
  hasSum u hu := by
    rw [zeta_one (sub_ne_zero.mp (one_sub_ne hu)),
      zeta_eq_tsum_one_div_nat_add_one_cpow hu]
    simpa [succSeq, cpow_neg] using (hyp_succ.series hu).hasSum

private lemma det_one : det riemannZeta₁ = exp (log (2*π) / 2) := by
  have e : zeta riemannZeta₁ =ᶠ[𝓝 0] riemannZeta :=
    (eventually_ne_nhds zero_ne_one).mono (fun _ h ↦ zeta_one h)
  rw [det, e.deriv_eq, deriv_riemannZeta_zero, neg_div, neg_neg]

private lemma partial_canon (w : ℂ) (n : ℕ) :
    ∏ i ∈ Finset.range n, factor (succSeq i) (-w) =
      (∏ i ∈ Finset.range n, (w + (i + 1))) / n.factorial *
        exp (-w * harmonic n) := by
  have he (i : ℕ) : factor (succSeq i) (-w) =
      (w + (i + 1)) / (i + 1) * exp (-w * (i + 1 : ℂ)⁻¹) := by
    have hi : succSeq i ≠ 0 := hyp_succ.ne _ one_ne_zero
    rw [factor, ite_eq_right hi, neg_div, sub_neg_eq_add, succSeq, add_div,
      div_self (show (i+1 : ℂ) ≠ 0 from hi), add_comm 1, neg_mul, div_eq_mul_inv]
  simp_rw [he]
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, ← exp_sum, ← Finset.mul_sum,
    Nat.factorial_eq_prod_range_add_one, harmonic]
  push_cast
  rfl

private lemma partial_eq (w : ℂ) (hw : w ≠ 0)
    (hne : ∀ i, succSeq i + w ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    w * GammaSeq w n * ∏ i ∈ Finset.range n, factor (succSeq i) (-w) =
      exp (-w * ((harmonic n : ℂ) - log n)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hp : ∏ i ∈ Finset.range n, (w + (i + 1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [add_comm]
    exact hne i
  have nf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [GammaSeq, partial_canon, Finset.prod_range_succ', cpow_def_of_ne_zero hn']
  push_cast
  rw [add_zero,
    show -w * ((harmonic n : ℂ) - log n) = log n * w + -w * harmonic n by ring, exp_add]
  field_simp

private lemma gamma_mul_canon (w : ℂ) (hne : ∀ i, succSeq i + w ≠ 0) :
    Gamma (w+1) * canon (fun _ ↦ 1) succSeq (-w) =
      exp (-w * Real.eulerMascheroniConstant) := by
  have hp := (hyp_succ.count (by norm_num)).hasProd (-w)
  simp only [pow_one] at hp
  by_cases hw : w = 0
  · subst w
    have h (i : ℕ) : factor (succSeq i) (-0) = 1 := by
      simp [factor, hyp_succ.ne i one_ne_zero]
    simp_rw [h] at hp
    rw [← hp.tprod_eq]
    simp
  rw [Gamma_add_one w hw]
  apply tendsto_nhds_unique
    ((tendsto_const_nhds.mul (GammaSeq_tendsto_Gamma w)).mul hp.tendsto_prod_nat)
  have h := (Real.tendsto_harmonic_sub_log.ofReal.const_mul (-w)).cexp
  apply h.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [partial_eq w hw hne n hn, ofReal_sub, ofReal_log (by positivity)]
  push_cast
  rfl

/-- Hurwitz zeta at zero and Lerch's formula. -/
lemma lerch (z : ℂ) (hz : 0 < z.re) :
    ∃ g, HasZeta (fun _ ↦ 1) (fun n : ℕ ↦ z+n) g ∧
      g 1 = 1 ∧ zeta g 0 = 1/2 - z ∧
      det g = exp (log (2*π)/2) / Gamma z := by
  let w := z - 1
  have e (i : ℕ) : succSeq i + w = z+i := by unfold succSeq w; ring
  have hne (i : ℕ) : succSeq i + w ≠ 0 := by
    rw [e]
    apply ne_of_apply_ne re
    simp
    positivity
  obtain ⟨hg, h1, h0, hd⟩ := hyp_succ.shift hasZeta_one (fun i _ ↦ hne i)
  rw [funext e] at hg
  rw [riemannZeta₁_one] at h0 h1
  refine ⟨_, hg, h1, ?_, ?_⟩
  · rw [h0, zeta_one zero_ne_one, riemannZeta_zero]
    unfold w
    ring
  · rw [hd, det_one, deriv_riemannZeta₁_one, eq_div_iff (Gamma_ne_zero_of_re_pos hz),
      mul_assoc, mul_comm _ (Gamma z)]
    have eq := gamma_mul_canon w hne
    rw [show w+1 = z from sub_add_cancel ..] at eq
    rw [eq, mul_assoc, ← exp_add, neg_mul, add_neg_cancel, exp_zero, mul_one]

lemma norm_power (x u : ℂ) {c : ℝ} (hc : 0 < c) :
    (x/c) ^ (-u) = (c : ℂ) ^ u * x ^ (-u) := by
  by_cases hx : x = 0
  · subst x
    by_cases hu : u = 0 <;> simp [hu]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [cpow_def_of_ne_zero (div_ne_zero hx hc'), cpow_def_of_ne_zero hc',
    cpow_def_of_ne_zero hx, div_eq_mul_inv, ← ofReal_inv,
    log_mul_ofReal _ (by positivity) _ hx, Real.log_inv, ofReal_neg,
    ofReal_log hc.le, add_mul, neg_mul_neg, exp_add]

/-- Numerator `(u-1)ζ(u,a)` (used for `0 < a.re`). -/
@[no_expose] def hurwitzNum (a : ℂ) : ℂ → ℂ :=
  if h : 0 < a.re then (lerch a h).choose else 0

lemma hurwitzNum_spec (z : ℂ) (hz : 0 < z.re) :
    HasZeta (fun _ ↦ 1) (fun n : ℕ ↦ z+n) (hurwitzNum z) ∧
      hurwitzNum z 1 = 1 ∧ zeta (hurwitzNum z) 0 = 1/2 - z ∧
      det (hurwitzNum z) = exp (log (2*π)/2) / Gamma z := by
  rw [hurwitzNum, dite_eq_left hz]
  exact (lerch z hz).choose_spec

lemma lerch_normalized (z : ℂ) (hz : 0 < z.re) :
    let g := fun u ↦ (π : ℂ) ^ u * hurwitzNum (z/2) u
    HasZeta (fun _ ↦ 1) (fun n : ℕ ↦ (z+2*n)/(2*π)) g ∧
      g 1 = π ∧ zeta g 0 = 1/2 - z/2 ∧
      (det g)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ * Gammaℝ z := by
  have hz' : 0 < (z/2).re := by simp [hz]
  generalize hf : hurwitzNum (z/2) = f
  have h := hurwitzNum_spec (z/2) hz'
  rw [hf] at h
  obtain ⟨hf, f1, f0, fd⟩ := h
  intro g
  have he : zeta g = fun u ↦ (π : ℂ) ^ u * zeta f u := by
    ext u : 1
    exact mul_div_assoc _ _ _
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨⟨?_, ?_⟩, by simp [g, f1], by simp [he, f0], ?_⟩
  · unfold g
    simp_rw [cpow_def_of_ne_zero hπ]
    exact Differentiable.mul (by fun_prop) hf.diff
  · intro u hu
    rw [he]
    refine ((hf.hasSum _ hu).mul_left _).congr_fun (fun n ↦ ?_)
    rw [Nat.cast_one, one_mul, one_mul,
      show (z+2*n)/(2*π) = (z/2+n)/π by field_simp,
      norm_power _ _ Real.pi_pos]
  · have hd : HasDerivAt (fun u : ℂ ↦ (π : ℂ)^u) (log π) 0 := by
      simp_rw [cpow_def_of_ne_zero hπ]
      simpa using ((hasDerivAt_id' (0:ℂ)).const_mul (log π)).cexp
    rw [det, he, (hd.fun_mul (diff_zeta_zero hf.diff).hasDerivAt).deriv,
        cpow_zero, one_mul, neg_add, exp_add, ← det, fd, f0]
    have hs : (Real.sqrt 2 : ℂ) = exp (log 2 / 2) := by
      have h := (Real.exp_log (show 0 < Real.sqrt 2 by positivity)).symm
      rw [Real.log_sqrt (by norm_num)] at h
      conv_lhs => rw [h, ofReal_exp, ofReal_div, ofReal_log (by norm_num), ofReal_ofNat]
    rw [← mul_div_assoc, inv_div, div_eq_mul_inv, ← exp_add, ← exp_neg,
      log_mul_ofReal _ Real.pi_pos _ (by norm_num), ofReal_log Real.pi_pos.le,
      hs, Gammaℝ, cpow_def_of_ne_zero hπ,
      ← mul_assoc, ← exp_neg, ← exp_add, mul_comm (Gamma _)]
    congr 2
    ring

end ZetaReg
end OAI.NumberTheory.Langlands.EulerData
