module

public import OAI.NumberTheory.Langlands.EulerData.ZetaReg.Reg
public import OAI.NumberTheory.Langlands.EulerData.ZetaReg.Lerch
public import OAI.NumberTheory.Langlands.EulerData.SecondTest

/-!
# Regularization of the local side of the Mellin trace

With a test as in P3, we regularize the negated, scaled trace (`reg_local`).
The prime contribution is entire, with derivative at zero from the logarithm
of the Euler product; the archimedean contribution precisely gives Hurwitz
zeta functions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Set Filter Complex MeasureTheory
open scoped Topology Real ComplexConjugate

open ZetaReg

namespace Mellin

open Analysis.Langlands

/-- Scalar multiplying the Mellin trace. -/
def pref (u : ℂ) : ℂ := (2*π : ℂ)^u * (Gamma u)⁻¹

variable {s u z : ℂ}

lemma diff_pref : Differentiable ℂ pref :=
  (differentiable_const _ |>.cpow differentiable_id
    (fun _ ↦ by left; simp; positivity)).mul differentiable_one_div_Gamma

lemma pref_zero : pref 0 = 0 := by simp [pref]

lemma deriv_pref_zero : deriv pref 0 = 1 := by
  let h (u : ℂ) := (2*π : ℂ)^u * (Gamma (u+1))⁻¹
  have e : pref = fun u ↦ u * h u := by
    ext u
    rw [pref]
    have hg := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one u
    rw [hg]
    unfold h
    ring
  have hd : DifferentiableAt ℂ h 0 := by
    unfold h
    simp_rw [cpow_def_of_ne_zero tau_ne]
    apply DifferentiableAt.mul (by fun_prop)
    exact (differentiable_one_div_Gamma.comp (differentiable_id.add_const _)) _
  rw [e, deriv_fun_mul (show DifferentiableAt ℂ (fun u : ℂ ↦ u) 0 from differentiableAt_id) hd]
  simp [h]

lemma pref_ne (hu : 0 < u.re) : pref u ≠ 0 :=
  mul_ne_zero (cpow_ne_zero_iff.mpr (.inl tau_ne))
    (inv_ne_zero (Gamma_ne_zero_of_re_pos hu))

lemma pref_mul (hu : 0 < u.re) (x : ℂ) :
    pref u * (x ^ (-u) * Gamma u) = (x / (2*π)) ^ (-u) := by
  have hn := norm_power x u (show 0 < 2*π by positivity)
  push_cast at hn
  rw [hn, pref]
  field_simp [Gamma_ne_zero_of_re_pos hu]

lemma pref_laplace (hs : z.re < s.re) (hu : 0 < u.re) :
    pref u * laplace (test s u) (z-1/2) = freq s z ^ (-u) := by
  rw [laplace_test hs hu, pref_mul hu, freq]

lemma reg_arch {μ : ℂ} (h : 0 < (s+μ).re) :
    Reg (fun u ↦ -(pref u * archDist μ (test s u)))
      (fun u ↦ -((π : ℂ)^u * hurwitzNum ((s+μ)/2) u)) (-π)
      ((s+μ)/2 - 1/2) ((Real.sqrt 2 : ℂ)⁻¹ * Gammaℝ (s+μ)) := by
  obtain ⟨hg,h1,h0,hd⟩ := lerch_normalized (s+μ) h
  have hr := hg.reg.neg
  beta_reduce at h1
  rw [h1, h0, neg_sub, hd] at hr
  refine hr.congr (fun u hu ↦ ?_)
  rw [arch_test, zseries]
  congr 1
  refine HasSum.tsum_eq (((hasSum_gammaBose (s := u) (by linarith) h).mul_left (pref u))
    |>.congr_fun (fun n ↦ ?_))
  rw [Nat.cast_one, one_mul, pref_mul (by linarith)]

variable {K : Type} [Field K] [NumberField K] {D : EulerData K}

def primeSeries (D : EulerData K) (s u : ℂ) : ℂ :=
  ∑' p, D.logTerm s p * (primeTimeK p : ℂ)^u

private lemma prime_seriesAt (hD : D.Tempered) (hs : 1 < s.re) (u : ℂ) :
    SeriesAt (fun p v ↦ D.logTerm s p * (primeTimeK p : ℂ)^v) u := by
  have hs' : 0 + 1 < s.re := by linarith
  obtain ⟨b, hb⟩ := exists_gt u.re
  refine seriesAt (Eventually.of_forall ?_) ((isOpen_lt continuous_re continuous_const).mem_nhds hb)
    (hD.growth.summable_rpow_norm_logTerm hs' b) ?_
  · intro y p
    have hn : (primeTimeK p : ℂ) ≠ 0 := by exact_mod_cast (primeTimeK_pos p).ne'
    simp only [cpow_def_of_ne_zero hn]
    fun_prop
  · filter_upwards [(tendsto_primeTimeK (K := K)).eventually (eventually_ge_atTop 1)] with p hp v hv
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (primeTimeK_pos p), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hp (le_of_lt hv)) (norm_nonneg _)

lemma primeSeries_spec (hD : D.Tempered) (hs : 1 < s.re) (u : ℂ) :
    HasSum (fun p ↦ D.logTerm s p * (primeTimeK p : ℂ)^u) (primeSeries D s u) ∧
    AnalyticAt ℂ (primeSeries D s) u :=
  ⟨(prime_seriesAt hD hs u).hasSum, (prime_seriesAt hD hs u).analytic⟩

lemma reg_prime (hD : D.Tempered) (hs : 1 < s.re) :
    Reg (fun u ↦ -(pref u * ∑' p, D.primeTerm (test s u) p))
      (entireNum (fun u ↦ -(pref u * primeSeries D s u)))
      0 0 (D.eulerProduct s) := by
  simp_rw [primeTerm_test]
  let P := primeSeries D s
  have hs' : 0 + 1 < s.re := by linarith
  have hp : Differentiable ℂ P := fun u ↦ (primeSeries_spec hD hs u).2.differentiableAt
  have h0 : P 0 = D.logEuler s := by simp [P, logEuler, primeSeries]
  have hr := reg_entire (f := fun u ↦ -(pref u * P u)) (diff_pref.mul hp).neg
  have hd := ((diff_pref 0).hasDerivAt.mul (hp 0).hasDerivAt).neg.deriv
  change deriv (fun u ↦ -(pref u * P u)) 0 = _ at hd
  rw [hd, pref_zero, deriv_pref_zero, h0] at hr
  rw [hD.growth.eulerProduct_eq hs']
  simpa [P, primeSeries] using hr

def residue (D : EulerData K) : ℝ := D.shifts.card * -π

def value (D : EulerData K) (s : ℂ) : ℂ :=
  (D.shifts.map (fun μ ↦ (s+μ)/2 - 1/2)).sum

/-- Right hand side of P3's Mellin formula, as numerator (for denominator `u-1`). -/
def numerator (D : EulerData K) (s u : ℂ) : ℂ :=
  (D.shifts.map (fun μ ↦ -((π : ℂ)^u * hurwitzNum ((s+μ)/2) u))).sum +
    (u-1) * (-(pref u * primeSeries D s u))

lemma reg_local (hD : D.Tempered) (hs : 1 < s.re) :
    Reg (fun u ↦ pref u * (-D.trace (test s u))) (numerator D s) (residue D) (value D s)
      (D.determinantConstant * D.archFactor s * D.eulerProduct s) := by
  have ha := reg_multiset (M := D.shifts) (f := fun μ u ↦ -(pref u * archDist μ (test s u)))
    (fun μ hμ ↦ reg_arch (by rw [add_re]; linarith [hD.shifts_nonneg μ hμ]))
  have hr := ha.add (reg_prime hD hs)
  rw [add_zero, add_zero, Multiset.prod_map_mul,
    ← archFactor_apply] at hr
  have hdc : (D.shifts.map (fun _ ↦ (Real.sqrt 2 : ℂ)⁻¹)).prod = D.determinantConstant := by
    simp [determinantConstant]
  have hrs : (D.shifts.map (fun _ ↦ (-(π : ℂ)))).sum = residue D := by simp [residue]
  rw [hdc, hrs] at hr
  refine hr.congr (fun u _ ↦ ?_)
  rw [Multiset.sum_map_neg, Multiset.sum_map_mul_left, trace_test]
  ring

end Mellin
end OAI.NumberTheory.Langlands.EulerData
