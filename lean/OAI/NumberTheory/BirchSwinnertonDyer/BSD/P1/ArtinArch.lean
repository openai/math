module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.MeromorphicBasic

/-!
# Analytic properties of the completing factor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Complex
open scoped ComplexConjugate

variable (p q : ℕ) (c : ℝ) {s : ℂ}

private lemma add_one_pos (hs : 0 < s.re) : 0 < (s+1).re := by simp; linarith

theorem arch_ne (hs : 0 < s.re) : arch p q c s ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs)))
    (pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos (add_one_pos hs)))

theorem differentiable_inv_arch : Differentiable ℂ fun s => (arch p q c s)⁻¹ := by
  simp_rw [arch, mul_inv, ← inv_pow, ← exp_neg]
  exact ((by fun_prop : Differentiable ℂ fun s : ℂ => exp (-(s*c/2))).mul
    (differentiable_Gammaℝ_inv.pow p)).mul
    ((differentiable_Gammaℝ_inv.pow q).comp (differentiable_id.add_const _))

/-- The reciprocal as meromorphic function. -/
def invArch : MFunc :=
  .ofEntire _ (fun _ => (differentiable_inv_arch p q c).analyticAt _)
    ⟨1, inv_ne_zero (arch_ne p q c (by simp))⟩

@[simp] theorem invArch_apply (s : ℂ) : invArch p q c s = (arch p q c s)⁻¹ := rfl

theorem ord_invArch (hs : 0 < s.re) : (invArch p q c).ord s = 0 :=
  MFunc.ord_zero.mpr (inv_ne_zero (arch_ne p q c hs))

theorem arch_conj (s : ℂ) : arch p q c (conj s) = conj (arch p q c s) := by
  have hg (z : ℂ) : Gammaℝ (conj z) = conj (Gammaℝ z) := by
    have h := cpow_conj (Real.pi : ℂ) (-z/2)
      (by rw [arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne)
    simp [map_ofNat] at h
    simp [Gammaℝ, map_ofNat, h, ← Gamma_conj]
  simp [arch, map_ofNat, ← exp_conj, ← hg]

theorem arch_analytic (hs : 0 < s.re) : AnalyticAt ℂ (arch p q c) s := by
  rw [← inv_inv (arch p q c)]
  exact ((differentiable_inv_arch p q c).analyticAt s).inv (inv_ne_zero (arch_ne p q c hs))

private theorem gamma_analytic (hs : 0 < s.re) : AnalyticAt ℂ Gammaℝ s := by
  rw [← inv_inv Gammaℝ]
  exact (differentiable_Gammaℝ_inv.analyticAt s).inv
    (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))

theorem archLD_analytic (hs : 0 < s.re) : AnalyticAt ℂ (archLD p q c) s := by
  have h (z : ℂ) (hz : 0 < z.re) : AnalyticAt ℂ (logDeriv Gammaℝ) z :=
    (gamma_analytic hz).deriv.div (gamma_analytic hz) (Gammaℝ_ne_zero_of_re_pos hz)
  exact (analyticAt_const.add (analyticAt_const.mul (h s hs))).add
    (analyticAt_const.mul ((h _ (add_one_pos hs)).comp (f := fun z => z+1) (analyticAt_id.add analyticAt_const)))

theorem logDeriv_arch (hs : 0 < s.re) :
    logDeriv (arch p q c) s = archLD p q c s := by
  let g (z : ℂ) := z * (c : ℂ) / 2
  let t (z : ℂ) := z + 1
  have dg : DifferentiableAt ℂ g s := by unfold g; fun_prop
  have dt : DifferentiableAt ℂ t s := by unfold t; fun_prop
  have de := (differentiable_exp _).comp s dg
  have dp := (gamma_analytic hs).differentiableAt
  have dq := (gamma_analytic (show 0 < (t s).re from add_one_pos hs)).differentiableAt
  change logDeriv (fun z => (exp ∘ g) z * Gammaℝ z ^ p * (Gammaℝ ∘ t) z ^ q) _ = _
  have ne : (exp ∘ g) s ≠ 0 := exp_ne_zero _
  have np : Gammaℝ s ^ p ≠ 0 := pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos hs)
  have nq : (Gammaℝ ∘ t) s ^ q ≠ 0 := pow_ne_zero _ (Gammaℝ_ne_zero_of_re_pos (add_one_pos hs))
  rw [logDeriv_fun_mul (f := fun z => (exp ∘ g) z * Gammaℝ z ^ p)
    (g := fun z => (Gammaℝ ∘ t) z ^ q) s _ _ (de.mul (dp.pow p)) ((dq.comp s dt).pow q),
    logDeriv_fun_mul (f := exp ∘ g) (g := fun z => Gammaℝ z ^ p) s ne np de (dp.pow p), logDeriv_fun_pow dp, logDeriv_fun_pow (dq.comp s dt),
    logDeriv_comp dq dt, logDeriv_comp (differentiable_exp _) dg, logDeriv_exp]
  · simp [g,t,archLD]
  · exact mul_ne_zero ne np
  · exact nq

variable {p q c} {ι : Type*} [Fintype ι]

lemma pow_combo {z : ℂ} (hz : z ≠ 0) {v : ι → ℕ} {n : ι → ℤ}
    (h : (p : ℤ) = ∑ i, n i * v i) :
    z ^ p = ∏ i, (z ^ v i)^n i := by
  classical
  rw [← zpow_natCast, h]
  generalize (Finset.univ : Finset ι) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ hz, ih, zpow_mul', zpow_natCast]

theorem arch_combo {P Q : ι → ℕ} {C : ι → ℝ} {n : ι → ℤ}
    (hp : (p : ℤ) = ∑ i, n i * P i)
    (hq : (q : ℤ) = ∑ i, n i * Q i)
    (hc : c = ∑ i, (n i : ℝ) * C i)
    (hs : 0 < s.re) :
    arch p q c s = ∏ i, arch (P i) (Q i) (C i) s ^ n i := by
  have he : exp (s * c / 2) = ∏ i, exp (s * C i / 2) ^ n i := by
    simp_rw [← exp_int_mul, ← exp_sum, hc]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [arch, he, pow_combo (Gammaℝ_ne_zero_of_re_pos hs) hp,
    pow_combo (Gammaℝ_ne_zero_of_re_pos (add_one_pos hs)) hq]
  simp [arch, mul_zpow, Finset.prod_mul_distrib]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
