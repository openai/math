module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page.TC

/-!
# Triangle substitution
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page

open Complex Filter Set Topology
open scoped ComplexOrder
open Polynomial

variable {f : ℂ → ℂ}

private theorem tc_poly (p : ℂ[X]) (n : ℕ) :
    tc (fun z => p.eval z) n = p.coeff n := by
  induction n generalizing p with
  | zero => simp [tc_zero, coeff_zero_eq_eval_zero]
  | succ n ih =>
    rw [tc_succ, show deriv (fun z => p.eval z) = fun z => (derivative p).eval z from
      funext fun z => (p.hasDerivAt z).deriv, ih, coeff_derivative]
    field_simp

private theorem split (hf : AnalyticAt ℂ f 0) :
    ∃ g, AnalyticAt ℂ g 0 ∧ (∀ z, f z = f 0 + z * g z) ∧ ∀ n, tc f (n+1) = tc g n := by
  have h := (isOpen_analyticAt ℂ f).mem_nhds hf
  have hg : AnalyticAt ℂ (dslope f 0) 0 := by
    apply DifferentiableOn.analyticAt _ h
    exact (differentiableOn_dslope h).mpr (fun _ (hz : AnalyticAt ..) =>
      hz.differentiableAt.differentiableWithinAt)
  have e (z : ℂ) : f z = f 0 + z * dslope f 0 z := by
    have := sub_smul_dslope f 0 z
    rw [sub_zero,smul_eq_mul] at this
    rw [this]; ring
  refine ⟨_,hg,e, fun n => ?_⟩
  conv_lhs => rw [funext e]
  rw [tc_add analyticAt_const (by fun_prop), tc_const, tc_shift hg]
  simp

private theorem triangle_aux (r p : ℂ[X]) (n : ℕ) (hf : AnalyticAt ℂ f 0) :
    tc (fun z => p.eval z * f ((X*r).eval z)) n =
      ∑ j ∈ Finset.range (n+1), tc f j * (p * (X*r)^j).coeff n := by
  induction n generalizing p f with
  | zero => simp [tc_zero, coeff_zero_eq_eval_zero, mul_comm]
  | succ n ih =>
    obtain ⟨g,hg,e,ec⟩ := split hf
    have an : AnalyticAt ℂ (fun z => (p*r).eval z * g ((X*r).eval z)) 0 :=
      ((p*r).differentiable.analyticAt _).mul
        ((show AnalyticAt ℂ g ((X*r).eval 0) by simpa).comp ((X*r).differentiable.analyticAt _))
    have he : (fun z => p.eval z * f ((X*r).eval z)) =
        fun z => z * ((p*r).eval z * g ((X*r).eval z)) + f 0 * p.eval z := by
      ext z; rw [e]; simp only [eval_mul, eval_X]; ring
    rw [he,
      tc_add _ _, tc_shift an, tc_const_mul, tc_poly, ih (p*r) hg,
      Finset.sum_range_succ' _ (n+1), tc_zero, pow_zero, mul_one]
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ec, show p * (X*r)^(j+1) = X * (p*r * (X*r)^j) by ring, coeff_X_mul]
    · exact analyticAt_id.mul an
    · exact analyticAt_const.mul (p.differentiable.analyticAt _)

def root (z : ℂ) := (1-z)^((1:ℂ)/2)

theorem root_zero : root 0 = 1 := by simp [root]

theorem root_sq (z : ℂ) : root z ^ 2 = 1-z := by
  unfold root
  rw [← cpow_nat_mul]; norm_num

theorem root_unit : UnitG root := by
  constructor
  · rw [root_zero]; exact one_pos
  · unfold root; fun_prop (disch := simp)

private theorem root_substitution :
    (fun z => root (2*z-z^2)) =ᶠ[𝓝 0] fun z => 1-z := by
  have hc : ContinuousAt (fun z => root (2*z-z^2) + (1-z)) 0 :=
    (ContinuousAt.comp (f := fun z => 2*z-z^2) (g := root)
      (by simpa using root_unit.analytic.continuousAt)
      (by fun_prop)).add (by fun_prop)
  filter_upwards [hc.eventually_ne (show _ ≠ 0 by norm_num [root_zero])] with z hz
  have h : root (2*z-z^2)^2 - (1-z)^2 = 0 := by rw [root_sq]; ring
  rwa [sq_sub_sq, mul_eq_zero, or_iff_right hz, sub_eq_zero] at h

theorem triangle_formula (P : Page) (a : ℕ)
    (h : AnalyticAt ℂ (P.radical a) 0) (n : ℕ) :
    tc (P.linear a) n =
      ∑ j ∈ Finset.range (n+1), tc (P.radical a) j *
        (((2*X-X^2 : ℝ[X])^j).coeff n : ℂ) := by
  have eq : (P.linear a) =ᶠ[𝓝 0] fun z => P.radical a (2*z-z^2) := by
    filter_upwards [root_substitution] with z hz
    change log (P.G (a-a*z)) = log (P.G (a * root (2*z-z^2)))
    rw [hz, mul_sub, mul_one]
  have ht := triangle_aux (2-X) 1 n h
  rw [show (X*(2-X) : ℂ[X]) = 2*X-X^2 by ring] at ht
  simp only [eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X, eval_one, one_mul] at ht
  rw [tc_congr eq, ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  change _ = ofRealHom _
  rw [← coeff_map, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page
