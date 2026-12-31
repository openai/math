module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Setup

/-!
# Smooth retiming for microlocal line integrals

We use a ramp to convert integration over a closed interval (possibly
parameter-dependent) into a compactly supported probe with fixed test function
`bump`. Transversality survives in the interior since the Jacobian is positive
there. At the endpoints we might have to assume that wavefront vanishes, or
account for horizontal wavefront.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Ramp

set_option autoImplicit false

open Filter Topology MeasureTheory Weak Set
open scoped ContDiff

open Real (smoothTransition)

def ramp (a b t : ℝ) := a + (b - a) * smoothTransition t

def bump := deriv smoothTransition

theorem bump_pos {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : 0 < bump t := /-impl-/ by
  let f := expNegInvGlue
  let g u := u⁻¹ ^ 2 * f u
  have fp u (hu : 0 < u) : 0 < f u := expNegInvGlue.pos_of_pos hu
  have gp u (hu : 0 < u) : 0 < g u := mul_pos (by positivity) (fp u hu)
  have hd u : HasDerivAt f (g u) u := by
    simpa [g, f] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 u
  have hr := sub_pos.mpr h.2
  have e := add_pos (fp _ h.1) (fp _ hr)
  have dd := (hd t).div ((hd t).add ((hd _).comp t ((hasDerivAt_id' t).const_sub 1))) e.ne'
  refine lt_of_lt_of_eq (div_pos ?_ (sq_pos_of_pos e)) dd.deriv.symm
  simp only [Pi.add_apply, Function.comp_apply]
  linarith only [mul_pos (fp _ h.1) (gp _ hr), mul_pos (fp _ hr) (gp _ h.1)]

theorem bump_test : Test (Icc (0 : ℝ) 1) bump := /-impl-/ by
  refine Test.of_supp (contDiff_succ_iff_deriv.mp ?_).2.2 isCompact_Icc subset_rfl (fun t ht => ⟨?_, ?_⟩)
  · simpa using (Real.smoothTransition.contDiff (n := ⊤))
  · by_contra! h
    have e : smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
      (ge_mem_nhds h).mono fun _ => Real.smoothTransition.zero_of_nonpos
    exact ht (e.deriv_eq.trans (deriv_const ..))
  · by_contra! h
    have e : smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
      (le_mem_nhds h).mono fun _ => Real.smoothTransition.one_of_one_le
    exact ht (e.deriv_eq.trans (deriv_const ..))

theorem ramp_comp {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b t : X → ℝ} {x : X}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) (ht : ContDiffAt ℝ ∞ t x) :
    ContDiffAt ℝ ∞ (fun y => ramp (a y) (b y) (t y)) x := /-impl-/
  ha.add ((hb.sub ha).mul (Real.smoothTransition.contDiffAt.comp x ht))

variable {a b t : ℝ}

theorem rampderiv (a b t : ℝ) : HasDerivAt (ramp a b) (bump t * (b-a)) t := /-impl-/ by
  rw [mul_comm]
  have hd := Real.smoothTransition.contDiff (n := ⊤)
  exact (((hd.differentiable (by decide) t).hasDerivAt.const_mul _).const_add _)

theorem ramp_mem (h : a < b) (t : ℝ) : ramp a b t ∈ Icc a b := /-impl-/ by
  unfold ramp
  refine ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h.le)
    (Real.smoothTransition.nonneg t)), ?_⟩
  rw [← le_sub_iff_add_le']
  exact mul_le_of_le_one_right (sub_nonneg.mpr h.le) (Real.smoothTransition.le_one t)

theorem ramp_lo (h : t ≤ 0) : ramp a b t = a := /-impl-/ by
  simp [ramp, Real.smoothTransition.zero_of_nonpos h]

theorem ramp_hi (h : 1 ≤ t) : ramp a b t = b := /-impl-/ by
  simp [ramp, Real.smoothTransition.one_of_one_le h]

theorem ramp_open (ht : ramp a b t ∈ Ioo a b) : t ∈ Ioo (0 : ℝ) 1 := /-impl-/
  ⟨lt_of_not_ge fun h => ht.1.ne' (ramp_lo h), lt_of_not_ge fun h => ht.2.ne (ramp_hi h)⟩

/-- The substitution needs no regularity of `f`. -/
theorem ramp_subst (h : a < b) (f : ℝ → ℝ) :
    (∫ t in Icc a b, f t) = probe (fun t => (b-a) * f (ramp a b t)) bump := /-impl-/ by
  have he := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := f) (a := 0) (b := 1)
    (fun t _ => (rampderiv a b t).continuousAt.continuousWithinAt)
    (fun t _ => rampderiv a b t)
    (fun _ _ => mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (sub_nonneg.mpr h.le))
  rw [ramp_lo le_rfl, ramp_hi le_rfl] at he
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.le, ← he,
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  simp_rw [Function.comp_apply, smul_eq_mul, mul_assoc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
    mul_eq_zero_of_left (not_not.mp (mt bump_test.mem ht)) _

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Ramp
