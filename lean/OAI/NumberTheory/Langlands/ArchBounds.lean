module

public import OAI.NumberTheory.Langlands.ExplicitArchDefs
public import OAI.NumberTheory.Langlands.ArchDensity

/-!
# Integrable kernel for the digamma difference
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate

set_option autoImplicit false


/-- Complex archimedean density. -/
def archKernel (a : ℂ) (x : ℝ) : ℂ :=
  exp (-a*x) / (1 - exp (-2*x))

@[fun_prop] lemma measurable_archKernel {α : Type*} [MeasurableSpace α]
    {a : α → ℂ} {x : α → ℝ}
    (ha : Measurable a) (hx : Measurable x) : Measurable (fun t ↦ archKernel (a t) (x t)) := by
  unfold archKernel
  fun_prop

variable {a b : ℂ} {x c : ℝ}

lemma norm_archDen (hx : 0 < x) : ‖1 - exp (-2*x)‖ = 1 - Real.exp (-2*x) := by
  simpa only [← Real.norm_eq_abs, ← norm_real, ofReal_sub, ofReal_one, ofReal_exp,
    ofReal_mul, ofReal_neg, ofReal_ofNat] using abs_of_pos (archDen_pos hx)

lemma norm_exp_neg_mul (a : ℂ) (x : ℝ) : ‖exp (-a*x)‖ = Real.exp (-a.re*x) := by
  simp [Complex.norm_exp]

lemma norm_archKernel (a : ℂ) (hx : 0 < x) :
    ‖archKernel a x‖ = archDensity a.re x := by
  rw [archKernel, archDensity, norm_div, norm_exp_neg_mul, norm_archDen hx]

lemma archKernel_mul_exp (a b : ℂ) (x : ℝ) :
    archKernel a x * exp (-b*x) = archKernel (a+b) x := by
  rw [archKernel, archKernel, div_mul_eq_mul_div, ← exp_add]
  ring_nf

lemma archIntegrand_eq (μ : ℂ) (h : ℝ → ℂ) (x : ℝ) :
    archIntegrand μ h x = archKernel (1/2+μ) x * h x - archKernel 1 x * h 0 := by
  simp [archIntegrand, archKernel, div_mul_eq_mul_div, sub_div]

lemma norm_exp_sub_exp_le {z w : ℂ} (hz : z.re ≤ c) (hw : w.re ≤ c) :
    ‖exp z - exp w‖ ≤ Real.exp c * ‖z-w‖ := by
  have hc : Convex ℝ {z : ℂ | z.re ≤ c} :=
    convex_halfSpace_le (f := reLm) reLm.isLinear c
  refine hc.norm_image_sub_le_of_norm_deriv_le (fun _ _ ↦ differentiableAt_exp) ?_ hw hz
  intro u hu
  rw [Complex.deriv_exp, norm_exp]
  exact Real.exp_le_exp.mpr hu

lemma norm_archKernel_sub_le (hx : 0 < x) (ha : c ≤ a.re) (hb : c ≤ b.re) :
    ‖archKernel a x - archKernel b x‖ ≤ archDensity c x * (‖a-b‖ * x) := by
  rw [archKernel, archKernel, ← sub_div, norm_div, norm_archDen hx, archDensity,
    div_mul_eq_mul_div]
  gcongr
  · exact (archDen_pos hx).le
  have h (z : ℂ) (hz : c ≤ z.re) : (-z*x).re ≤ -c*x := by
    simpa using mul_le_mul_of_nonneg_right (neg_le_neg hz) hx.le
  apply (norm_exp_sub_exp_le (h _ ha) (h _ hb)).trans
  rw [show -a*x - -b*x = -(a-b)*x by ring, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hx.le]

lemma norm_archKernel_sub_le' (hx : 0 < x) (ha : c ≤ a.re) (hb : c ≤ b.re) :
    ‖archKernel a x - archKernel b x‖ ≤ archDensity c x * min (‖a-b‖ * x) 2 := by
  rcases le_total (‖a-b‖ * x) 2 with h|h
  · rw [min_eq_left h]
    exact norm_archKernel_sub_le hx ha hb
  · apply (norm_sub_le ..).trans
    rw [norm_archKernel _ hx, norm_archKernel _ hx, min_eq_right h, mul_two]
    exact add_le_add (archDensity_anti hx ha) (archDensity_anti hx hb)

lemma integrable_archKernel_sub (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (fun x ↦ archKernel a x - archKernel b x) (Ioi 0) := by
  refine ((integrable_archDensity_mul (lt_min ha hb)).integrable.mul_const ‖a-b‖).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [mul_assoc, mul_comm x]
  exact norm_archKernel_sub_le hx (min_le_left ..) (min_le_right ..)

end OAI.NumberTheory.Langlands
