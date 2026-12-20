module
public import OAI.NumberTheory.HeckeWeil.Prism.Pupil.Axis
public import OAI.NumberTheory.HeckeWeil.Prism.Pupil.Flux
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Hinge integrals

Rotating and integrating the slice mass formula twice
(code adapted, FTC lemma reproduced, from OAI.NumberTheory.ExtendedRiemannHypothesis/Pressure/Measure/Projection).
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Classical
namespace OAI.NumberTheory.HeckeWeil.Prism

namespace Pupil

open MeasureTheory Real T OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace ENNReal

/-- Unit axis vector. -/
def pole : Site := WithLp.toLp 2 (1, 0)

theorem norm_pole : ‖pole‖ = 1 := by simp [pole]

theorem inner_pole (x : Site) : ⟪pole, x⟫ = x.ofLp.1 := by
  simp [WithLp.prod_inner_apply, pole]

variable {q : ℕ} {a : ℝ}

private theorem ftc {f g : ℝ → ℝ}
    (hd : ∀ x ∈ Ici a, HasDerivAt (fun x => -f x) (g x) x)
    (hp : ∀ x ∈ Ioi a, 0 ≤ g x) (hl : Tendsto f atTop (𝓝 0)) :
    ∫⁻ x in Ioi a, ENNReal.ofReal (g x) = ENNReal.ofReal (f a) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' hd hp hl.neg)
    ((ae_restrict_mem measurableSet_Ioi).mono hp),
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl.neg]
  simp

theorem pole_mass (h : Safe q a) :
    bose q {x | a < ⟪pole, x⟫} = ENNReal.ofReal (occMean q a) := by
  simp_rw [inner_pole]
  rw [bose, withDensity_apply _ (by measurability), volume_site,
    setLIntegral_map (by measurability) (by fun_prop) (by fun_prop)]
  have e : (fun z : ℝ × Plane => WithLp.toLp 2 z) ⁻¹' {x | a < x.ofLp.1} = Ioi a ×ˢ univ := by
    ext; simp
  have d : ∀ x ∈ Ici a, HasDerivAt (fun y => -occMean q y) (occVar q x) x :=
    fun x hx => by simpa using (h.mono hx).mean_d.fun_neg
  rw [e, setLIntegral_prod _ (by fun_prop), ← ftc d (fun _ _ => occVar_nonneg ..) (mean_top q)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : a < x) => ?_
  rw [Measure.restrict_univ, ← axis_lintegral (h.mono hx.le)]
  refine lintegral_congr fun z => ?_
  simp [betaSite, slice, kernel, WithLp.prod_norm_eq_of_L2]

/-- Half-space mass in any direction. -/
theorem mass {u : Site} (hu : ‖u‖ = 1) (h : Safe q a) :
    bose q {x | a < ⟪u, x⟫} = ENNReal.ofReal (occMean q a) := by
  let e := (ℝ ∙ (u - pole))ᗮ.reflection
  have he : e u = pole := Submodule.reflection_sub (by rw [hu, norm_pole])
  have m := bose_radial q e.measurePreserving e.norm_map
  have s : {x | a < ⟪u, x⟫} = e ⁻¹' {x | a < ⟪pole, x⟫} := by
    ext; simp only [mem_ofPred_eq, mem_preimage, ← he, e.inner_map_map]
  rw [s, m.measure_preimage (by measurability), pole_mass h]

private theorem unit_hinge {u : Site} (hu : ‖u‖ = 1) (h : Safe q a) :
    (∫⁻ x, ENNReal.ofReal (⟪u, x⟫ - a)⁺ ∂bose q) = ENNReal.ofReal (log (partition q a)) := by
  rw [lintegral_eq_lintegral_meas_lt _
    (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop)]
  calc
    _ = ∫⁻ x in Ioi 0, ENNReal.ofReal (occMean q (x + a)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
      simp only [posPart_def, lt_sup_iff, lt_sub_iff_add_lt, hx.not_gt, or_false]
      exact mass hu (h.mono (by linarith))
    _ = _ := by
      rw [ftc (f := fun x => log (partition q (x + a))), zero_add]
      · intro x (hx : 0 ≤ x)
        have ha := h.mono (show a ≤ x + a by linarith)
        simpa using ha.log_d.fun_neg.comp_add_const x a
      · exact fun _ _ => occMean_nonneg ..
      · exact (log_top q).comp (tendsto_atTop_add_const_right _ _ tendsto_id)

/-- Hinge integral as log partition. -/
theorem bose_hinge (u : Site) (h : Safe q a) :
    (∫ x, (⟪u, x⟫ - a)⁺ ∂bose q) = ‖u‖ * log (partition q (a / ‖u‖)) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [posPart_eq_zero.mpr (neg_nonpos.mpr h.nonneg)]
  have hn : 0 < ‖u‖ := by positivity
  have h1 : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']
  have h0 : 0 ≤ log (partition q (a / ‖u‖)) := log_nonneg (h.div hn).one_le_partition
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => posPart_nonneg _) (by fun_prop),
    ← ENNReal.toReal_ofReal (mul_nonneg hn.le h0), ENNReal.ofReal_mul hn.le,
    ← unit_hinge h1 (h.div hn), ← lintegral_const_mul _ (by fun_prop)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul hn.le, real_inner_smul_left]
  simp only [posPart_def]
  rw [mul_max_of_nonneg _ _ hn.le, mul_zero, mul_sub, mul_inv_cancel_left₀ hn.ne',
    mul_div_cancel₀ _ hn.ne']

end Pupil
end OAI.NumberTheory.HeckeWeil.Prism
