module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import Mathlib.MeasureTheory.Integral.Bochner.Set -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTransform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom

-- internal

/-!
# Euclidean transform decay (compact support, gauge estimates)
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

open MeasureTheory
open Torus

theorem dom_ft_compact {G : Gauge} {d n : ℕ} {s : ℋ (Set (X d))}
    {f : ℋ (X d → ℂ)} {a : ℋ ℝ}
    (hf : ∀ x : ℋ (X d), G.Sym n f x (fun _ => 1) a)
    (hs : Ev (IsCompact s)) (hc : Ev (Function.support f ⊆ s))
    (ξ : ℋ (X d)) :
    G.Dom (ft f ξ) (volume.real s * a * (br ξ ^ n)⁻¹) := /-impl-/ by
  obtain ⟨b, hb, h⟩ := cb_of_sym hf
  obtain ⟨C, _, hC⟩ := norm_ft_decay d n
  apply (((hb.mul_left (volume.real s)).const_mul C).mul_right _).mono_left
  evt [h, hs, hc]
  refine (hC h.reg ?_ ξ).trans (le_abs_self _)
  rw [mul_comm _ b]
  intro w hw
  have ht := (tsupport_pds_subset w f).trans (closure_minimal hc hs.isClosed)
  refine ⟨(CBd.continuous_pds h.reg hw).integrable_of_hasCompactSupport
    (hs.of_isClosed_subset (isClosed_tsupport _) ht), ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s)]
  · apply (Real.le_norm_self _).trans
    apply norm_setIntegral_le_of_norm_le_const hs.measure_lt_top
    intro x _
    simpa using h.bound w hw x
  · exact fun x hx => norm_eq_zero.mpr (image_eq_zero_of_notMem_tsupport (mt (@ht x) hx))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
