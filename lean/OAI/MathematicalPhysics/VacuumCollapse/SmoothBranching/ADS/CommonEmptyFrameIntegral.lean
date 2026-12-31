module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameSpheres
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Integration of frame derivatives on spheres

The integral of a frame derivative vanishes. Indeed, one differentiates
the integral along the corresponding flow of rotations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section

open MeasureTheory Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem flow_integral
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    (P : ℝ → X → X) (mp : ∀ t, MeasurePreserving (P t) μ μ)
    {f g : X → E} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x t, HasDerivAt (fun s => f (P s x)) (g (P t x)) t) :
    ∫ x, g x ∂μ = 0 := by
  have hi {u : X → E} (h : Continuous u) (t) : Integrable (u ∘ P t) μ :=
    (mp t).integrable_comp_of_integrable
      (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  obtain ⟨C, hC⟩ := (isCompact_range hg.norm).bddAbove
  have line := (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    (.of_forall fun t => (hi hf t).1) (hi hf 0) (F' := fun t => g ∘ P t) ((hi hg 0).1)
    (.of_forall fun _ _ _ => hC (mem_range_self _)) (integrable_const C)
    (.of_forall fun _ _ _ => hd _ _)).2
  have eq {u : X → E} (h : Continuous u) (t) : (∫ x, (u ∘ P t) x ∂μ) = ∫ x, u x ∂μ := by
    unfold Function.comp
    rw [← integral_map (mp t).measurable.aemeasurable, (mp t).map_eq]
    rw [(mp t).map_eq]
    exact (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).1
  simp only [eq hf, eq hg] at line
  exact line.unique (hasDerivAt_const ..)

theorem integral_Qderiv_eq_zero {f : S3 → E} (hf : Cm S3 1 f) (i) :
    ∫ x, Qderiv i f x ∂area3 = 0 :=
  flow_integral (fun t x => S3.exp (t • Pi.single i 1) * x)
    (fun _ => S3.area_mp_mul_left _) hf.continuous
    (hf.frD S3.isDFrame i (r := 0) (by simp)).continuous
    (fun _ _ => S3.hasDerivAt_Qflow (hf _))

theorem integral_Rderiv_eq_zero {f : S2 → E} (hf : Cm S2 1 f) (i) :
    ∫ x, Rderiv i f x ∂area2 = 0 :=
  flow_integral (fun t => S2.rotate (S3.exp ((t/2) • Pi.single i 1)))
    (fun _ => S2.area_mp_rotate _) hf.continuous
    (hf.frD S2.isDFrame i (r := 0) (by simp)).continuous
    (fun _ _ => S2.hasDerivAt_Rflow (hf _))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
