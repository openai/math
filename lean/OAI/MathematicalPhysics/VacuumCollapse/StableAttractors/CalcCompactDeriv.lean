module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

-- internal

/-!
# Differentiating a compact-domain integral

First-order variant: no smoothness in integration variable required.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

public theorem hasDerivAt_setIntegral_compact
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {K : Set Y} (hK : IsCompact K)
    {U : Set ℝ} {t : ℝ} (ht : U ∈ 𝓝 t)
    {f g : ℝ → Y → E} (hf : ∀ r ∈ U, ContinuousOn (f r) K)
    (hg : ContinuousOn (Function.uncurry g) (U ×ˢ K))
    (hd : ∀ r ∈ U, ∀ y ∈ K, HasDerivAt (fun s => f s y) (g r y) r) :
    HasDerivAt (fun s => ∫ y in K, f s y ∂μ) (∫ y in K, g t y ∂μ) t := /-impl-/ by
  obtain ⟨I, ⟨hIt, hI⟩, hIU⟩ := (compact_basis_nhds t).mem_iff.mp ht
  obtain ⟨C, hC⟩ := (hI.prod hK).exists_bound_of_continuousOn
    (hg.mono (Set.prod_mono hIU Set.Subset.rfl))
  have hu := mem_of_mem_nhds ht
  have hc : ContinuousOn (g t) K :=
    hg.comp (continuousOn_const.prodMk continuousOn_id) fun _ h => ⟨hu, h⟩
  have ae : ∀ᵐ y ∂(μ.restrict K), y ∈ K := ae_restrict_mem hK.measurableSet
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C) hIt
    (mem_of_superset ht (fun r hr => ((hf r hr).integrableOn_compact hK).1))
    ((hf _ hu).integrableOn_compact hK) (hc.integrableOn_compact hK).1
    (ae.mono fun y hy r hr => hC (r, y) ⟨hr, hy⟩)
    (continuousOn_const.integrableOn_compact hK)
    (ae.mono fun y hy r hr => hd r (hIU hr) y hy)).2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
