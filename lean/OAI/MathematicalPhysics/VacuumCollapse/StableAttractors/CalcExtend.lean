module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported

-- internal

/-!
# Extending smooth germs on closed sets

The input functions already have ambient regularity; just cut them off.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Set Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {K U : Set E} {n : ℕ}

theorem COn.extend_closed {k : ℕ∞} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : COn k f U) :
    ∃ g, ContDiff ℝ k g ∧ ∀ x ∈ K, f =ᶠ[𝓝 x] g := /-impl-/ by
  obtain ⟨c, hc, hs, he, -⟩ := cutoff_closed hK hU hKU
  refine ⟨_, contDiff_smul_of_tsupport (hc.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun x hx => hf x (hs hx)), fun x hx => ?_⟩
  filter_upwards [he x hx] with y hy
  rw [hy, one_smul]

/-- For finite order, regularity persists on a neighborhood. -/
theorem COn.extend_closed_nat (hK : IsClosed K) (hf : COn n f K) :
    ∃ g, ContDiff ℝ n g ∧ ∀ x ∈ K, f =ᶠ[𝓝 x] g := /-impl-/ by
  let U := {x | CAt n f x}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun x (hx : CAt n f x) => hx.eventually (by simp)
  exact COn.extend_closed hK ho (fun _ => hf _) (fun _ => id)

theorem CAt.extend_nat {x : E} (hf : CAt n f x) :
    ∃ g, ContDiff ℝ n g ∧ f =ᶠ[𝓝 x] g := /-impl-/ by
  have h : COn n f {x} := by simpa [COn]
  obtain ⟨g, hg, he⟩ := h.extend_closed_nat isClosed_singleton
  exact ⟨g, hg, he x rfl⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
