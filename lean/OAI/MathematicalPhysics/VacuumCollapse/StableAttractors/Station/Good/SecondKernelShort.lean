module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondKernelRelay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Zoom

-- internal

/-!
# Short kernel

Through-zero smooth extension of the causal half on same-axis
devices, locally at non-antipodal directions. Proof: see `Zoom`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good

set_option autoImplicit false

public section
noncomputable section

open Kernel Veil Topology
variable {c : Source.Config} [c.Ready] {s : Station c} {R : ℝ}

theorem short (hs : s.Good) (hl : s.Lobby R) {a : Axis} {x y : Pt} :
    x 0 = y 0 → a.GoodAt s.glass (x 0) → ang (X.tail x) ≠ -ang (X.tail y) →
    s.Outlet R (Port.onAxis a x) → s.Inlet R (Port.onAxis a y) →
    ∃ f : Pt × Pt → ℝ, ∀ᶠ z in 𝓝 (x, y), CAt ⊤ f z ∧
      (z.1 0 < z.2 0 → s.K (Port.onAxis a z.1) (Port.onAxis a z.2) = f z) := /-impl-/ by
  intro ht ha he ho hi
  have h : Zoom.Same.Seed s R a (x, y) := ⟨hs, hl, ht, ha, he, ho, hi⟩
  exact h.short

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good
