module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.StationBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API

/-!
# Whole-cylinder plots

Conversion for using the general rendering infrastructure (in particular,
`Plot.jointDense` and `setup_stationed_plot`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone

set_option autoImplicit false

@[expose] public section

open scoped VacuumCollapse.Extensions.Matrix

open Render Cyl Damping Set
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

variable {M k p : ℕ} {g : Tensor} {y : Seed}

theorem VacGood.plot (h : VacGood M k p g) (hM : coreLevel ≤ M) (hk : coreLevel ≤ k) :
    Plot (vacMode 2) p (g, 0) where
  hα := isCut_two
  hp := h.pos
  loops := h.loops.prod .zero
  mem := mem_seedC_vac.mpr ((cdGauge_drop hk).mem h.mem)
  damped := h.damped.of_le hM
  gentle := by intro hc; cases hc
  exactSeed := exactSeed_vac.mpr (by rw [Vac, h.vac]; exact .zero)
  witness := .inr one_lt_two
  intrinsic := (intrinsicSeed_vac h.pos).mpr h.intrinsic

theorem GasGood.plot (h : GasGood p y) : Plot (gasMode 2) p y where
  hα := isCut_two
  hp := h.pos
  loops := h.loops
  mem := h.mem
  damped := h.damped
  gentle := fun _ => h.gentle
  exactSeed := by rw [ExactSeed, h.exact]; exact .zero
  witness := .inr one_lt_two
  intrinsic := h.intrinsic

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone
