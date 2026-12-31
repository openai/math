module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore

/-!
# A geometric test for comparing ruling kernels

We will need to transport station symmetry through WKB solves, even when
the underlying patterns have no exact invariance at the scale of the tile.
One technique is to go through agreement in the effective-operation algebra
itself (ADS `breact`).

Here is a geometric hypothesis used to prove agreement under motion.
Together with agreement of installed geometry coefficients, it ensures that
different positions along the ruling see the same child field. In particular
it applies even to disconnected illumination.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL ZoomCalc Stave

variable [Zoom]

/-- If bright ruling charts are superimposed at a position, their patterns
stay matched across all slope heights. -/
def TwinDeck (w w' : Wing K) : Prop :=
  ∀ a b, Bright (w.chart.light a) → Bright (w'.chart.light b) →
    w.chart.pos a = w'.chart.pos b →
    ∀ y,
      let a' := w.warp.unbend (a.1, y)
      let b' := w'.warp.unbend (b.1, y)
      (Bright (w.chart.light a') ↔ Bright (w'.chart.light b')) ∧
      (Bright (w.chart.light a') → w.chart.pos a' = w'.chart.pos b')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal
