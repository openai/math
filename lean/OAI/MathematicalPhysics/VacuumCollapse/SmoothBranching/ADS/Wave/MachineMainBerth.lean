module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Passage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.BoxMarks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysPalette

/-!
# Berths

Cold plans compatible with a packet problem; see also `Span`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Echo

variable [Request] [Design] [Block] [Loom]

namespace Boat

structure Span (v : Boat) (plate : Tray) (ext : Bool) (p k : ℝ) (mode : Bool)
    (strip : Strip) : Prop where
  ext : ext ≤ mode
  cert : (⟨strip, v.grid, plate, p, mode, none⟩ : Plan).Valid k

structure Berth (v : Boat) (plate : Tray) (ext : Bool) (p k : ℝ) (mode : Bool)
    (strip : Strip) : Prop extends v.Span plate ext p k mode strip where
  min : c 114 ≤ k
  max : k ≤ s 488

end Boat

/-- Deep strip used also by the wave stress correction. -/
def Grid.deep (g : Grid) : Strip :=
  .narrow g (mon (s 480)) (mon (s 449))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
