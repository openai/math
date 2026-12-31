module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSeat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Static -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusLayout -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusDetAddr -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayoutParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.BusRoutes

-- internal

/-!
# Detector spacing

After assembly.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth Fifth.Bus -- internal

/-- Uniformly at detector gates of the installed board: both input and
output beam directions stay clear of the ghost direction. -/
theorem det_gap : Usually <| ∃ ε > 0,
    Ev (∀ p, board.HasPort p → (board.node p.gate).detect →
      ε ≤ dist (optic.label p).dir Kit.ghost.dir) := /-impl-/ by
  obtain ⟨C, hC, space⟩ := Static.detector_space
  refine assembled.mono fun ok => ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  evt [detect_iff, installed_bus, design_ok.wired] with det sub wired
  intro p hp hd
  have hg : p.gate ∈ board.gates := hp.elim And.left And.left
  obtain ⟨q, hq⟩ := (det p.gate).mp ⟨hg, hd⟩
  let g := (Calc.detect q).gate
  have gm : g ∈ layout := Multiset.mem_of_le sub (Static.gate_mem (mem_detect q))
  have get : layout.get p.gate = g := by
    rw [← hq]
    exact wired.get_addr gm
  have ha : p.label ∈ (layout.get p.gate).ports :=
    Finset.mem_union.mpr (hp.imp And.right And.right)
  change _ ≤ dist ((layout.get p.gate).label p.label).dir _
  rw [get] at ha ⊢
  exact (space p.label ha).2.2.le

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
