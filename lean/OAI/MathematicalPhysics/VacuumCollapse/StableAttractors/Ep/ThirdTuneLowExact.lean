module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowBook
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.NominalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldGeom

-- internal

/-!
# Exact agreement with nice uncut, including after low pass
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open scoped Dominance

open Topology

variable [Epoch] [Ladder] {x : ℋ (X 4)}

/-- Nice uncut is the local model in the wedge off axis. -/
theorem filled_exact (w : Wedges) (f : Fill.Nominal)
    (hw : Ev (x ∈ wedge 60)) (hx : OffAxis x) :
    EuMacro tuned x ∧ Ev (gStar =ᶠ[𝓝 x] gUNiceOn tuned) := /-impl-/ by
  have lo : K.Lo 0 ‖(drum 95).rel (chartInv x)‖ := ((w.off_actual x).mp hx).norm
  have size : Ev (K.val ^ (-α * p / 10) ≤ ‖(drum 95).rel (chartInv x)‖) := by
    dominance only [lo]
  refine ⟨⟨w.to_uncut (levN 60) (levN 95) (by norm_num) hw, lo⟩, ?_⟩
  evt [hw, size, f.uncut_exact] with hw size he
  exact (he x ⟨hw, size⟩).2

/-- With appreciable room to the axis, exact even after the low pass. -/
theorem low_exact (l : LowBook) (w : Wedges) (f : Fill.Nominal)
    (hw : Ev (x ∈ work 58)) (hx : ¬ Cv (dist x (station.orbit.ray (x 0))) 0) :
    EuMacro tuned x ∧ Ev (g0 =ᶠ[𝓝 x] gUNiceOn tuned) := /-impl-/ by
  have hp := w.away_cavity (levEv 60) (hw.mono fun h => mono_work (by norm_num) h) hx
  have off : OffAxis x := by
    unfold OffAxis
    rw [cv_zero_iff] at hx
    dominance! only [hx]
  obtain ⟨hm, he⟩ := filled_exact w f (hp.mono fun h => Wpunct_subset _ h) off
  exact ⟨hm, ((l.exact_away x hw hx).and he).mono fun h => h.1.trans h.2⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
