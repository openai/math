module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleWheel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleBundle
-- begin internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleWheel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Trail
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Prepare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Station
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

-- end internal

/-!
# Macro estimates

This is the theorem used across chapters. It
states that, for a usual trial prefix and for arbitrary sequences of
large bookkeeping constants and periods, the macro family forms slow
cycles of exact effective solutions with geometry transfer.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open First.Cycle Filter Set Cyl

/-- Main result of Cycle (V C7–8). -/
theorem wheel_bundle [c : Cut] :
    UsuallyT (∀ b p : ℋ ℕ, Large b → Large p →
      Bundle (last b p) (fun [Cur] => @wheel c (last b p)) depth well) := /-impl-/ by
  change UsuallyT (Great chosen)
  apply Eventually.mono (station ready)
  rintro trial ⟨trail, ⟨D⟩⟩
  have low : (20 : ℕ∞) ≤ 4 * Cut.M := by
    exact_mod_cast show 20 ≤ 4 * Cut.M by have := Cut.hM; omega
  obtain ⟨w, hw⟩ := trail.slow (fun z hz => (D.geo z hz).crest.good.of_le low)
  obtain ⟨e, he, hv⟩ := D.transfer
  apply Classical.epsilon_spec
  refine ⟨⟨fun p => w (p+1), e⟩, ?_⟩
  intro b p hb hp
  have h := hw (p+1) (tendsto_atTop_mono (fun _ => Nat.le_succ _) hp)
  refine ⟨he, h.cyclic, h.closed, h.good, ?_, ?_⟩
  · intro u hu t
    obtain ⟨u₀, -, hu₀⟩ := exists_cv_mem cube_compact hu
    exact ⟨_, (h.melt hu hu₀ t).twin⟩
  · intro u g c hu
    obtain ⟨u₀, mem, hu₀⟩ := exists_cv_mem cube_compact hu
    exact hv b p hb hp _ g c u u₀ mem hu₀ (h.melt hu hu₀)

theorem well_last [c : Cut] [Trial] (b p : ℕ) :
    @well c (last b p) = well := /-impl-/ by
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
