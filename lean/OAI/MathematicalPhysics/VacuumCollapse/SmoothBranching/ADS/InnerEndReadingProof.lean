module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndReadings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryCausalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection

/-!
# Observer records at physical crossings: application of Smooth Futures
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

section

open Set Filter Future
open scoped Topology

public theorem readingsAPI [SmoothAPI] [Zone.TrialAPI] [Wall.CausalAPI] :
    ReadingsAPI where
  get := by
    rintro X r mg ⟨k, _, f⟩
    have horizon : r.H.good ⊆ interior r.S := by
      rintro _ ⟨p, ⟨ht, hs⟩, rfl⟩
      have i : r.H.e p ∈ r.H.image := ⟨p, ht, rfl⟩
      have j : r.H.e p ∈ r.retained := ⟨p, ⟨le_of_lt ht, hs⟩, rfl⟩
      rw [f.cylinder_phys] at i
      rw [← f.retains] at j
      exact f.smaller.wall.interior_iff.mpr ⟨j.1, f.full.wall.pos i.2⟩
    have cone : X.g.SameCones X.h := ⟨X.W.g_time, X.W.g_causal⟩
    obtain ⟨s, hi, hx, _⟩ := ((f.positive true (8 * (-3)^2 / 3)).and_eventually
      ((f.approach true).eventually (eventually_mem_set.mpr f.tipEnd.future))).exists
    have good : r.scene.Good :=
      { isOpen := isOpen_interior
        subset := interior_mono f.smaller.subset
        horizon := horizon
        panels := f.panels
        einstein := f.smaller.wall.einstein
        connected := ⟨⟨_, hx⟩, mg.interior_preconnected mg.whole.connected.isPreconnected⟩
        strong := cone.stronglyCausal.symm ▸ f.smaller.strong.mono interior_subset
        witness := ⟨_, hx, hi.ne'⟩ }
    obtain ⟨R, h⟩ := Zone.TrialAPI.get
    have a := SmoothAPI.result h
    exact ⟨good, R, a.prescribes good, a⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.readingsAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
