module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldBase

/-!
# Common pre region

For An1.1 (closed horizon) and Ii3.1 (creased) we will use the same path
arguments. They take as input certain properties of the region on the
predictable side, including a finite-past condition among points in
chamber E. They do not need a description of the horizon itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace

set_option autoImplicit false

@[expose] public section

open Filter Set
open scoped Topology

/-- Properties of a pre region (including its part of Scri).

In Ii this `B` is *complementary* to the paint. -/
structure Pre (w : Workspace) (B : Set w.N) : Prop where
  closure_subset : closure B ⊆ w.D
  nhds_W : ∀ ⦃x⦄, x ∈ B → B ∈ 𝓝[w.W] x
  pastSet : w.h.PastSet w.W B
  past_subset : w.Past ⊆ B
  i_subset : w.I ⊆ B
  finite_E : ∀ p ∈ B ∩ w.E, ∃ T, ∀ q, w.h.Causal w.E q p → T ≤ w.t q

namespace Pre

variable {w : Workspace} {B : Set w.N} (hb : w.Pre B)
include hb

theorem subset : B ⊆ w.D := subset_closure.trans hb.closure_subset

theorem subset_W (hw : w.Good) : B ⊆ w.W := hb.subset.trans hw.DW

theorem nhds_D (hw : w.Good) ⦃x⦄ (hx : x ∈ B) : B ∈ 𝓝[w.D] x :=
  nhdsWithin_mono x hw.DW (hb.nhds_W hx)

theorem pastSet_D (hw : w.Good) : w.h.PastSet w.D B :=
  fun _ _ hxy => hb.pastSet (hxy.mono hw.DW)

/-! Properties of physical pre (`M = B ∩ w.P`). -/

theorem past_M (hw : w.Good) : w.Past ⊆ B ∩ w.P :=
  subset_inter hb.past_subset hw.past_subset

theorem i_M (hw : w.Good) : w.I ⊆ B ∩ w.P :=
  subset_inter hb.i_subset hw.i_subset

theorem range_M (hw : w.Good) : range w.σ ⊆ B ∩ w.P := by
  rw [hw.range_σ]
  exact fun _ hx => hb.past_M hw ⟨hx.1, hx.2.le⟩

theorem open_M (hw : w.Good) : IsOpen (B ∩ w.P) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hp := hw.regular.isOpen.mem_nhds hx.2
  refine inter_mem ?_ hp
  have h := hb.nhds_W hx.1
  rwa [nhdsWithin_eq_nhds.mpr (mem_of_superset hp (hw.PD.trans hw.DW))] at h

theorem pastSet_M (hw : w.Good) : w.h.PastSet w.W (B ∩ w.P) := by
  intro x y hxy hy
  have hx := hb.pastSet hxy hy.1
  have hc : w.h.CausallyConvex w.W B := fun _ _ _ _ h _ => hb.pastSet h
  exact ⟨hx, hw.past_P ((hc.causal hxy hx hy.1).mono hb.subset) hy.2⟩

theorem pastSet_physical (hw : w.Good) : w.g.PastSet w.P (B ∩ w.P) := by
  rw [hw.same.pastSet]
  exact fun _ _ hxy => hb.pastSet_M hw (hxy.mono (hw.PD.trans hw.DW))

end Pre

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace
