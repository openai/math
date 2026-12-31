module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.CoreRestore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact.Bog.Gale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.CameraFacts

/-!
# Around the overlap

Quick identifications for the PRS split solver: boundary property, a
cutoff pair, and the divergence inverse on the overlap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact

set_option autoImplicit false

public section

open Ultra Render Cyl House Filter
open scoped FastInstances Render.ModuleShortcut

theorem seam_overlap : Bog.seam = overlap := seam_eq

theorem boundary_zone (i : Bool) (r : ℝ) : Boundary (zone i r) := by
  intro x hx ho
  filter_upwards [(isOpen_diff_zone i r).mem_nhds (x := x) ⟨hx, ho⟩] with y hy
  exact hy.2

theorem getPaint : Paint where
  echo := tint_echo
  supp i := tint_zone.trans (zone_mono i (by norm_num))
  cd i _ := (tint_isCd i).of_le (WithTop.coe_le_coe.mpr le_top)
  add := tint_add

theorem seas {b : Budget} {p : Hy ℕ} {G : Hy Fabric} (he : Ev (Echo p G))
    (h : ∀ s, 5 ≤ s → ∃ B, Bog.Gale b G s B) : Seas b p G := by
  intro n
  obtain ⟨B, hg⟩ := h (max 5 n) (le_max_left ..)
  refine ⟨B, fun t ht hn => ?_⟩
  have hm := hn.trans (le_max_right 5 n)
  refine ⟨?_, ?_⟩
  · rw [← seam_overlap]
    exact ⟨.of_forall ⟨fun _ _ => map_add B _ _, fun a q _ => map_smul B a q⟩,
      fun hq => (hg.room he ht hm hq).1⟩
  · rw [← seam_overlap]
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
    obtain ⟨_, hq⟩ := ev_exists.mp hq
    exact (hg.room he ht hm (.of_ball hq)).2

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact
