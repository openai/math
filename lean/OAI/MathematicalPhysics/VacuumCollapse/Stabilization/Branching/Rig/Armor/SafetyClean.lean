module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.SafetyArmor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Armor

/-!
Deploy the armor with an empty collection of holes.
-/

set_option autoImplicit false

section
open SmoothBranching
open Set Filter Cal SmoothBranching.Bichar SmoothBranching.Geometry SmoothBranching.Ultra
open scoped Topology Matrix.Norms.Elementwise

public theorem safetyClean [SiteCore] [HeaderFace] [HeaderWeak] [Sector.API] [API] :
    SafetyClean where
  stable_of_empty {φ r s} h hd := by
    obtain ⟨δ₀, hp, spread⟩ := h.front.sectors.exists_spread
      h.farm.velocity h.farm.sector h.arena_f h.front.wide_f
    obtain ⟨δ, hp, lt⟩ := exists_between (lt_min hp h.farm.rho_pos)
    have spread := spread.mono (lt_min_iff.mp lt).1.le
    have hδ : δ ∈ Ioo 0 φ.rho := ⟨hp, (lt_min_iff.mp lt).2⟩
    have start' : ∀ᶠ b in 𝓝[>] (0 : ℝ), (Armor.mk s δ b).Guard φ s := by
      refine eventually_iff_near.mpr fun b hb => ?_
      refine start (h.strongLimit h.coated.strong_const) hδ spread hb ?_
      have hp : Ev (0 < b) := hb self_mem_nhdsWithin
      filter_upwards [hp] with _ hp
      constructor
      · intro x _
        simpa using pow_pos hp 900000
      · exact fun _ _ _ _ _ ht => ⟨ht.lives, by simpa using pow_pos hp 900000⟩
    obtain ⟨b, good, hg⟩ := ((activate h hδ).and start').exists
    have holes : (Armor.mk s δ b).Holes s ∅ := by
      constructor <;> simp [Function.Periodic, hd]
    obtain ⟨w, _, hw⟩ := good.stable h hg holes
    exact ⟨w, hw⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Armor.safetyClean

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Armor
