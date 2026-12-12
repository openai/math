import OAI.Geometry.ExoticSphere.CollarSlots.CuffCoordinates
import OAI.Geometry.ExoticSphere.SlotActions.CircleTranslations

/-!
Splitting a collar at a leg realizes the slot action by compatible placements.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CollarSlots.SlotAtlas

open Decomposition SlotActions Skein.TorusSlopes
open Manifold.TorusGluing Manifold.Gluing Incidence

variable {r : HeightSplitting} {P : SeamDecomposition r} {O : WestComplement P} (W : SlotAtlas O)

def slotActions : PlacementData AnnularWords.models P where
  turn := turn
  chart _ _ _ := ⟨rfl, rfl⟩
  split d := ⟨W.armInclusion d, W.halfCollarEmbedding d, W.placements_disjoint d⟩
  edge := W.placements_chamber

lemma equivariant (T : ∀ i, VertexCharge.SeamModel P i) : W.slotActions.Equivariant T where
  left {i} d z x :=
    W.armInclusion_commutes d ((T i).spin z) ((T i).rotation z).inj
      (fun a => (z*a.1, a.2))
      (fun c => ⟨(z⁻¹*c.1, c.2), Prod.ext (mul_inv_cancel_left ..) rfl⟩)
      (fun a h _ => (T i).spin_cuff z d a.1 a.2 h)
      x
  right {i} d z := by
    rintro ⟨a, b⟩
    change (W.halfCollarEmbedding d).f ((TranslationLoop.slot _ _).go _ _) =
      (T i).spin z ((W.halfCollarEmbedding d).f (a, b))
    rw [TranslationLoop.slot_ex, W.halfCollarEmbedding_cuff, W.halfCollarEmbedding_cuff]
    exact ((T i).spin_cuff z d a.1 a.2 _).symm

end CollarSlots.SlotAtlas

end

end OAI.Geometry.ExoticSphere
