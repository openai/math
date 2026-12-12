import OAI.Geometry.ExoticSphere.CollarSlots.VertexPlacements

/-!
We specify generation by degree-zero retracts in the full chamber and in the chamber with an omitted
slot.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.PhasedTangles

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting
open Decomposition Skein.PhasedTangle Skein.EnhancedSewing Skein.FramedFamily Skein
  Skein.TangleCategory

open Sweep SlotAction CollarSlots

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}

def GeneratedByRetracts (R : PhasedCategories) (D : CylinderOps) (W : SlotAtlas O) : Prop :=
  ∀ (b : Bool) (x : ZeroWidth D (W.slots b)), ∃ y,
    Nonempty ((R.emptyBoundaryCategory .lifted (chamber O (.ambient b))).bundled.Retract x.val.x
        (W.vertexRow b y))

lemma GeneratedByRetracts.exists_retract {R : PhasedCategories} {D : CylinderOps} {W : SlotAtlas O}
    (g : GeneratedByRetracts R D W)
    (b : Bool) (x : ZeroWidth D (W.slots b)) :
    ∃ y, Nonempty ((ZeroWidthSubcategory R D (W.slots b)).bundled.Retract x
        (W.markedVertexFamily b D y)) := by
  obtain ⟨y, ⟨⟨a, c, ha, hc, e⟩⟩⟩ := g b x
  exact ⟨y, ⟨⟨a, c, ha, hc, e⟩⟩⟩

end Charge.PhasedTangles

end

end OAI.Geometry.ExoticSphere
