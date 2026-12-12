import OAI.Geometry.ExoticSphere.Charge.VacuumPlacements
import OAI.Geometry.ExoticSphere.CollarSlots.SlotAtlas
import OAI.Geometry.ExoticSphere.Sweep.ProductSlices

/-!
Each retained vertex gives a row of positive-side placements, including when all its input slots are
occupied.
-/

/-! Exact positive-side vertex placements, one for each vertex in `live`. The operations can
even be read with all slot inputs at once (vacuum on slots recovers the vertex-only op). -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition SlotAction

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}

namespace SlotAtlas
open Skein.PhasedTangle Skein.EnhancedSewing Charge.PhasedTangles Skein Skein.TangleCategory

variable (W : SlotAtlas O) (b : Bool)

abbrev vertexColors (p : SeamDecomposition r) := fun i : live b => vertex p i

abbrev VertexWires (p : SeamDecomposition r) := ∀ i, ClosedLabels .lifted (vertexColors b p i)

/-- Vertex operation. -/
def rowOp :
    Insertion (fun i => Charge.PhasedTangles.closedSite .lifted (vertexColors b p i))
      (Charge.PhasedTangles.closedSite .lifted (chamber O (.ambient b))) :=
  placement _ _ _ _ (W.vertex_disjoint b)

/-- Row placed exactly. -/
def vertexRow (x : VertexWires b p) : ClosedLabels .lifted (chamber O (.ambient b)) :=
  pushforward _ _ _ _ (W.vertex_disjoint b) x

lemma row_orbit (x : VertexWires b p) :
    placedFamily .lifted _ _ (W.vertexIn b) x (W.vertexRow b x) :=
  pushforward_placedFamily _ _ _ _ _ _

lemma row_vacuum : W.vertexRow b (fun _ => EnhancedSewing.emptyTangle) = EnhancedSewing.emptyTangle :=
  pushforward_vacuum _ _ _ _ (W.vertex_disjoint b)

lemma row_slot (x : VertexWires b p) (s : Slot) :
    pullFrame (Inner torusCylinder) (W.slotEmb b s).f (W.vertexRow b x).tangle.w = 0 ∧
    (W.vertexRow b x).phase ∘ (W.slotEmb b s).f = 1 := by
  have h (t) := (W.row_orbit b x).off ((W.slotEmb b s).f t)
    (fun i hi => Set.disjoint_left.mp (W.vertex_slot_disjoint b i s) hi (mem_range_self _))
  exact ⟨funext fun t => by unfold pullFrame; rw [(h t).1]; rfl, funext fun t => (h t).2⟩

variable (x : VertexWires b p) (s : Slot)

def rowSlot :
    {f : UnaryOp (nil .lifted torusCylinder) (nil .lifted (chamber O (.ambient b))) // f.obj
        EnhancedSewing.emptyTangle = W.vertexRow b x} :=
  fromOne (W.slotEmb b s) _ _ (W.row_slot b x s).1 (W.row_slot b x s).2

lemma rowSlot_e : (W.rowSlot b x s).val.embedding = W.slotEmb b s := rfl

abbrev slots :
    Slot → Sweep.TorusCollar AnnularWords.models (nil .lifted (chamber O (.ambient b))) :=
  W.slotEmb b

def rowSocket (D : CylinderOps) : Sweep.Slice D (W.slots b s) (W.vertexRow b x) where
  p := 0
  placement := (W.rowSlot b x s).val
  site := W.rowSlot_e b x s
  image_unit := (W.rowSlot b x s).property

def markedVertexFamily (D : CylinderOps) (x : VertexWires b p) : Sweep.ZeroWidth D (W.slots b) :=
  ⟨⟨W.vertexRow b x, fun s => W.rowSocket b x s D⟩, fun _ => rfl⟩

end SlotAtlas
end CollarSlots

end

end OAI.Geometry.ExoticSphere
