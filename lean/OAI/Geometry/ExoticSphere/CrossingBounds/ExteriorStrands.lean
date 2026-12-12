import OAI.Geometry.ExoticSphere.CrossingBounds.CrossingStates

/-!
Outside the crossing slots an ordinary filling consists of vertical strands and the remaining arcs
of the hoop.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CrossingBounds
open Manifold.Gluing Manifold.Cutting Manifold.Surface
open Set Filter Function _root_.Topology
open scoped ContDiff
open Skein.FramedFamily
open Skein
open Manifold.SupportedIsotopy (axes)

open Skein.WeightedTangle
open Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders
open Skein.WeightedTangle.Crossing (Offset bump)
set_option genInjectivity false

open Skein.TangleCategory Skein.PhasedTangle

namespace State

variable (M : AnnularWords.Models) {m : ℕ} {I : Type} {i : I → Fin m} (S : State i)

def OutsideSlots (z : ThickenedPage.X) :=
  ∀ j q, InChartImage q → slotChart (i j) (S.resolutions j) q ≠ z

variable [EvenSize m]

omit [EvenSize m] in
lemma outsideSlots_cases {z} : S.OutsideSlots z ∨
    ∃ j w, slotChart (i j) (S.resolutions j) (interiorCoords w) = z := by
  by_cases h : OutsideSlots S z
  · exact .inl h
  unfold OutsideSlots at h
  push Not at h
  obtain ⟨j, _, ⟨w, rfl⟩, h⟩ := h
  exact .inr ⟨j, w, h⟩

lemma outsideSlots_slotChart (j : I) {q} (b : InBox q) :
    S.OutsideSlots (slotChart (i j) (S.resolutions j) q) ↔ ¬ InChartImage q := by
  refine ⟨fun c k => c j q k rfl, fun k j' q' h e => ?_⟩
  have u := inBox h.mem
  obtain rfl : j' = j := S.inj (slotChart_separate _ u b e)
  obtain rfl := slotChart_inj _ _ u b e
  exact k h

lemma OutsideSlots.radius {S : State i} {z} (c : S.OutsideSlots z)
    (o : MovingLoop.On m S.profile S.height z) (j : I) :
    1 ≤ |offset m (axialPosition (i j)) z.1.1| := by
  by_contra! h
  exact c j _ (inChartImage_arc _ (oddIndex (i j)) h) (on_ext
    ((S.matchSlot j).mem_loop (h.trans (by norm_num))) o
    (by rw [slotChart_fst,slotChartY_loopArc]; exact angle_offset ..))

variable [Finite I]

abbrev Entry := DecoratedTangle (Crossing.boundary (Crossing.endpoints Crossing.standardFraming))

variable (x : I → Entry)

abbrev filling : DecoratedTangle (edge M m).signature := (S.op M).pack.insert x

abbrev filledLink : Frame ThickenedPage := frame (filling M S x)

lemma read_slot (j : I) :
    pullFrame Box (torusSlot M (i j) (S.resolutions j)).f (S.filledLink M x) = frame (x j) :=
  congrArg Field.frame ((S.op M).pack.pull_insert x j)

lemma read_pegged (j : I) (w : Box.X) :
    pullFrame PortSpace (slotChart (i j) (S.resolutions j)) (S.filledLink M x) (interiorCoords w) =
      frame (x j) w := by
  ext v : 1
  rw [← read_slot M S x j]
  exact ((tangentMap_raw w v).back_apply _).symm.trans
    (DFunLike.congr_fun ((interiorCoords_localDiffeoAt w).smoothAt.pullFrame_comp
      (here_slotChart _ _ (inBox (interiorCoords_mem w))).smoothAt _) v)

lemma pegged_support (j : I) (w : Box.X) :
    slotChart (i j) (S.resolutions j) (interiorCoords w) ∈ TangleCategory.support (S.filledLink M x) ↔
      w ∈ TangleCategory.support (frame (x j)) :=
  (LocalDiffeoAt.same ((torusSlot M (i j) (S.resolutions j)).preservesOrientation.regular w)
    (congrFun (read_slot M S x j) w)).symm

variable {S} {z : ThickenedPage.X} (c : S.OutsideSlots z)
include c

namespace OutsideSlots

lemma ambientCategory : z ∈ Exterior (S.op M).placements := by
  intro h
  obtain ⟨j, w, g⟩ := mem_iUnion.mp h
  exact c j _ ⟨w, rfl⟩ g

private lemma frame_eq (d) :
    (S.op M).profile d z = (raisedLink M m S.profile S.height).profile d z :=
  indicator_of_mem (c.ambientCategory M) _

lemma vertical {k : Fin m} (g : foot k = z.1) :
    S.filledLink M x z = frame (through M m) z :=
  have e := (c.frame_eq M 0).trans (congrFun (raisedLink_weight_zero ..) _)
  ((S.op M).pack_exterior x (c.ambientCategory M)).trans
    (((S.op M).disjointWeights.mergesWeights.any z 0 (e.trans_ne
      ((through_support M m z).mpr ⟨k, g⟩))).trans e)

lemma eq_loopFrame (g : MovingLoop.On m S.profile S.height z) :
    S.filledLink M x z = MovingLoop.frame m S.profile S.height z :=
  have e := (c.frame_eq M 1).trans (congrFun (raisedLink_weight_one ..) _)
  ((S.op M).pack_exterior x (c.ambientCategory M)).trans
    (((S.op M).disjointWeights.mergesWeights.any z 1 (e.trans_ne (MovingLoop.support.mpr g))).trans
        e)

lemma filling_eq_zero (v : ¬ ∃ k : Fin m, foot k = z.1)
    (o : ¬ MovingLoop.On m S.profile S.height z) :
    S.filledLink M x z = 0 := by
  refine ((S.op M).pack_exterior x (c.ambientCategory M)).trans
    ((S.op M).disjointWeights.mergesWeights.none z ?_)
  intro d
  rw [c.frame_eq]
  rcases eq_or_ne d 0 with rfl|n
  · rw [raisedLink_weight_zero]; exact not_not.mp (mt (through_support M m z).mp v)
  rcases eq_or_ne d 1 with rfl|t
  · rw [raisedLink_weight_one]; exact not_not.mp (mt MovingLoop.support.mp o)
  rw [raisedLink_otherWeight _ _ _ _ n t]
  rfl

lemma support :
    z ∈ TangleCategory.support (S.filledLink M x) ↔ (∃ k : Fin m, foot k = z.1) ∨
      MovingLoop.On m S.profile S.height z := by
  constructor
  · intro h
    by_contra g
    exact h (c.filling_eq_zero M x (g <| .inl ·) (g <| .inr ·))
  rintro (⟨k,g⟩|o)
  · exact (c.vertical M x g).trans_ne ((through_support M m z).mpr ⟨k, g⟩)
  exact (c.eq_loopFrame M x o).trans_ne (MovingLoop.support.mpr o)

end OutsideSlots
end State
end CrossingBounds

end

end OAI.Geometry.ExoticSphere
