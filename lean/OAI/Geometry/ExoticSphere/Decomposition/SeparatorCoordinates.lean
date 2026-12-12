import OAI.Geometry.ExoticSphere.CollarSlots.VertexLabels
import OAI.Geometry.ExoticSphere.Decomposition.VertexComplement

/-!
Coordinates on the separator distinguish vertex interiors from closed slot cylinders and extend
across the ends of each slot.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Decomposition.Seams
open CollarSlots CollarSlots.Leg

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition SlotAction

namespace SeparatorCoordinates

abbrev slotPoint (s : Slot) (z : Angles) (w : ClosedBand) :=
  heightSplitting.slotInclusion ((decomposition.slot.component s).point (z, w))

lemma slotPoint_int (s z w) :
    (slotInteriorInSeparator s).f (z, w) = slotPoint s z (ClosedBand.into w) :=
  congrArg heightSplitting.slotInclusion ((slot s).formula _)

lemma slotPoint_L (s z t) :
    slotPoint s z (ClosedBand.left t) =
      split.tube (jointCharts.chart (low s) z, Band.pos t) := by
  rw [split.tube_pos, ← slot_foot]
  exact congrArg heightSplitting.slotInclusion ((slot s).collar (.inl z) t)

lemma slotPoint_R (s z t) :
    slotPoint s z (ClosedBand.right t) =
      split.tube (jointCharts.chart (high s) ((flipSlot s).act z), Band.pos t) := by
  rw [split.tube_pos, ← slot_head]
  exact congrArg heightSplitting.slotInclusion ((slot s).collar (.inr z) t)

abbrev Pieces :=
  (Σ i : Seam, (Seams.vertex i).toCollaredPiece.inside.X) ⊕ (Slot × Angles × ClosedBand)

def join : Pieces → heightSplitting.Y.X
  | .inl ⟨i,x⟩ => (vertexInteriorInSeparator i).f x
  | .inr (s,z,w) => slotPoint s z w

lemma apart (a b) : join (.inl a) ≠ join (.inr b) := by
  have h : join (.inl a) ∈ (range split.j)ᶜ := by
    rw [← split.left_range]
    exact ⟨(vertexInteriorEmbedding a.1).f a.2, rfl⟩
  rintro e
  rw [e] at h
  exact h ⟨(decomposition.slot.component b.1).point b.2, rfl⟩

lemma join_bijective : Bijective join := by
  constructor
  · rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (vertexPieces.inside_union.1 (split.left.inj e))
    · exact (apart _ _ e).elim
    · exact (apart _ _ e.symm).elim
    · exact congrArg Sum.inr (decomposition.slot.union.1 (split.pushout.closed_right.injective e))
  intro y
  by_cases h : y ∈ range split.j
  · obtain ⟨x, rfl⟩ := h
    obtain ⟨a, rfl⟩ := decomposition.slot.union.2 x
    exact ⟨.inr a, rfl⟩
  obtain ⟨x, rfl⟩ := (Set.ext_iff.mp split.left_range y).mpr h
  obtain ⟨a, rfl⟩ := vertexPieces.inside_union.2 x
  exact ⟨.inl a, rfl⟩

def pieceCoordinates : Pieces → PointLabel decomposition
  | .inl ⟨i,x⟩ => vertexLabel decomposition i x
  | .inr (s,z,w) => .tube s z w

lemma pieceCoordinates_apart (a b) : pieceCoordinates (.inl a) ≠ pieceCoordinates (.inr b) := by
  rcases a with ⟨i, x⟩
  rcases b with ⟨s, z, w⟩
  intro e
  have h : Valid (.vertex i) (pieceCoordinates (.inl ⟨i, x⟩)) := vertexLabel_valid ..
  rw [e] at h
  exact joint_vertex decomposition s z w i h

lemma pieceCoordinates_inj : Injective pieceCoordinates := by
  rintro (a|a) (b|b) e
  · rcases a with ⟨i, x⟩
    rcases b with ⟨j, y⟩
    obtain rfl : i = j := Valid.vertex_unique
      (vertexLabel_valid decomposition i x) ((show vertexLabel _ _ _ = vertexLabel _ _ _ from e).symm ▸ vertexLabel_valid decomposition j y)
    obtain rfl : x = y := vertexLabel_inj e
    rfl
  · exact (pieceCoordinates_apart _ _ e).elim
  · exact (pieceCoordinates_apart _ _ e.symm).elim
  · rcases a with ⟨s, z, w⟩
    rcases b with ⟨u, z', w'⟩
    simp only [pieceCoordinates, PointLabel.tube.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    obtain rfl : w = w' := Subtype.ext e
    rfl

def coordinates : heightSplitting.Y.X → PointLabel decomposition :=
  pieceCoordinates ∘ (Equiv.ofBijective join join_bijective).symm

lemma coordinates_inj : Injective coordinates :=
  pieceCoordinates_inj.comp (Equiv.ofBijective join join_bijective).symm.injective

lemma coordinates_join (a) : coordinates (join a) = pieceCoordinates a :=
  congrArg pieceCoordinates ((Equiv.ofBijective join join_bijective).symm_apply_apply a)

lemma coordinates_seam (i x) :
    coordinates ((vertexInteriorInSeparator i).f x) = vertexLabel decomposition i x :=
  coordinates_join (.inl ⟨i, x⟩)

lemma coordinates_slotPoint (s z w) : coordinates (slotPoint s z w) = .tube s z w :=
  coordinates_join (.inr (s, z, w))

lemma coordinates_full (t) : t ∈ range coordinates ↔ Valid (.ambient true) t := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := join_bijective.2 y
    rw [coordinates_join]
    rcases a with ⟨i,x⟩|⟨s,z,w⟩
    · exact (vertexLabel_valid decomposition i x).full
    · exact joint_full decomposition s z w
  intro h
  rcases h.cover with ⟨i,h⟩ | ⟨s,z,w,rfl⟩
  · obtain ⟨x, rfl⟩ := (vertexLabel_range decomposition i _).mpr h
    exact ⟨_, coordinates_seam ..⟩
  · exact ⟨_, coordinates_slotPoint ..⟩

lemma westComplement_run (q : Port) (z : Angles) :
    split.tube (jointCharts.chart q z, Band.pos 0) ∈ (range (vertexInSeparator 3))ᶜ ↔ q.1 ≠ 3 := by
  rcases q with ⟨i, d⟩
  rw [← boundaryChart_compatibility, mem_compl_iff, run_vertexInSeparator,
      and_iff_left (show (Band.pos 0).val ≤ 0 from le_rfl)]

lemma westComplement_slotPoint (s z w) :
    slotPoint s z w ∈ (range (vertexInSeparator 3))ᶜ ↔
      Valid (.ambient false) (.tube (p := decomposition) s z w) := by
  by_cases l : w = ClosedBand.left 0
  · subst w
    rw [slotPoint_L, westComplement_run, ClosedBand.left_val]
    refine iff_of_true (lo_ne_three s) ⟨trivial, ?_⟩
    simp only [openSlot, left, right]
    split <;> norm_num [collarLength]

  by_cases r : w = ClosedBand.right 0
  · subst w
    rw [slotPoint_R, westComplement_run, ClosedBand.right_val, Valid, and_iff_right (by trivial)]
    simp only [openSlot, left, right]
    by_cases e : hi s = 3 <;> norm_num [e, collarLength]
  obtain ⟨u, rfl⟩ := (ClosedBand.mem_range_into _).mpr ⟨l, r⟩
  rw [← slotPoint_int]
  exact iff_of_true (slotInterior_disjoint_vertex _ ((slotInteriorEmbedding s).f (z, u)))
    ⟨trivial, slot_aperture false s u.prop⟩

lemma westComplement_coordinates (O : WestComplement decomposition) (y) :
    y ∈ range O.inclusion.f ↔ Valid (.ambient false) (coordinates y) := by
  have g : O.split.j = vertexInSeparator 3 := O.removed_eq
  erw [O.split.left_range, g]
  obtain ⟨a, rfl⟩ := join_bijective.2 y
  rcases a with ⟨i,x⟩|⟨s,z,w⟩
  · rw [join, coordinates_seam, (vertexLabel_valid decomposition i x).vertex_unionRegion,
      vertexInteriorInSeparator_f, mem_compl_iff, vertexInSeparator_mem]
    rfl
  · rw [join, coordinates_slotPoint]
    exact westComplement_slotPoint ..

lemma coordinates_run_half {i} (d : IncidentSlots i) (z : Angles) (t : Half) :
    coordinates (split.tube (jointCharts.chart ⟨i, d⟩ z, Band.pos t)) =
      collarLabel decomposition d z t := by
  rcases d with ⟨s,e|e⟩
  · subst i
    change coordinates (split.tube (jointCharts.chart (low s) z, _)) = collarLabel decomposition
      (low s).2 z _
    rw [← slotPoint_L, coordinates_slotPoint, collarLabel_low]
    rfl
  · subst i
    obtain ⟨z, rfl⟩ : ∃ y, (flipSlot s).act y = z := by
      have : flipSlot s = Leg.flip (hi s) s := (ite_eq_right (lo_lt s).ne).symm
      rw [this]
      exact ⟨_, flip_cancel ..⟩
    change coordinates (split.tube (jointCharts.chart (high s) _, _)) = collarLabel decomposition
      (high s).2 _ _
    rw [← slotPoint_R, coordinates_slotPoint, ClosedBand.right_apply, collarLabel_high]

lemma coordinates_run {i} (d : IncidentSlots i) (z : Angles) (t : Band)
    (ht : -(3/4) < t.val) :
    coordinates (split.tube (jointCharts.chart ⟨i, d⟩ z, t)) = collarLabel decomposition d z t := by
  rcases lt_or_ge t.val 0 with h|h
  · let u : OpenUnit := ⟨-t.val, neg_pos.mpr h, neg_lt.mpr t.prop.1⟩
    have hu : u.val < 3/4 := neg_lt.mp ht
    have e : (vertexInteriorInSeparator i).f (cuff decomposition d z u) =
        split.tube (jointCharts.chart ⟨i, d⟩ z, t) := by
      change split.left.f ((vertexInclusion i).inside ((Seams.vertex i).body.innerCollar
            ((boundaryCharts i).chart d z, u))) = _
      erw [(vertexInclusion i).map_innerCollar, boundaryChart_compatibility, split.left_innerCollar,
        show Band.neg (toHalf u) = t from Subtype.ext (neg_neg _)]
    rw [← e, coordinates_seam, vertexLabel_cuff _ _ _ hu, show -u.val = t.val from neg_neg _]
  · exact coordinates_run_half d z ⟨t, h, t.prop.2⟩

def chart (s : Slot) : Angles × ℝ → heightSplitting.Y.X := by
  letI : Nonempty heightSplitting.Y.X := ⟨slotPoint s (1, 1) (ClosedBand.left 0)⟩
  exact fun (z, w) => invFun coordinates (.tube s z w)

lemma chart_coordinates (s z w) (hw : w ∈ full) :
    coordinates (chart s (z, w)) = .tube s z w := by
  let : Nonempty heightSplitting.Y.X := ⟨slotPoint s (1, 1) (ClosedBand.left 0)⟩
  exact invFun_eq ((coordinates_full _).mpr ⟨trivial, hw⟩)

lemma pipe_dir : torusCylinder.inside.orientation = slotVertexInterior.orientation.neg := by
  rw [Manifold.Collars.cylinder_orientation, AnnularWords.Models.torus_dir',
      Manifold.Orientation.rightFirst_neg_left, ←Manifold.Orientation.withBand_eq]

lemma pipe_pos (s : Slot) :
    Manifold.Orientation.PreservesOrientation torusCylinder.inside.orientation
      heightSplitting.Y.orientation (slotInteriorInSeparator s).f := by
  rw [pipe_dir]
  exact (slotInteriorInSeparator s).preservesOrientation.negL

lemma inner_pos (s z) (w : Band) :
    Manifold.Orientation.PreservesOrientationAt cylinderOrientation heightSplitting.Y.orientation
      (chart s) (z, w) := by
  have c : chart s ∘ Prod.map id Subtype.val = (slotInteriorInSeparator s).f :=
    funext fun (z, w) => coordinates_inj (by
      change coordinates (chart s (z, w)) = _
      rw [chart_coordinates _ _ _ (slot_aperture true s w.prop), slotPoint_int, coordinates_slotPoint]; rfl)
  apply (SlotAtlas.cylinderInclusion_positive.pointwise (z, w)).of_comp_right
  rw [c]
  exact (pipe_pos s).pointwise _

lemma jointCharts_pos (q : Port) :
    Manifold.Orientation.PreservesOrientation torusCylinder.inside.orientation
      heightSplitting.Y.orientation
      (split.tube ∘ Prod.map (jointCharts.chart q) id) := by
  have h :=
    (positive_jointCharts q).prod (Manifold.Orientation.PreservesOrientation.identity
        Manifold.Orientation.bandOrientation)
  rw [←Manifold.Orientation.withBand_eq, ←Manifold.Orientation.withBand_eq] at h
  rw [pipe_dir]
  exact (h.comp split.pos_run).negL

lemma outer_pos {i} (d : IncidentSlots i) (z : Angles) (t : Band)
    (ht : -(3/4) < t.val) :
    Manifold.Orientation.PreservesOrientationAt cylinderOrientation heightSplitting.Y.orientation
      (chart d)
      ((Leg.flip i d).act z, fromJoint i d t) := by
  apply ((SlotAtlas.cylinderInclusion_positive.comp
    (compatibleHeight_fromJoint i d).prod_positive).pointwise (z, t)).of_comp_right
  apply ((jointCharts_pos ⟨i, d⟩).pointwise (z, t)).germ
  have c : Continuous (fun p : Angles × Band => p.2.val) := by fun_prop
  filter_upwards [c.continuousAt (isOpen_Ioi.mem_nhds ht)] with ⟨z, t⟩ ht
  have a : fromJoint i d t ∈ full :=
    fromJoint_mem_aperture (b := true) trivial d.prop ⟨ht, lt_trans t.prop.2 (by norm_num)⟩
  apply coordinates_inj
  exact (coordinates_run d z t ht).trans (chart_coordinates d _ _ a).symm

lemma chart_pos (s z w) (hw : w ∈ full) :
    Manifold.Orientation.PreservesOrientationAt cylinderOrientation heightSplitting.Y.orientation
      (chart s) (z, w) := by
  obtain ⟨l, r⟩ := hw
  unfold collarLength at *
  have aux (i) (h : Incident i s) (ht : toJoint i s w ∈ Ioo (-(3/4)) 1) :
      Manifold.Orientation.PreservesOrientationAt cylinderOrientation heightSplitting.Y.orientation (chart s) (z, w) := by
    rw [←from_to i s w, ←flip_cancel i s z]
    exact outer_pos ⟨s, h⟩ _
      ⟨_, lt_trans (by norm_num) ht.1, ht.2⟩ ht.1
  rcases le_or_gt w (-1) with L|L
  · apply aux (lo s) (Or.inl rfl)
    rw [toJoint, ite_eq_left rfl]; constructor <;> linarith
  rcases le_or_gt 1 w with R|R
  · apply aux (hi s) (Or.inr rfl)
    rw [toJoint, ite_eq_right (lo_lt s).ne]; constructor <;> linarith
  exact inner_pos s z ⟨w, L, R⟩

variable (O : WestComplement decomposition)

def inclusion : (c : Color) → Manifold.Collars.OrientedEmbedding (chamberSpace O c) heightSplitting.Y
  | .band => ⟨_,pipe_pos 0,(slotInteriorInSeparator 0).inj⟩
  | .vertex i => ⟨_,(vertexInteriorInSeparator i).preservesOrientation.negL,(vertexInteriorInSeparator i).inj⟩
  | .ambient true => .refl _
  | .ambient false => O.inclusion

lemma coordinates_slot (s z w) :
    coordinates ((slotInteriorInSeparator s).f (z, w)) = .tube s z w := by
  rw [slotPoint_int, coordinates_slotPoint]; rfl

lemma labels (c a) :
    (∃ x, coordinates ((inclusion O c).f x) = a) ↔ Valid c a := by
  cases c with
  | ambient b =>
    cases b
    · constructor
      · rintro ⟨x, rfl⟩
        exact (westComplement_coordinates O _).mp ⟨x, rfl⟩
      intro h
      obtain ⟨y, rfl⟩ := (coordinates_full _).mpr h.full
      obtain ⟨x, rfl⟩ := (westComplement_coordinates O y).mpr h
      exact ⟨x, rfl⟩
    · exact coordinates_full _
  | vertex i =>
    change (∃ x, coordinates ((vertexInteriorInSeparator i).f x) = _) ↔ _
    simp only [coordinates_seam]
    exact vertexLabel_range decomposition i a
  | band =>
    constructor
    · rintro ⟨⟨z, w⟩, rfl⟩
      change Valid _ (coordinates ((slotInteriorInSeparator 0).f _))
      rw [coordinates_slot]
      exact ⟨rfl, w.prop⟩
    intro h
    cases a with
    | core => exact h.1.elim
    | tube s z w =>
      obtain rfl : s = 0 := h.1
      exact ⟨(z, ⟨w, h.2⟩), coordinates_slot ..⟩

end SeparatorCoordinates

open SeparatorCoordinates

def restrictedDecomposition (O : WestComplement decomposition) : SlotAtlas O where
  embed := inclusion O
  full_id := rfl
  minus_inc := rfl
  vertex_map i := funext (vertexInteriorInSeparator_f i)
  label := coordinates
  name_inj := coordinates_inj
  range_label := labels O
  core_name _ _ h := (coordinates_seam ..).trans (vertexLabel_core h)
  lo_name s z h hh := (coordinates_seam ..).trans ((vertexLabel_cuff _ _ _ hh).trans (by
    rw [collarLabel_low, show -h.val-1 = -1-h.val by ring]))
  hi_name s z h hh := (coordinates_seam ..).trans ((vertexLabel_cuff _ _ _ hh).trans (by
    rw [collarLabel_high, sub_neg_eq_add]))
  torusCylinder_name := coordinates_slot 0
  joint_name := coordinates_slotPoint
  map := chart
  name_map := chart_coordinates
  regular := chart_pos

end Decomposition.Seams

end

end OAI.Geometry.ExoticSphere
