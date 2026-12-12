import OAI.Geometry.ExoticSphere.AnnularWords.AngularCoordinates
import OAI.Geometry.ExoticSphere.Decomposition.HeightAndSeams
import OAI.Geometry.ExoticSphere.SlotAction.Colors

/-!
Coordinates identify the regions at vertices, their collars and the omitted slots.
-/

/-! ## Coordinates for `SlotAction` ops -/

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

abbrev vertex (p : SeamDecomposition r) (i : Seam) := (p.cut.part i).toCollaredPiece.neg

abbrev torusCylinder := AnnularWords.models.torus.cylinder

abbrev chamber (O : WestComplement p) : Color → Manifold.Collars.CollaredPiece 2
  | .band => torusCylinder
  | .vertex i => vertex p i
  | .ambient true => r.Y.withoutBoundary
  | .ambient false => O.interior.withoutBoundary

abbrev chamberSpace (O : WestComplement p) (c : Color) : Manifold.Collars.OrientedManifold 3 :=
  (chamber O c).inside

abbrev collarLength : ℝ := 7/4

abbrev full : Set ℝ := Ioo (-collarLength) collarLength

/-- Left edge-coordinate endpoint. Non-root endpoints are at joints. -/
def left : Color → Slot → ℝ
  | .band, _ => -1
  | .vertex i, s => if lo s = i then -collarLength else 1
  | .ambient _, _ => -collarLength

def right : Color → Slot → ℝ
  | .band, _ => 1
  | .vertex i, s => if lo s = i then -1 else collarLength
  | .ambient true, _ => collarLength
  | .ambient false, s => if hi s = 3 then 1 else collarLength

abbrev openSlot (c : Color) (s : Slot) : Set ℝ :=
  Ioo (left c s) (right c s)

lemma depths (c) (s) :
    -collarLength ≤ left c s ∧ left c s < right c s ∧ right c s ≤ collarLength := by
  cases c with
  | band => norm_num [left,right,collarLength]
  | vertex i => by_cases e : lo s = i <;> norm_num [left,right,collarLength,e]
  | ambient b => cases b <;> by_cases e : hi s = 3 <;> norm_num [left,right,collarLength,e]

lemma aperture_full (c) (s) : openSlot c s ⊆ full :=
  Ioo_subset_Ioo (depths c s).1 (depths c s).2.2

lemma left_root (c) (s) :
    left c s = -collarLength ↔ lo s ∈ vertices c := by
  cases c with
  | band => norm_num [left,collarLength,vertices]
  | vertex i => by_cases e : lo s = i <;> norm_num [left,collarLength,e,vertices]
  | ambient b => exact iff_of_true rfl (low_live ..)

lemma right_root {c s} (h : s ∈ SlotAction.slots c) :
    right c s = collarLength ↔ hi s ∈ vertices c := by
  cases c with
  | band => norm_num [right,collarLength,vertices]
  | vertex i =>
    rcases h with e | e
    · subst i
      norm_num [right, collarLength, vertices, (lo_lt s).ne']
    · subst i
      simp [right, vertices, (lo_lt s).ne]
  | ambient b =>
    cases b
    · by_cases e : hi s = 3 <;> norm_num [right, collarLength, vertices, live, e]
    · exact iff_of_true rfl trivial

lemma slot_aperture (b s) : Band ⊆ openSlot (.ambient b) s := by
  apply Ioo_subset_Ioo
  · norm_num [left, collarLength]
  cases b
  · by_cases e : hi s = 3 <;> norm_num [right, collarLength, e]
  · norm_num [right, collarLength]

lemma vertex_aperture {b i} (hi' : i ∈ live b) {s} (hs : s ∈ SlotAction.slots (.vertex i)) :
    openSlot (.vertex i) s ⊆ openSlot (.ambient b) s := by
  cases b
  · refine Ioo_subset_Ioo (depths _ s).1 ?_
    rcases hs with e|e
    · by_cases h : hi s = 3 <;> norm_num [right, collarLength, h, e]
    · subst i
      exact le_trans (depths _ _).2.2 ((right_root (c := .ambient false) (s := s) (by trivial)).mpr
          hi').ge
  exact aperture_full _ _

abbrev cuff (p : SeamDecomposition r) {i : Seam} (d : IncidentSlots i) (z : Angles)
    (h : OpenUnit) : (vertex p i).inside.X :=
  (vertex p i).body.innerCollar ((p.seamBoundary i).chart d z, h)

def OutsideCollar {p : SeamDecomposition r} {i : Seam} (x : (vertex p i).inside.X) : Prop :=
  ∀ (d : IncidentSlots i) (z : Angles) (h : OpenUnit), h.val < 3/4 → x ≠ cuff p d z h

set_option genInjectivity true in
inductive PointLabel (p : SeamDecomposition r)
  | core (i : Seam) (x : (vertex p i).inside.X)
  | tube (s : Slot) (z : Angles) (w : ℝ)

def Valid (c : Color) : PointLabel p → Prop
  | .core i x => i ∈ vertices c ∧ OutsideCollar x
  | .tube s _ w => s ∈ SlotAction.slots c ∧ w ∈ openSlot c s

lemma Valid.full {c} {a : PointLabel p} (h : Valid c a) : Valid (.ambient true) a := by
  cases a
  · exact ⟨trivial, h.2⟩
  · exact ⟨trivial, aperture_full _ _ h.2⟩

lemma Valid.inUnionRegion {b i} {a : PointLabel p} (h : Valid (.vertex i) a) (hi : i ∈ live b) :
    Valid (.ambient b) a := by
  cases a with
  | core j x => exact ⟨(show j = i from h.1).symm ▸ hi,h.2⟩
  | tube _ _ _ => exact ⟨trivial,vertex_aperture hi h.1 h.2⟩

abbrev cylinderOrientation :=
  Manifold.Orientation.rightFirst AnnularWords.models.torus.orientation
    Manifold.Orientation.realOrientation

/-- Labels and orientation on all color windows. -/
structure SlotAtlas (O : WestComplement p) where
  embed (c : Color) : Manifold.Collars.OrientedEmbedding (chamberSpace O c) r.Y
  full_id : (embed (.ambient true)).f = id
  minus_inc : (embed (.ambient false)).f = O.inclusion.f
  vertex_map (i) : (embed (.vertex i)).f =
    r.seamInclusion ∘ (p.cut.incl i).point ∘ (vertex p i).interiorInclusion
  label : r.Y.X → PointLabel p
  name_inj : Injective label
  range_label (c) (a) :
    (∃ x, label ((embed c).f x) = a) ↔ Valid c a
  core_name (i x) (h : OutsideCollar x) :
    label ((embed (.vertex i)).f x) = .core i x
  lo_name (s z h) (hh : h.val < 3/4) :
    label ((embed (.vertex (lo s))).f (cuff p (low s).2 z h)) = .tube s z (-1-h.val)
  hi_name (s z h) (hh : h.val < 3/4) :
    label ((embed (.vertex (hi s))).f (cuff p (high s).2 ((flipSlot s).act z) h)) =
      .tube s z (1+h.val)
  torusCylinder_name (z w) : label ((embed .band).f (z, w)) = .tube 0 z w
  joint_name (s : Slot) (z : Angles) (w : ClosedBand) :
    label (r.slotInclusion ((p.slot.component s).point (z, w))) = .tube s z w
  map (s : Slot) : Angles × ℝ → r.Y.X
  name_map (s z w) (hw : w ∈ full) : label (map s (z, w)) = .tube s z w
  regular (s z w) (hw : w ∈ full) :
    Manifold.Orientation.PreservesOrientationAt cylinderOrientation r.Y.orientation (map s) (z, w)

namespace SlotAtlas

variable (W : SlotAtlas O)

abbrev pointLabel (c) (x : (chamberSpace O c).X) := W.label ((W.embed c).f x)

lemma pointLabel_inj (c) : Injective (W.pointLabel c) :=
  W.name_inj.comp (W.embed c).inj

lemma pointLabel_valid (c) (x) : Valid c (W.pointLabel c x) :=
  (W.range_label c _).mp ⟨x, rfl⟩

def pointOfLabel (c) (a : PointLabel p) (ha : Valid c a) : (chamberSpace O c).X :=
  ((W.range_label c a).mpr ha).choose

lemma pointLabel_read (c) (a ha) : W.pointLabel c (W.pointOfLabel c a ha) = a :=
  ((W.range_label c a).mpr ha).choose_spec

lemma pointLabel_full (x) : W.pointLabel (.ambient true) x = W.label x :=
  congrArg _ (congrFun W.full_id x)

lemma via_map {c x s z w} (h : W.pointLabel c x = .tube s z w) :
    (W.embed c).f x = W.map s (z, w) :=
  W.name_inj (h.trans
    (W.name_map _ _ _ (show Valid c (.tube s z w) from h ▸ W.pointLabel_valid c x).full.2).symm)

lemma cont_map (s) : ContinuousOn (W.map s) (Prod.snd ⁻¹' full) :=
  fun _ hx => (W.regular s _ _ hx).regular.contMDiffAt.continuousAt.continuousWithinAt

lemma closed_lake (c s) {K} (hc : IsCompact K) (hk : K ⊆ full) :
    IsClosed {x | ∃ z w, w ∈ K ∧ W.pointLabel c x = .tube s z w} := by
  have e : {x | ∃ z w, w ∈ K ∧ W.pointLabel c x = .tube s z w} =
      (W.embed c).f ⁻¹' (W.map s '' (univ ×ˢ K)) := by
    ext x
    constructor
    · rintro ⟨z, w, hk', h⟩
      exact ⟨(z, w), ⟨trivial, hk'⟩, (W.via_map h).symm⟩
    · rintro ⟨⟨z, w⟩, hw, h⟩
      exact ⟨z, w, hw.2, (congrArg W.label h.symm).trans (W.name_map _ _ _ (hk hw.2))⟩
  rw [e]
  have : T2Space r.Y.X := r.Y.hausdorff
  exact ((isCompact_univ.prod hc).image_of_continuousOn
    ((W.cont_map s).mono fun _ h => hk h.2)).isClosed.preimage (W.embed c).embedding.continuous

lemma near_core {c x i y} (h : W.pointLabel c x = .core i y)
    (K : Slot → Set ℝ) (hc : ∀ s, IsCompact (K s)) (hk : ∀ s, K s ⊆ full) :
    ∀ᶠ x' in 𝓝 x, ∀ {s z w}, W.pointLabel c x' = .tube s z w → w ∉ K s := by
  simp only [eventually_all]
  intro s
  have hx : ¬∃ z w, w ∈ K s ∧ W.pointLabel c x = .tube s z w := by simp [h]
  filter_upwards [((W.closed_lake c s (hc s) (hk s)).isOpen_compl.mem_nhds hx)]
    with x' hx' z w h' k
  exact hx' ⟨z, w, k, h'⟩

def tube (c s) (hs : s ∈ SlotAction.slots c) : Angles × ℝ → (chamberSpace O c).X := by
  classical
  let d := (exists_between (depths c s).2.1).choose
  have hd := (exists_between (depths c s).2.1).choose_spec
  exact fun (z, w) => if hw : w ∈ openSlot c s then
    W.pointOfLabel c (.tube s z w) ⟨hs, hw⟩ else W.pointOfLabel c (.tube s z d) ⟨hs, hd⟩

lemma pointLabel_tube {c s hs w} (hw : w ∈ openSlot c s) (z) :
    W.pointLabel c (W.tube c s hs (z, w)) = .tube s z w := by
  simp only [tube, dite_eq_left hw, pointLabel_read]

lemma recall_tube {c s x z w} (h : W.pointLabel c x = .tube s z w) (hs : s ∈ SlotAction.slots c) :
    W.tube c s hs (z, w) = x := by
  have v := W.pointLabel_valid c x
  rw [h] at v
  exact W.pointLabel_inj c ((W.pointLabel_tube v.2 z).trans h.symm)

lemma tube_pos {c s hs w} (hw : w ∈ openSlot c s) (z) :
    Manifold.Orientation.PreservesOrientationAt cylinderOrientation (chamberSpace O c).orientation
      (W.tube c s hs) (z, w) := by
  apply ((W.embed c).preservesOrientation.pointwise _).of_comp_left (W.embed c).inj
  apply (W.regular s z w (aperture_full _ _ hw)).germ
  filter_upwards [continuous_snd.continuousAt (isOpen_Ioo.mem_nhds hw)] with ⟨z, w⟩ hw
  exact (W.via_map (W.pointLabel_tube hw z)).symm

def vertexEmb (b i) (hi : i ∈ live b) :
    Manifold.Collars.OrientedEmbedding (vertex p i).inside (chamberSpace O (.ambient b)) := by
  let f (x) := W.pointOfLabel (.ambient b) _ ((W.pointLabel_valid (.vertex i) x).inUnionRegion hi)
  have e : (W.embed (.ambient b)).f ∘ f = (W.embed (.vertex i)).f :=
    funext fun _ => W.name_inj (W.pointLabel_read ..)
  exact {
    f := f
    preservesOrientation := (W.embed (.ambient b)).preservesOrientation.of_comp_left (W.embed (.ambient b)).inj
      (e.symm ▸ (W.embed (.vertex i)).preservesOrientation)
    inj := Injective.of_comp (e.symm ▸ (W.embed (.vertex i)).inj) }

lemma pointLabel_vertex (b i hi x) :
    W.pointLabel (.ambient b) ((W.vertexEmb b i hi).f x) = W.pointLabel (.vertex i) x :=
  W.pointLabel_read _ _ ((W.pointLabel_valid (.vertex i) x).inUnionRegion hi)

lemma vertex_range {b i hi y} :
    y ∈ range (W.vertexEmb b i hi).f ↔ Valid (.vertex i) (W.pointLabel (.ambient b) y) := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [pointLabel_vertex]
    exact W.pointLabel_valid ..
  · intro h
    obtain ⟨x, hx⟩ := (W.range_label _ _).mpr h
    exact ⟨x, W.pointLabel_inj _ ((W.pointLabel_vertex ..).trans hx)⟩

lemma vertex_full (i) :
    (W.vertexEmb true i trivial).f =
    r.seamInclusion ∘ (p.cut.incl i).point ∘ (vertex p i).interiorInclusion := by
  rw [← W.vertex_map]
  exact funext fun _ => W.name_inj ((W.pointLabel_full _).symm.trans (W.pointLabel_vertex ..))

lemma vertex_minus (i hi) :
    O.inclusion.f ∘ (W.vertexEmb false i hi).f = (W.vertexEmb true i trivial).f := by
  rw [vertex_full, ← W.vertex_map, ← W.minus_inc]
  exact funext fun _ => W.name_inj (W.pointLabel_vertex ..)

lemma cylinderInclusion_positive :
    Manifold.Orientation.PreservesOrientation torusCylinder.inside.orientation cylinderOrientation
      (Prod.map id Subtype.val) := by
  rw [Manifold.Collars.cylinder_orientation]
  exact (Manifold.Orientation.PreservesOrientation.identity _).prod
    Manifold.Orientation.positive_band_val

def slotEmb (b : Bool) (s : Slot) :
    Manifold.Collars.OrientedEmbedding torusCylinder.inside (chamberSpace O (.ambient b)) where
  f := W.tube (.ambient b) s trivial ∘ Prod.map id Subtype.val
  preservesOrientation := Manifold.Orientation.positive_of fun (z, w) => (cylinderInclusion_positive.pointwise _).comp
    (W.tube_pos (slot_aperture b s w.prop) z)
  inj := by
    rintro ⟨z, w⟩ ⟨z', w'⟩ e
    have := congrArg (W.pointLabel (.ambient b)) e
    change W.pointLabel _ (W.tube _ _ _ (z, _)) = W.pointLabel _ (W.tube _ _ _ (z', _)) at this
    rw [W.pointLabel_tube (slot_aperture _ _ w.2), W.pointLabel_tube
        (slot_aperture _ _ w'.2)] at this
    injection this with _ h g
    exact Prod.ext h (Subtype.ext g)

lemma pointLabel_slot (b s z w) :
    W.pointLabel (.ambient b) ((W.slotEmb b s).f (z, w)) = .tube s z w :=
  W.pointLabel_tube (c := .ambient b) (s := s) (hs := trivial) (slot_aperture b s w.prop) _

lemma slot_full (s z w) :
    (W.slotEmb true s).f (z, w) = r.slotInclusion ((p.slot.component s).point
        (z, ClosedBand.into w)) :=
  W.name_inj (((W.pointLabel_full _).symm.trans (W.pointLabel_slot ..)).trans
      (W.joint_name s z (ClosedBand.into w)).symm)

lemma slot_minus (s) :
    O.inclusion.f ∘ (W.slotEmb false s).f = (W.slotEmb true s).f := by
  rw [← W.minus_inc]
  funext ⟨z, w⟩
  exact W.name_inj ((W.pointLabel_slot ..).trans
    ((W.pointLabel_full _).symm.trans (W.pointLabel_slot ..)).symm)

lemma slot_range {b s y} :
    y ∈ range (W.slotEmb b s).f ↔
      ∃ z w, w ∈ Band ∧ W.pointLabel (.ambient b) y = .tube s z w := by
  constructor
  · rintro ⟨⟨z, w⟩, rfl⟩
    exact ⟨z, w, w.prop, W.pointLabel_slot ..⟩
  · rintro ⟨z, w, hw, h⟩
    exact ⟨(z, ⟨w, hw⟩), W.pointLabel_inj _ ((W.pointLabel_slot ..).trans h.symm)⟩

end SlotAtlas
end CollarSlots

end

end OAI.Geometry.ExoticSphere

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

lemma Valid.beyond_endpoint {i s z w} (h : Valid (.vertex i) (.tube s z w : PointLabel p)) :
    lo s = i ∧ w < -1 ∨ hi s = i ∧ 1 < w := by
  rcases h with ⟨e | e,h₁,h₂⟩
  · exact Or.inl ⟨e, by simpa [right, e] using h₂⟩
  · subst i
    exact Or.inr ⟨rfl, by simpa [left, (lo_lt s).ne] using h₁⟩

lemma Valid.unique_owner {i j} {t : PointLabel p} (h : Valid (.vertex i) t)
    (k : Valid (.vertex j) t) :
    i = j := by
  cases t with
  | core _ _ => exact (Eq.symm h.1).trans k.1
  | tube s z w =>
    rcases h.beyond_endpoint with ⟨rfl,h⟩|⟨rfl,h⟩ <;>
      rcases k.beyond_endpoint with ⟨rfl,k⟩|⟨rfl,k⟩ <;>
      first | rfl | exfalso; linarith

namespace SlotAtlas

variable (W : SlotAtlas O) (b : Bool)

abbrev vertexIn (i : live b) := W.vertexEmb b i i.property

lemma vertex_disjoint : Pairwise fun i j =>
    Disjoint (range (W.vertexIn b i).f) (range (W.vertexIn b j).f) :=
  fun _ _ ne => Set.disjoint_left.mpr fun _ hy ky => ne <|
    Subtype.ext ((W.vertex_range.mp hy).unique_owner (W.vertex_range.mp ky))

lemma slot_disjoint : Pairwise fun s t =>
    Disjoint (range (W.slotEmb b s).f) (range (W.slotEmb b t).f) := by
  intro s t ne
  apply Set.disjoint_left.mpr
  intro x h k
  obtain ⟨_, _, _, e⟩ := W.slot_range.mp h
  obtain ⟨_, _, _, f⟩ := W.slot_range.mp k
  cases e.symm.trans f
  exact ne rfl

lemma vertex_slot_disjoint (i : live b) (s : Slot) :
    Disjoint (range (W.vertexIn b i).f) (range (W.slotEmb b s).f) := by
  apply Set.disjoint_left.mpr
  intro x h k
  obtain ⟨_, _, ⟨hl, hr⟩, e⟩ := W.slot_range.mp k
  have hv := W.vertex_range.mp h
  rw [e] at hv
  rcases hv.beyond_endpoint with ⟨_,h⟩|⟨_,h⟩ <;> linarith

end SlotAtlas
end CollarSlots

end

end OAI.Geometry.ExoticSphere
