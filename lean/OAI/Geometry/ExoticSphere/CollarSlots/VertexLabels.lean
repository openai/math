import OAI.Geometry.ExoticSphere.CollarSlots.CuffCoordinates

/-!
Boundary labels determine the induced vertex objects.
-/

/-! ## Vertex labels -/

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

open Leg
variable {i j : Seam} {s : Slot} {z : Angles} {w : ℝ}

def collarLabel (p : SeamDecomposition r) {i} (d : IncidentSlots i) (z : Angles) (w : ℝ) :
    PointLabel p :=
  .tube d ((flip i d).act z) (fromJoint i d w)

lemma collarLabel_inj {d d' : IncidentSlots i} {z z'} {w w'}
    (e : collarLabel p d z w = collarLabel p d' z' w') :
    d = d' ∧ z = z' ∧ w = w' := by
  simp only [collarLabel, PointLabel.tube.injEq] at e
  obtain rfl : d = d' := Subtype.ext e.1
  refine ⟨rfl, ?_, ?_⟩
  · simpa only [flip_cancel] using congrArg (flip i d).act e.2.1
  · simpa only [to_from] using congrArg (toJoint i d) e.2.2

lemma collarLabel_valid {d : IncidentSlots i} :
    Valid (.vertex i) (collarLabel p d z w) ↔ w ∈ leg :=
  (and_iff_right d.prop).trans (leg_iff ..)

lemma collarLabel_flip (d : IncidentSlots i) (z w) :
    collarLabel p d ((flip i d).act z) (toJoint i d w) = .tube d z w := by
  rw [collarLabel, flip_cancel, from_to]

lemma collarLabel_low (s z w) :
    collarLabel p (low s).2 z w = .tube s z (w-1) := by
  change PointLabel.tube s ((flip (lo s) s).act z) (fromJoint (lo s) s w) = _
  rw [Leg.flip, ite_eq_left rfl, fromJoint, ite_eq_left rfl, TorusMatrix.one_act]

lemma collarLabel_high (s z w) :
    collarLabel p (high s).2 ((flipSlot s).act z) w = .tube s z (1-w) := by
  have : flipSlot s = flip (hi s) s :=
    (ite_eq_right (lo_lt s).ne).symm
  rw [this]
  change PointLabel.tube s ((flip (hi s) s).act _) (fromJoint (hi s) s w) = _
  rw [flip_cancel, fromJoint, ite_eq_right (lo_lt s).ne]

lemma cuff_inj {d d' : IncidentSlots i} {z z' h h'}
    (e : cuff p d z h = cuff p d' z' h') :
    d = d' ∧ z = z' ∧ h = h' := by
  let c := (vertex p i).body
  have a := c.collar.emb.injective
    (((c.map_innerCollar _).symm.trans (congrArg c.inner.f e)).trans (c.map_innerCollar _))
  have b := (p.seamBoundary i).chart_eq_iff.mp (congrArg Prod.fst a)
  exact ⟨b.1, b.2, Subtype.ext (congrArg (fun x : Half => x.val) (congrArg Prod.snd a))⟩

inductive HasLabel (p : SeamDecomposition r) (i : Seam) :
    (vertex p i).inside.X → PointLabel p → Prop
  | core (x) (h : OutsideCollar x) : HasLabel p i x (.core i x)
  | face (d : IncidentSlots i) (z : Angles) (t : OpenUnit) (ht : t.val < 3/4) :
      HasLabel p i (cuff p d z t) (collarLabel p d z (-t))

lemma HasLabel.total (x) : ∃ a, HasLabel p i x a := by
  by_cases h : OutsideCollar x
  · exact ⟨_, .core x h⟩
  · unfold OutsideCollar at h
    push Not at h
    obtain ⟨d, z, t, ht, rfl⟩ := h
    exact ⟨_, .face d z t ht⟩

def vertexLabel (p : SeamDecomposition r) (i : Seam) (x : (vertex p i).inside.X) : PointLabel p :=
  (HasLabel.total x).choose

lemma hasLabel_vertexLabel (x) : HasLabel p i x (vertexLabel p i x) :=
  (HasLabel.total x).choose_spec

lemma vertexLabel_core {x : (vertex p i).inside.X} (h : OutsideCollar x) :
    vertexLabel p i x = .core i x := by
  have k := hasLabel_vertexLabel x
  generalize vertexLabel p i x = a at *
  cases k with
  | core => rfl
  | face d z t ht => exact (h d z t ht rfl).elim

lemma vertexLabel_cuff (d : IncidentSlots i) (z : Angles) (t : OpenUnit) (ht : t.val < 3/4) :
    vertexLabel p i (cuff p d z t) = collarLabel p d z (-t) := by
  generalize e : cuff p d z t = x
  have k := hasLabel_vertexLabel x
  generalize vertexLabel p i x = a at *
  cases k with
  | core _ h => exact (h d z t ht e.symm).elim
  | face => obtain ⟨rfl,rfl,rfl⟩ := cuff_inj e; rfl

lemma vertexLabel_inj : Injective (vertexLabel p i) := by
  intro x y e
  have hx := hasLabel_vertexLabel x
  have hy := hasLabel_vertexLabel y
  generalize vertexLabel p i x = a at *
  generalize vertexLabel p i y = b at *
  cases hx <;> cases hy
  · cases e; rfl
  · cases e
  · cases e
  · rename_i t _ _ _ t' _
    obtain ⟨rfl, rfl, h⟩ := collarLabel_inj e
    obtain rfl : t = t' := Subtype.ext (neg_injective h)
    rfl

lemma vertexLabel_valid (p : SeamDecomposition r) (i x) :
    Valid (.vertex i) (vertexLabel p i x) := by
  have k := hasLabel_vertexLabel x
  generalize vertexLabel p i x = a at *
  cases k with
  | core _ h => exact ⟨rfl,h⟩
  | face _ _ t ht => exact collarLabel_valid.mpr ⟨neg_lt_neg ht,neg_lt_zero.mpr t.prop.1⟩

lemma vertexLabel_range (p : SeamDecomposition r) (i a) :
    a ∈ range (vertexLabel p i) ↔ Valid (.vertex i) a := by
  constructor
  · rintro ⟨x, rfl⟩
    exact vertexLabel_valid ..
  intro h
  cases a with
  | core j x =>
    obtain rfl : j = i := h.1
    exact ⟨x, vertexLabel_core h.2⟩
  | tube s z w =>
    obtain ⟨l, r⟩ := (leg_to ..).mpr h.2
    let t : OpenUnit := ⟨-toJoint i s w, by constructor <;> linarith⟩
    have ht : t.val < 3/4 := by dsimp [t]; linarith
    refine ⟨cuff p (⟨s, h.1⟩ : IncidentSlots i) ((flip i s).act z) t, ?_⟩
    rw [vertexLabel_cuff _ _ _ ht, show -t.val = toJoint i s w from neg_neg _]
    exact collarLabel_flip ⟨s, h.1⟩ z w

lemma Valid.vertex_side (h : Valid (.vertex i) (.tube (p := p) s z w)) :
    lo s = i ∧ w < -1 ∨ hi s = i ∧ 1 < w := by
  rcases h.1 with e|e
  · exact .inl ⟨e, by simpa only [right, e, ite_true] using h.2.2⟩
  · subst i
    exact .inr ⟨rfl, by simpa only [left, ite_eq_right (lo_lt s).ne] using h.2.1⟩

lemma Valid.vertex_unique {a : PointLabel p} (h : Valid (.vertex i) a) (h' : Valid (.vertex j) a) :
    i = j := by
  cases a with
  | core k x => exact (show k = i from h.1).symm.trans h'.1
  | tube _ _ _ =>
    rcases h.vertex_side with ⟨rfl,_⟩|⟨rfl,_⟩ <;>
      rcases h'.vertex_side with ⟨rfl,_⟩|⟨rfl,_⟩ <;>
      first | rfl | exfalso; linarith

lemma joint_vertex (p : SeamDecomposition r) (s z) (w : ClosedBand) (i) :
    ¬Valid (.vertex i) (.tube (p := p) s z w) := by
  obtain ⟨l, r⟩ := w.prop
  intro h
  rcases h.vertex_side with ⟨_,_⟩|⟨_,_⟩ <;> linarith

lemma Valid.vertex_unionRegion {a : PointLabel p} (h : Valid (.vertex i) a) (b) :
    Valid (.ambient b) a ↔ i ∈ live b := by
  refine ⟨?_, h.inUnionRegion⟩
  intro g
  cases b
  · cases a with
    | core j x =>
      obtain rfl : j = i := h.1
      exact g.1
    | tube s z w =>
      rintro rfl
      rcases h.vertex_side with ⟨e,_⟩|⟨e,t⟩
      · exact lo_ne_three s e
      · have : w < 1 := by simpa only [right,e,ite_true] using g.2.2
        exact this.not_gt t
  · trivial

lemma joint_full (p : SeamDecomposition r) (s z) (w : ClosedBand) :
    Valid (.ambient true) (.tube (p := p) s z w) := by
  obtain ⟨l, r⟩ := w.prop
  refine ⟨trivial, ?_⟩
  simp only [openSlot, left, right, collarLength]
  constructor <;> linarith

lemma Valid.cover {a : PointLabel p} (h : Valid (.ambient true) a) :
    (∃ i, Valid (.vertex i) a) ∨ ∃ s z, ∃ w : ClosedBand, a = .tube s z w := by
  cases a with
  | core i x => exact .inl ⟨i,rfl,h.2⟩
  | tube s z w =>
    rcases lt_or_ge w (-1) with l|l
    · refine .inl ⟨lo s, Or.inl rfl, ?_⟩
      rw [openSlot, left, right, ite_eq_left rfl, ite_eq_left rfl]
      exact ⟨h.2.1, l⟩
    rcases lt_or_ge 1 w with r|r
    · refine .inl ⟨hi s, Or.inr rfl, ?_⟩
      rw [openSlot, left, right, ite_eq_right (lo_lt s).ne, ite_eq_right (lo_lt s).ne]
      exact ⟨r, h.2.2⟩
    exact .inr ⟨s, z, ⟨w, l, r⟩, rfl⟩

end CollarSlots

end

end OAI.Geometry.ExoticSphere
