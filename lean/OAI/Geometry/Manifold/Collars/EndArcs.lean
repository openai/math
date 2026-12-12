import OAI.Geometry.Manifold.CollaredManifolds

/-!
Arclength parametrizes arcs through both seams on the boundary of a rounded prism.
-/

namespace OAI.Geometry.Manifold.Collars.Prism

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

inductive End | top | bottom

/-- Arclength interval. -/
abbrev Wide := Ioo (-2 : ℝ) 2

abbrev wideAtlas : SmoothStructure Wide 1 := intervalAtlas _ _

abbrev wideManifold : OpenManifold 1 := ⟨Wide, wideAtlas⟩

namespace End

def leg {X : Type} : End → X → X ⊕ X
  | top => Sum.inl
  | bottom => Sum.inr

lemma leg_injective {X : Type} {x y : X} {e e' : End} (h : e.leg x = e'.leg y) :
    e = e' ∧ x = y := by cases e <;> cases e' <;> injection h <;> constructor <;> trivial

lemma leg_onto {X : Type} (z : X ⊕ X) : ∃ e : End, ∃ x : X, e.leg x = z := by
  cases z with
  | inl x => exact ⟨End.top, x, rfl⟩
  | inr x => exact ⟨End.bottom, x, rfl⟩

lemma leg_local (e : End) {n : ℕ} (M : OpenManifold n) :
    M.atlas.LocalDiffeo (M.sum M).atlas e.leg := by
  cases e
  · exact M.atlas.localDiffeo_inl M.atlas
  exact M.atlas.localDiffeo_inr M.atlas

def depth : End → Half → ClosedBand
  | top => ClosedBand.left
  | bottom => ClosedBand.right

def collarCoord : End → OpenUnit → Band
  | top => ClosedBand.innerLeft
  | bottom => ClosedBand.innerRight

lemma depth_join (e : End) (u : OpenUnit) :
    e.depth (toHalf u) = ClosedBand.into (e.collarCoord u) := by cases e <;> rfl

def zeroShut : ClosedBand := ⟨0, by norm_num⟩

lemma depth_ne (e : End) (u : Half) : e.depth u ≠ zeroShut := by
  intro h
  have d : (e.depth u).1 = 0 := congrArg Subtype.val h
  have l := u.2.2
  cases e
  · change u.1 - 1 = 0 at d
    linarith
  change (ClosedBand.right _).1 = _ at d
  rw [ClosedBand.right_apply] at d
  linarith

lemma depth_span (h : ClosedBand) : h = zeroShut ∨ ∃ e : End, ∃ u, e.depth u = h := by
  rcases lt_trichotomy h.val 0 with l|z|p
  · exact Or.inr ⟨End.top, ⟨1+h.val, by linarith [h.2.1], by linarith⟩,
      Subtype.ext (by change 1+_ - 1 = _; ring)⟩
  · exact Or.inl (Subtype.ext z)
  exact Or.inr ⟨End.bottom, ⟨1-h.val, by linarith [h.2.2], by linarith⟩,
    Subtype.ext ((ClosedBand.right_apply _).trans (sub_sub_cancel _ _))⟩

def rad : End → Half → Band
  | top => Band.pos
  | bottom => Band.neg

lemma rad_zero (e : End) : e.rad 0 = 0 := by
  cases e; rfl; exact Subtype.ext (neg_zero)

lemma rad_injective (e : End) : Injective e.rad := by
  intro u v h
  cases e
  · exact Subtype.ext (congrArg (Subtype.val : Band → ℝ) h)
  exact Subtype.ext (neg_injective (congrArg Subtype.val h))

lemma rad_overlap {u v : Half} (h : End.bottom.rad u = End.top.rad v) :
    u = 0 ∧ v = 0 := by
  have huv : - u.val = v.val := congrArg Subtype.val h
  constructor
  · apply Subtype.ext; change _ = 0; linarith [u.2.1, v.2.1]
  · apply Subtype.ext; change _ = 0; linarith [u.2.1, v.2.1]

lemma rad_span (w : Band) : ∃ e : End, ∃ u, e.rad u = w := by
  rcases Band.pos_or_neg w with ⟨u,rfl⟩|⟨u,rfl⟩
  · exact ⟨End.top, u, rfl⟩
  exact ⟨End.bottom, u, rfl⟩

lemma rad_continuous (e : End) : Continuous e.rad := by
  cases e
  · exact continuous_subtype_val.subtype_mk _
  exact continuous_subtype_val.neg.subtype_mk _

lemma rad_local (e : End) : unitIntervalAtlas.LocalDiffeo bandAtlas (e.rad ∘ toHalf) := by
  cases e
  · exact localDiffeo_posBand
  exact localDiffeo_negBand

/-- Arclength on slit collar. -/
def along : End → Band → Wide
  | top, w => ⟨1+w.val, by linarith [w.2.1], by linarith [w.2.2]⟩
  | bottom, w => ⟨-(1+w.val), by linarith [w.2.2], by linarith [w.2.1]⟩

lemma along_ne (e : End) (w : Band) : (e.along w).val ≠ 0 := by
  cases e <;> dsimp [along] <;> linarith [w.2.1]

lemma along_injective {e e' : End} {w w' : Band} (h : e.along w = e'.along w') :
    e = e' ∧ w = w' := by
  have h' := congrArg Subtype.val h
  cases e <;> cases e' <;> dsimp [along] at h'
  · exact ⟨rfl, Subtype.ext (by linarith)⟩
  · linarith [w.2.1, w'.2.1]
  · linarith [w.2.1, w'.2.1]
  · exact ⟨rfl, Subtype.ext (by linarith)⟩

lemma along_span (w : Wide) (hne : w.val ≠ 0) : ∃ e : End, ∃ v, e.along v = w := by
  rcases lt_or_gt_of_ne hne with l|p
  · refine ⟨End.bottom, ⟨-1-w.val, by linarith, by linarith [w.2.1]⟩, ?_⟩
    exact Subtype.ext (by dsimp [along]; ring)
  refine ⟨End.top, ⟨w.val-1, by linarith, by linarith [w.2.2]⟩, ?_⟩
  exact Subtype.ext (by dsimp [along]; ring)

lemma along_local (e : End) : bandAtlas.LocalDiffeo wideAtlas e.along := by
  apply localDiffeo_interval
  cases e
  · rw [show (fun x : Band => (End.top.along x).1) =
        (fun z : ℝ => 1*z+1) ∘ Subtype.val from by
      funext x; change 1+_ = _ * _ + _; ring]
    exact SmoothStructure.LocalDiffeo.comp (localDiffeo_val _ _)
      (localDiffeo_affine _ _ one_ne_zero)
  rw [show (fun x : Band => (End.bottom.along x).1) =
        (fun z : ℝ => -1*z+ -1) ∘ Subtype.val from by
      funext x; change -(_+_) = _ * _ + _; ring]
  exact SmoothStructure.LocalDiffeo.comp (localDiffeo_val _ _) (localDiffeo_affine _ _
      (neg_ne_zero.mpr one_ne_zero))

end End

def center (h : ClosedBand) : Wide := ⟨-h.val, by linarith [h.2.2], by linarith [h.2.1]⟩

lemma center_local : bandAtlas.LocalDiffeo wideAtlas (center ∘ ClosedBand.into) :=
  localDiffeo_interval bandAtlas _ (SmoothStructure.LocalDiffeo.comp reflection.isLocalDiffeomorph
      (localDiffeo_val _ _))

lemma center_depth (e : End) (u : Half) :
    center (e.depth u) = e.along (Band.neg u) := by
  cases e <;> apply Subtype.ext
  · change -(_-_) = _+ - u.val; ring
  · change -(-(_-_)) = -(_+ - u.val); ring

variable {n : ℕ} {W : CompactPiece (n+1)} (t : Prism W)

abbrev face (e : End) : t.page.X → W.bd.X := t.slit.j ∘ e.leg

lemma face_embedding (e : End) : Topology.IsClosedEmbedding (t.face e) := by
  cases e
  · exact t.slit.pushout.closed_right.comp Topology.IsClosedEmbedding.inl
  exact t.slit.pushout.closed_right.comp Topology.IsClosedEmbedding.inr

lemma face_injective {e e' : End} {x x' : t.page.X} (h : t.face e x = t.face e' x') :
    e = e' ∧ x = x' :=
  End.leg_injective (t.slit.pushout.closed_right.injective h)

lemma face_local (e : End) :
    t.page.body.inner.domain.atlas.LocalDiffeo W.bd.atlas (t.face e ∘ t.page.body.inner.f) := by
  cases e
  · exact SmoothStructure.LocalDiffeo.comp (t.page.body.inner.domain.atlas.localDiffeo_inl _)
      t.smoothCut.blue
  exact SmoothStructure.LocalDiffeo.comp (t.page.body.inner.domain.atlas.localDiffeo_inr _)
    t.smoothCut.blue

lemma pipe_at (e : End) (y : t.page.bd.X) (u : Half) :
    (Cylinder.manifold t.page.bd).collar.map (e.leg y,u) = (y,e.depth u) := by cases e <;> rfl

lemma plus_at (e : End) (y : t.page.bd.X) (u : Half) :
    (t.page.body.sum t.page.body).collar.map (e.leg y, u) =
      e.leg (t.page.body.collar.map (y,u)) := by cases e <;> rfl

lemma pipe_zero_far (y : t.page.bd.X) :
    (y, End.zeroShut) ∉ range (Cylinder.manifold t.page.bd).collar.map := by
  rintro ⟨⟨z, u⟩, h⟩
  obtain ⟨e, x, rfl⟩ := End.leg_onto z
  exact e.depth_ne u (congrArg Prod.snd ((t.pipe_at e x u).symm.trans h))

/-- Arclength chart through the two seams. -/
def arc (p : t.page.bd.X × Wide) : W.bd.X :=
  if h : p.2.val ≠ 0 then
    t.slit.tube ((End.along_span p.2 h).choose.leg p.1,
      (End.along_span p.2 h).choose_spec.choose)
  else t.side (p.1, End.zeroShut)

lemma arc_along (e : End) (y : t.page.bd.X) (w : Band) :
    t.arc (y, e.along w) = t.slit.tube (e.leg y, w) := by
  have h := End.along_span (e.along w) (e.along_ne w)
  obtain ⟨he, hw⟩ := End.along_injective h.choose_spec.choose_spec
  exact (dite_eq_left (e.along_ne w)).trans
    (congrArg _ (Prod.ext (congrArg (fun j : End => j.leg y) he) hw))

lemma arc_center (y : t.page.bd.X) (h : ClosedBand) :
    t.arc (y, center h) = t.side (y, h) := by
  rcases End.depth_span h with rfl|⟨e,u,rfl⟩
  · unfold arc
    exact dite_eq_right (not_not.mpr (show - (0 : ℝ) = 0 from neg_zero))
  rw [center_depth, t.arc_along, t.slit.tube_neg]
  exact congrArg t.side (t.pipe_at _ _ _)

lemma arc_outer (e : End) (y : t.page.bd.X) (u : Half) :
    t.arc (y, e.along (Band.pos u)) = t.face e (t.page.body.collar.map (y, u)) := by
  rw [t.arc_along, t.slit.tube_pos]
  exact congrArg t.slit.j (t.plus_at _ _ _)

lemma wide_span (a : Wide) :
    a = center End.zeroShut ∨ ∃ e : End, ∃ w, a = e.along w := by
  by_cases h : a.val = 0
  · exact Or.inl (Subtype.ext (h.trans neg_zero.symm))
  obtain ⟨e, w, rfl⟩ := End.along_span a h
  exact Or.inr ⟨e, w, rfl⟩

lemma arc_injective : Injective t.arc := by
  rintro ⟨y, a⟩ ⟨y', a'⟩ h
  rcases wide_span a with rfl|⟨e,w,rfl⟩ <;>
    rcases wide_span a' with rfl|⟨e',w',rfl⟩
  · rw [t.arc_center, t.arc_center] at h
    exact Prod.ext ((Prod.mk.inj (t.slit.pushout.closed_left.injective h)).1) rfl
  · rw [t.arc_center, t.arc_along] at h
    exact (t.pipe_zero_far y ((t.slit.mem_tube_left _).1 ⟨_, h.symm⟩)).elim
  · rw [t.arc_center, t.arc_along] at h
    exact (t.pipe_zero_far y' ((t.slit.mem_tube_left _).1 ⟨_, h⟩)).elim
  · rw [t.arc_along, t.arc_along] at h
    obtain ⟨hy, rfl⟩ := Prod.mk.inj (t.slit.isOpenEmbedding_tube.injective h)
    obtain ⟨rfl, rfl⟩ := End.leg_injective hy
    rfl

lemma arc_span (z : W.bd.X) :
    z ∈ range t.arc ∨ ∃ e : End, ∃ x, t.face e x = z := by
  rcases t.slit.pushout.onto z with ⟨⟨y,h⟩,rfl⟩|⟨x,rfl⟩
  · exact Or.inl ⟨_, t.arc_center y h⟩
  obtain ⟨e, x, rfl⟩ := End.leg_onto x
  exact Or.inr ⟨e, x, rfl⟩

lemma face_mem_arc (e : End) (x : t.page.X) :
    t.face e x ∈ range t.arc ↔ x ∈ range t.page.body.collar.map := by
  constructor
  · rintro ⟨⟨y, a⟩, h⟩
    rcases wide_span a with rfl|⟨e',w,rfl⟩
    · rw [t.arc_center] at h
      obtain ⟨z, hz, -⟩ := (t.slit.pushout.eq_iff _ _).1 h
      exact (t.pipe_zero_far y ⟨(z, 0), hz⟩).elim
    rw [t.arc_along] at h
    have k : t.slit.j (e.leg x) ∈ range t.slit.swap.tube :=
      ⟨_, (t.slit.tube_swap_reflect (e'.leg y) w).trans h⟩
    obtain ⟨⟨z, u⟩, hz⟩ := (t.slit.swap.mem_tube_left _).1 k
    obtain ⟨e'', v, rfl⟩ := End.leg_onto z
    exact ⟨_, (End.leg_injective ((t.plus_at _ _ _).symm.trans hz)).2⟩
  rintro ⟨⟨y, u⟩, rfl⟩
  exact ⟨_, t.arc_outer _ _ _⟩

lemma arc_local :
    (t.page.bd.atlas.prod wideAtlas).LocalDiffeo W.bd.atlas t.arc := by
  have mid : (t.page.bd.atlas.prod bandAtlas).LocalDiffeo W.bd.atlas
      (t.arc ∘ Prod.map id (center ∘ ClosedBand.into)) := by
    let f : t.page.bd.X × Band → W.bd.X := t.side ∘ Prod.map id ClosedBand.into
    rw [show t.arc ∘ Prod.map id (center ∘ ClosedBand.into) = f from
      funext fun p => t.arc_center p.1 (ClosedBand.into p.2)]
    exact t.smoothCut.red
  have arm (e : End) : (t.page.bd.atlas.prod bandAtlas).LocalDiffeo W.bd.atlas
      (t.arc ∘ Prod.map id e.along) := by
    let f : t.page.bd.X × Band → W.bd.X := t.slit.tube ∘ Prod.map e.leg id
    rw [show t.arc ∘ Prod.map id e.along = f from
      funext fun p => t.arc_along e p.1 p.2]
    exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod
        (e.leg_local _) bandAtlas.id_local) t.smoothCut.tube_local
  rintro ⟨y, a⟩
  rcases wide_span a with rfl|⟨e,w,rfl⟩
  · exact SmoothStructure.LocalDiffeoAt.cancel_right
      (SmoothStructure.LocalDiffeo.prod t.page.bd.atlas.id_local center_local (y, 0)) (mid _)
  exact SmoothStructure.LocalDiffeoAt.cancel_right
    (SmoothStructure.LocalDiffeo.prod t.page.bd.atlas.id_local e.along_local (y, w)) (arm e _)

lemma arc_embedding : Topology.IsOpenEmbedding t.arc :=
  SmoothStructure.LocalDiffeo.isOpenEmbedding t.arc_local t.arc_injective

end

end OAI.Geometry.Manifold.Collars.Prism
