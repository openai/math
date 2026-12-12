import OAI.Geometry.ExoticSphere.VertexCharge.PointFamilies

/-!
The free boundary components of a vertex carry disjoint collar placements.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open Decomposition Skein.FramedFamily Skein.FramedCurve Skein.TorusSlopes
open Manifold.Gluing Manifold.Cutting Manifold.Surface Manifold.TorusGluing
open Set Function Filter _root_.Topology

variable {P : Manifold.Collars.OrientedManifold 2}

def collarBundle (f : Manifold.Collars.OrientedEmbedding AnnularWords.models.annulus P) :
    Manifold.Collars.OrientedEmbedding thickenedTorus (body P) where
  f := Prod.map id f.f ∘ Skein.SolidTorus.unroll.f
  inj := (injective_id.prodMap f.inj).comp Skein.SolidTorus.unroll.inj
  preservesOrientation := Skein.SolidTorus.unroll.preservesOrientation.comp ((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod f.preservesOrientation)

private local instance : T2Space (body P).X := (body P).hausdorff

variable (f : Manifold.Collars.OrientedEmbedding AnnularWords.models.annulus P)

lemma collarBundle_apply (z w : Circle) (h : Band) :
    (collarBundle f).f ((z, w), h) = (z, f.f (w, h)) := rfl

lemma d_collarBundle (z w : Circle) (h : Band) (dz : ℝ) :
    derivAt thickenedTorus.toOpenManifold (body P).toOpenManifold (collarBundle f).f ((z, w), h)
      (verticalVector dz) =
      (0, derivAt annulus P.toOpenManifold f.f (w, h) (0, dz)) := by
  have s :
      SmoothAt ((smoothCircle.prod smoothCircle).prod openBand) (smoothCircle.prod P.toOpenManifold)
      (collarBundle f).f ((z, w), h) := (placeHere (collarBundle f) _).smoothAt
  have g : SmoothAt annulus P.toOpenManifold f.f (w, h) := (placeHere f _).smoothAt
  refine (s.d_slice dz).symm.trans ?_
  change derivAt openBand (smoothCircle.prod P.toOpenManifold) (fun t => (z, (f.f ∘ (w,·)) t)) h
    dz = _
  have k : SmoothAt openBand smoothCircle (fun _ => z) h := smoothAt_const _
  erw [k.d_pair (g.comp smoothAt_slice), d_const]
  exact Prod.ext rfl (g.d_slice dz)

def directedPoint (a : FramedSlope) : DirectedPoint P where
  center := f.f (a.base.2, a.height)
  v := derivAt annulus P.toOpenManifold f.f (a.base.2, a.height) (0, a.normalSpeed)
  nonzero e := by
    have g : LocalDiffeoAt annulus P.toOpenManifold f.f (a.base.2, a.height) := placeHere f _
    have v := g.bij.1 (e.trans (map_zero _).symm)
    exact a.nonzero (congrArg Prod.snd v)

lemma collarBundle_directedPoint {a : FramedSlope} (ha : a.slope = firstSlope ∨ a.slope =
      -firstSlope) :
    a.link.place (collarBundle f) = (directedPoint f a).ribbon := by
  suffices ∀ b :
      FramedSlope, b.slope = firstSlope → b.link.place (collarBundle f) =
        (directedPoint f b).ribbon by
    rcases ha with h|h
    · exact this _ h
    · rw [← a.link_rev]
      exact this a.rev (show -a.slope = _ by rw [h, neg_neg])
  intro b hb
  have app (z : Circle) :
      b.point z = ((b.base.1 * z, b.base.2), b.height) := by
    rw [FramedSlope.point, hb, slopeMap_firstSlope]
    congr 1
    exact Prod.ext rfl (mul_one _)
  apply Ribbon.ext
  · rw [Ribbon.place_s, DirectedPoint.ribbon_s, b.link_s]
    apply subset_antisymm
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      rw [app]; exact rfl
    · rintro ⟨x, _⟩ (rfl : _ = _)
      exact ⟨_, ⟨b.base.1⁻¹ * x, rfl⟩, by rw [app, mul_inv_cancel_left]; rfl⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨z, rfl⟩ := b.link_s ▸ hp
  rw [Ribbon.place_v _ hp, b.link_v hp, app]
  rw [DirectedPoint.ribbon_v _ (by rw [DirectedPoint.ribbon_s]; rfl)]
  exact d_collarBundle ..

/-- A slot of vertical layers is a family of regulars. -/
lemma collarBundle_directedPoints (t : TorusMatrix) {s : OrderedSlopes}
    (h : ∀ a ∈ s.framedSlopes, Charge.Collar.transform t a.slope = firstSlope ∨
        Charge.Collar.transform t a.slope = -firstSlope) :
    ∃ R : DirectedPoints P, s.link.place ((turn t).comp (collarBundle f)) = R.ribbon ∧ R.card =
      s.framedSlopes.length := by
  induction s using OrderedSlopes.induction with
  | base =>
    exact ⟨DirectedPoints.empty, by rw [OrderedSlopes.link_nil, Ribbon.place_empty, DirectedPoints.ribbon_empty], rfl⟩
  | step a s _ ih =>
    simp only [OrderedSlopes.join, OrderedSlopes.one, List.cons_append, List.nil_append,
      List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨R, e, n⟩ := ih h.2
    let r := directedPoint f (a.twisted t)
    have u :
        (OrderedSlopes.one a).link.place ((turn t).comp (collarBundle f)) =
          (DirectedPoints.one r).ribbon := by
      rw [OrderedSlopes.link_one, Ribbon.place_then,
        show a.link.place (turn t) = _ from a.turn_link t, DirectedPoints.ribbon_one]
      exact collarBundle_directedPoint f h.1
    have d : Disjoint (DirectedPoints.one r).points R.points := by
      rw [← DirectedPoints.disjoint, ← u, ← e]
      exact Ribbon.disjoint_place _ (OrderedSlopes.Before.disjoint (by assumption))
    refine ⟨(DirectedPoints.one r).join R d, ?_, ?_⟩
    · apply Ribbon.graph_inj
      rw [OrderedSlopes.link_join, Ribbon.place_union, Ribbon.graph_union,
        DirectedPoints.ribbon_join, Ribbon.graph_union, u, e]
    · rw [DirectedPoints.card_join, DirectedPoints.card_one, n]
      simp [OrderedSlopes.join, OrderedSlopes.one, add_comm]

/-! ## Annular chart on a cuff -/

section

variable (i : Label) (s : ℝ) (hs : s ∈ Ioc 0 1)

include hs

lemma small_level (h : Band) : s * Skein.SolidTorus.level h ∈ Ioc 0 8 :=
  ⟨mul_pos hs.1 (Skein.SolidTorus.level_pos h),
    (mul_le_mul_of_nonneg_right hs.2 (Skein.SolidTorus.level_pos h).le).trans
      (by rw [one_mul]; exact (Skein.SolidTorus.level_lt h).le.trans (by norm_num))⟩

def annularCollar :
    Manifold.Collars.OrientedEmbedding AnnularWords.models.annulus (Pages.PlanarCurves.page 2) where
  f p := Pages.PlanarCurves.cuff i (p.1, s * Skein.SolidTorus.level p.2)
  preservesOrientation := by
    have e :
        Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
          Manifold.Orientation.realOrientation (fun h => s * Skein.SolidTorus.level h) :=
      Skein.SolidTorus.level_positive.comp (Manifold.Orientation.positive_real (f := fun x => s * x)
        (by fun_prop) (by simpa using hs.1))
    rw [AnnularWords.models.annulus_dir]
    exact Manifold.Orientation.positive_of fun p =>
      (((Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod e).pointwise p).comp
        (Pages.PlanarCurves.positiveAt_cuff (by decide) _ (small_level _ hs p.2))
  inj p q h := by
    obtain ⟨e, u⟩ := Prod.mk.inj (Pages.PlanarCurves.cuff_inj (by decide)
      (small_level _ hs p.2) (small_level _ hs q.2) h).2
    exact Prod.ext e (Skein.SolidTorus.level_strict.injective (mul_left_cancel₀ hs.1.ne' u))

lemma annularCollar_apply (w : Circle) (h : Band) :
    (annularCollar i s hs).f (w, h) = Pages.PlanarCurves.cuff i (w, s * Skein.SolidTorus.level h) :=
      rfl

end

def reflection : TorusMatrix := ⟨1, 0, 0, -1, by decide⟩

def collarDepth (h : Band) : OpenUnit :=
  ⟨(1-h.val)/2, by constructor <;> linarith [h.property.1, h.property.2]⟩

lemma collarDepth_strict : StrictAnti collarDepth := by
  intro a b h
  change a.val < b.val at h
  change (1-b.val)/2 < (1-a.val)/2
  linarith

lemma collarDepth_surj : Surjective collarDepth := by
  intro d
  refine ⟨⟨1 - 2*d.val, by constructor <;> linarith [d.property.1, d.property.2]⟩,
    Subtype.ext ?_⟩
  dsimp [collarDepth]
  ring

def reflectedCollar (i : Label) : Manifold.Collars.OrientedEmbedding thickenedTorus pantsBundle :=
  (turn VertexCharge.reflection).comp (collarBundle (annularCollar i 1
        (right_mem_Ioc.mpr zero_lt_one)))

lemma reflectedCollar_apply (i : Label) (z w : Circle) (h : Band) :
    (reflectedCollar i).f ((z, w), h) = (z, Pages.PlanarCurves.cuff i (w⁻¹,
          (collarDepth h).val)) := by
  change (collarBundle _).f ((turn _).f _) = _
  rw [turn_apply,
    show VertexCharge.reflection.act (z,w) = (z,w⁻¹) by simp [TorusMatrix.act, VertexCharge.reflection],
    collarBundle_apply, annularCollar_apply, one_mul, Skein.SolidTorus.level, signedHeight_val,
    show VertexCharge.reflection.det = -1 from rfl, Int.cast_neg, Int.cast_one, neg_one_mul,
    add_comm (-h.val)]
  rfl

lemma reflectedCollar_depth (i : Label) (p) :
    Pages.PlanarCurves.depth i ((reflectedCollar i).f p).2.val = (collarDepth p.2).val := by
  rcases p with ⟨⟨z, w⟩, h⟩
  rw [reflectedCollar_apply]
  exact Pages.PlanarCurves.depth_cuff (by decide) i
    ⟨(collarDepth h).property.1, (collarDepth h).property.2.le.trans (by norm_num)⟩

lemma reflectedCollar_range (i : Label) (q) :
    q ∈ range (reflectedCollar i).f ↔ Pages.PlanarCurves.depth i q.2.val < 1 := by
  constructor
  · rintro ⟨p, rfl⟩; rw [reflectedCollar_depth]; exact (collarDepth p.2).property.2
  intro h
  obtain ⟨θ, e⟩ :=
    Pages.PlanarCurves.exists_collar_coordinate (by decide) i q.2 (h.le.trans (by norm_num))
  obtain ⟨x, a⟩ := collarDepth_surj ⟨_, Pages.PlanarCurves.depth_pos q.2.property i, h⟩
  exact ⟨((q.1, θ⁻¹), x), by rw [reflectedCollar_apply, inv_inv, a]; exact Prod.ext rfl e⟩

lemma reflectedCollar_disjoint {i j} (ne : i ≠ j) :
    Disjoint (range (reflectedCollar i).f) (range (reflectedCollar j).f) :=
  Set.disjoint_left.mpr fun _ h k => ne (Pages.PlanarCurves.depth_unique (by decide)
    ((reflectedCollar_range _ _ |>.mp h).le.trans (by norm_num))
    ((reflectedCollar_range _ _ |>.mp k).le.trans (by norm_num)))

def vertical (s : OrderedSlopes) : Prop :=
  ∀ a ∈ s.framedSlopes, a.slope = firstSlope ∨ a.slope = -firstSlope

lemma reflectedCollar_directedPoints (i : Label) {s : OrderedSlopes} (h : vertical s) :
    ∃ R : DirectedPoints (Pages.PlanarCurves.page 2), s.link.place (reflectedCollar i) = R.ribbon ∧
      R.card = s.framedSlopes.length := by
  apply collarBundle_directedPoints
  intro a ha
  rcases h a ha with h | h
  · rw [h]; exact Or.inl (by decide)
  · rw [h]; exact Or.inr (by decide)

def hasCableSlope (s : OrderedSlopes) : Prop :=
  ∀ a ∈ s.framedSlopes, a.slope = (2, -1) ∨ a.slope = -(2, -1)

private def cableCollar : Manifold.Collars.OrientedEmbedding thickenedTorus pantsBundle :=
  (turn cableTurn).comp (collarBundle (annularCollar none (1/4) (by constructor <;> norm_num)))

private lemma cableCollar_apply (z w : Circle) (h : Band) :
    cableCollar.f ((z, w), h) = (w⁻¹, Pages.PlanarCurves.cuff none (z*w^2,
          Skein.SolidTorus.level h / 4)) := by
  change (collarBundle _).f ((turn _).f _) = _
  rw [turn_apply, show cableTurn.act (z,w) = (w⁻¹,z*w^2) by simp [TorusMatrix.act, cableTurn],
      signedHeight_id (show cableTurn.det = 1 by decide), collarBundle_apply, annularCollar_apply,
      ← show (1:ℝ)/4 * Skein.SolidTorus.level h = Skein.SolidTorus.level h / 4 by ring]
  rfl

private lemma places_eq {A B : Manifold.Collars.OrientedManifold 3}
    {f g : Manifold.Collars.OrientedEmbedding A B}
    (h : f.f = g.f) : f = g := by cases f; cases g; cases h; rfl

namespace VertexModel

variable {Y : Manifold.Collars.OrientedManifold 3} {b : Bool} (T : VertexModel Y b)

private lemma cableCollar_place (h : b = true) :
    Skein.SolidTorus.radial.comp (T.tube h) = cableCollar.comp T.base := by
  apply places_eq
  funext ⟨⟨z, w⟩, a⟩
  change (T.tube h).f (Skein.SolidTorus.radial.f _) = T.base.f (cableCollar.f _)
  rw [Skein.SolidTorus.radial_apply, cableCollar_apply]
  exact T.overlap h z _ w _ (Skein.SolidTorus.level_pos a) rfl

lemma hasCableSlope_directedPoints (h : b = true) {s : OrderedSlopes} (a : hasCableSlope s) :
    ∃ R : DirectedPoints (Pages.PlanarCurves.page 2),
      (Skein.SolidTorus.layers s).place (T.tube h) = R.ribbon.place T.base ∧ R.card =
        s.framedSlopes.length := by
  have c : ∃ R : DirectedPoints (Pages.PlanarCurves.page 2), s.link.place cableCollar = R.ribbon ∧
      R.card = s.framedSlopes.length := by
    apply collarBundle_directedPoints
    intro p hp
    rcases a p hp with e|e
    · rw [e]; exact Or.inl (by decide)
    · rw [e]; exact Or.inr (by decide)
  rw [Skein.SolidTorus.layers, ← Ribbon.place_then, T.cableCollar_place h, Ribbon.place_then]
  obtain ⟨R, e, n⟩ := c
  exact ⟨R, by rw [e], n⟩

def collarPlacement (i : Free b) : Manifold.Collars.OrientedEmbedding thickenedTorus Y :=
  (reflectedCollar i.val).comp T.base

lemma collarPlacement_apply (i : Free b) (z w : Circle) (h : Band) :
    (T.collarPlacement i).f ((z, w), h) =
      T.base.f (z, Pages.PlanarCurves.cuff i.val (w⁻¹, (collarDepth h).val)) :=
  congrArg T.base.f (reflectedCollar_apply ..)

lemma mem_collarPlacement (i : Free b) (q) :
    T.base.f q ∈ range (T.collarPlacement i).f ↔ Pages.PlanarCurves.depth i.val q.2.val < 1 := by
  change T.base.f q ∈ range (T.base.f ∘ (reflectedCollar i.val).f) ↔ _
  rw [range_comp, T.base.inj.mem_set_image, reflectedCollar_range]

lemma collarPlacement_depth (i : Free b) {q p} (h : T.base.f q = (T.collarPlacement i).f p) :
    Pages.PlanarCurves.depth i.val q.2.val = (collarDepth p.2).val := by
  rw [show q = (reflectedCollar i.val).f p from T.base.inj h, reflectedCollar_depth]

lemma collarPlacement_disjoint {i j : Free b} (ne : i ≠ j) :
    Disjoint (range (T.collarPlacement i).f) (range (T.collarPlacement j).f) := by
  change Disjoint (range (T.base.f ∘ (reflectedCollar i.val).f))
    (range (T.base.f ∘ (reflectedCollar j.val).f))
  rw [range_comp, range_comp]
  exact disjoint_image_of_injective T.base.inj (reflectedCollar_disjoint (ne ∘ Subtype.ext))

lemma collarPlacement_tube (i : Free b) (h : b = true) :
    Disjoint (range (T.collarPlacement i).f) (range (T.tube h).f) :=
  Set.disjoint_left.mpr (by
    rintro _ ⟨p, rfl⟩
    apply T.free_collar_avoids_tube i h ((reflectedCollar i.val).f p)
    rw [reflectedCollar_depth]
    exact (collarDepth _).property.2.le.trans (by norm_num))

lemma collarPlacement_directedPoints (i : Free b) {s : OrderedSlopes} (a : vertical s) :
    ∃ R : DirectedPoints (Pages.PlanarCurves.page 2),
      s.link.place (T.collarPlacement i) = R.ribbon.place T.base ∧ R.card =
        s.framedSlopes.length := by
  obtain ⟨R, e, n⟩ := reflectedCollar_directedPoints i.val a
  exact ⟨R, by rw [collarPlacement, Ribbon.place_then, e], n⟩

end VertexModel

namespace SeamModel
open Incidence
variable {r : HeightSplitting} {B : SeamDecomposition r} {i : Seam} (T : SeamModel B i)
  (j : IncidentSlots i)

def transition : TorusMatrix := ⟨1, T.height j, 0, 1, by simp⟩

lemma transition_det : (T.transition j).det = 1 := by simp [transition, TorusMatrix.det]

def collarPlacement : Manifold.Collars.OrientedEmbedding thickenedTorus (piece B i).inside :=
  (turn (T.transition j)).comp (T.toVertexModel.collarPlacement (T.freeBoundaries j))

lemma collarPlacement_apply (z w : Circle) (h : Band) :
    (T.collarPlacement j).f ((z, w), h) =
      (piece B i).body.innerCollar ((B.seamBoundary i).chart j (z, w), collarDepth h) := by
  change (T.toVertexModel.collarPlacement _).f ((turn _).f _) = _
  rw [T.cuff, turn_apply, signedHeight_id (T.transition_det j)]
  change (T.toVertexModel.collarPlacement _).f ((T.transition j).act (z, w), h) = _
  rw [show (T.transition j).act (z, w) = (z*w^T.height j,
        w) by simp [TorusMatrix.act, transition], T.toVertexModel.collarPlacement_apply]

end SeamModel

end VertexCharge

end

end OAI.Geometry.ExoticSphere
