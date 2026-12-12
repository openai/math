import OAI.Geometry.ExoticSphere.CapGluing
import OAI.Geometry.Manifold.Collars.IncreasingDiffeomorphisms
import OAI.Geometry.Manifold.PlaneEnds

/-!
A polygon cap is identified with a rounded prism over a torus cylinder. The comparison fixes the
boundary and preserves the torus coordinate.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Caps
open Decomposition Manifold.Gluing Manifold.Cutting
open Manifold.Surface Manifold.TorusGluing
open Set Function Filter _root_.Topology
open scoped _root_.Manifold ContDiff
open Sum (inl inr)

namespace RoundedPrism

section Weld

lemma bijective_of_singleton_fiber {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [PreconnectedSpace Y]
    {f : X → Y} (h : IsLocalHomeomorph f) (p : X)
    (solo : ∀ x, f x = f p → x = p) :
    Bijective f := by
  have c := h.continuous.isClosedMap
  have o := h.isOpenMap
  have onto : Surjective f := range_eq_univ.mp
    (IsClopen.eq_univ ⟨c.isClosed_range, o.isOpen_range⟩ ⟨_, mem_range_self p⟩)
  let s := {y | ∃ x z, f x = y ∧ f z = y ∧ x ≠ z}
  have bad : IsOpen s := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨x, z, r, q, n⟩
    obtain ⟨u, v, a, b, k, l, d⟩ := t2_separation n
    filter_upwards [(o u a).mem_nhds ⟨_, k, r⟩, (o v b).mem_nhds ⟨_, l, q⟩]
    rintro y' ⟨x', h, r⟩ ⟨z', g, q⟩
    exact ⟨x', z', r, q, fun e => disjoint_left.mp d (e ▸ h) g⟩
  have good : IsOpen sᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨x, rfl⟩ := onto y
    obtain ⟨u, a, k, i⟩ := h.isLocallyInjective x
    have v : f x ∈ (f '' uᶜ)ᶜ := by
      rintro ⟨z, w, e⟩
      exact hy ⟨x, z, rfl, e, fun q => w (q ▸ k)⟩
    filter_upwards [(c _ a.isClosed_compl).isOpen_compl.mem_nhds v]
    rintro y' hy' ⟨x', z', r, q, n⟩
    exact n (i (by by_contra w; exact hy' ⟨_, w, r⟩)
      (by by_contra w; exact hy' ⟨_,w,q⟩) (r.trans q.symm))
  have seed : f p ∈ sᶜ := by
    rintro ⟨x, z, r, q, n⟩
    exact n ((solo _ r).trans (solo _ q).symm)
  have allgood := eq_univ_iff_forall.mp (IsClopen.eq_univ
    ⟨bad.isClosed_compl, good⟩ ⟨_, seed⟩)
  exact ⟨fun x z e => Classical.byContradiction
    (fun n => allgood _ ⟨x, z, rfl, e.symm, n⟩), onto⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
  {T : OpenManifold n}

structure BoundaryCut (A : CollaredManifold X T) (B : CollaredManifold Y T)
    (C : OpenManifold (n+1)) where
  sideMap : X → C.X
  faceMap : Y → C.X
  bicollar : T.X × Band → C.X
  side_collar (x t) : sideMap (A.collar.map (x, t)) = bicollar (x, Band.neg t)
  face_collar (x t) : faceMap (B.collar.map (x, t)) = bicollar (x, Band.pos t)
  side_local : A.inner.domain.atlas.LocalDiffeo C.atlas (sideMap ∘ A.inner.f)
  face_local : B.inner.domain.atlas.LocalDiffeo C.atlas (faceMap ∘ B.inner.f)
  bicollar_local : (T.atlas.prod bandAtlas).LocalDiffeo C.atlas bicollar

variable {A : CollaredManifold X T} {B : CollaredManifold Y T} {C : OpenManifold (n+1)}

lemma BoundaryCut.weld [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    [T2Space C.X] [PreconnectedSpace C.X]
    (d : BoundaryCut A B C) (p : Y)
    (no : ∀ x, d.sideMap x ≠ d.faceMap p)
    (solo : ∀ y, d.faceMap y = d.faceMap p → y = p) :
    (A.collar.span B.collar).IsPushout d.sideMap d.faceMap := by
  let s := CollarGluing.canonical A B
  let f := s.pushout.desc d.sideMap d.faceMap
  have l (x) : f (s.i x) = d.sideMap x := s.pushout.desc_left x
  have r (y) : f (s.j y) = d.faceMap y :=
    s.pushout.desc_right (fun x => (d.side_collar x 0).trans
      (by rw [show Band.neg 0 = Band.pos 0 from Subtype.ext (neg_zero : -(0:ℝ) = 0)]
          exact (d.face_collar x 0).symm)) y
  have seam : f ∘ s.tube = d.bicollar := by
    funext ⟨x, t⟩
    rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
    · rw [comp_apply, s.tube_pos, r, d.face_collar]
    · rw [comp_apply, s.tube_neg, l, d.side_collar]
  have st := s.smooth_gluedAtlas
  have h (x) : (A.gluedAtlas B s.pushout).LocalDiffeoAt C.atlas f (s.i (A.collar.boundary x)) := by
    rw [← s.tube_zero]
    apply SmoothStructure.LocalDiffeoAt.cancel_right (st.tube_local _)
    rw [seam]
    exact d.bicollar_local _
  have loc : (A.gluedAtlas B s.pushout).LocalDiffeo C.atlas f := by
    intro z
    rcases s.pushout.onto z with ⟨x,rfl⟩|⟨y,rfl⟩
    · rcases A.inner_or_boundary x with ⟨x,rfl⟩|⟨x,rfl⟩
      · apply SmoothStructure.LocalDiffeoAt.cancel_right (st.red x)
        rw [show f ∘ s.i ∘ A.inner.f = d.sideMap ∘ A.inner.f from funext fun x => l _]
        exact d.side_local _
      exact h x
    rcases B.inner_or_boundary y with ⟨y,rfl⟩|⟨y,rfl⟩
    · apply SmoothStructure.LocalDiffeoAt.cancel_right (st.blue y)
      rw [show f ∘ s.j ∘ B.inner.f = d.faceMap ∘ B.inner.f from funext fun y => r _]
      exact d.face_local _
    rw [← show _ = s.j (B.collar.boundary y) from s.pushout.commutes y]
    exact h y
  have b : Bijective f := by
    apply bijective_of_singleton_fiber loc.isLocalHomeomorph (s.j p)
    intro z e
    rw [r] at e
    rcases s.pushout.onto z with ⟨x,rfl⟩|⟨y,rfl⟩
    · rw [l] at e; exact (no _ e).elim
    rw [r] at e
    exact congrArg s.j (solo y e)
  have cf := loc.contMDiff.continuous.isClosedEmbedding b.injective
  rw [← show f ∘ s.i = d.sideMap from funext l, ← show f ∘ s.j = d.faceMap from funext r]
  refine ⟨cf.comp s.pushout.closed_left, cf.comp s.pushout.closed_right,
    fun x y => b.injective.eq_iff.trans (s.pushout.eq_iff x y), ?_⟩
  intro z
  obtain ⟨z, rfl⟩ := b.surjective z
  rcases s.pushout.onto z with ⟨x,rfl⟩|⟨y,rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

lemma BoundaryCut.smoothCut (d : BoundaryCut A B C)
    (w : (A.collar.span B.collar).IsPushout d.sideMap d.faceMap) :
    (CollarGluing.mk _ _ w).Smooth C.atlas := by
  refine ⟨d.side_local, d.face_local, ?_⟩
  suffices (CollarGluing.mk _ _ w).tube = d.bicollar by rw [this]; exact d.bicollar_local
  funext ⟨x, t⟩
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [CollarGluing.tube_pos]; exact d.face_collar ..
  · rw [CollarGluing.tube_neg]; exact d.side_collar ..

end Weld

section Clocks

def lower := Manifold.Collars.IncreasingDiffeo.affine (1/256) (20/256) (by norm_num)

def upper := Manifold.Collars.IncreasingDiffeo.affine (1/256) (268/256) (by norm_num)

structure AngleProfile (f : Manifold.Collars.IncreasingDiffeo) : Prop where
  start (x : ℝ) : x ≤ -(1/2) → f x = (20+x)/256
  middle (x : ℝ) : |x| ≤ 15/32 → f x = x + 9/16
  finish (x : ℝ) : 1/2 ≤ x → f x = (268+x)/256

lemma exists_angleProfile : ∃ f, AngleProfile f := by
  obtain ⟨p, a, b⟩ := lower.splice' (.translate (9/16))
    (show -(1/2 : ℝ) < -(15/32) by norm_num)
    (by norm_num [lower, Manifold.Collars.IncreasingDiffeo.affine, Manifold.Collars.IncreasingDiffeo.translate])
  obtain ⟨q, c, d⟩ := p.splice' upper
    (show (15/32 : ℝ) < 1/2 by norm_num)
    (by rw [b _ (by norm_num)]; norm_num [upper, Manifold.Collars.IncreasingDiffeo.affine, Manifold.Collars.IncreasingDiffeo.translate])
  refine ⟨q, fun x h => ?_, fun x h => ?_, fun x h => ?_⟩
  · rw [c x (by linarith), a x h]
    simp only [lower, Manifold.Collars.IncreasingDiffeo.affine]
    ring
  · rw [c x (abs_le.mp h).2]
    exact b x (abs_le.mp h).1
  · rw [d x h]
    simp only [upper, Manifold.Collars.IncreasingDiffeo.affine]
    ring

def topAngle := exists_angleProfile.choose

lemma arcs : AngleProfile topAngle := exists_angleProfile.choose_spec

def bottomAngle (s : ℝ) := (16-s)/256

def leftAngle (s : ℝ) := (18-s)/256

def rightAngle (s : ℝ) := (14+s)/256

open scoped Real

def turn (h : ℝ) := Circle.exp (2*π*h)

lemma turn_add (h) : turn (h+1) = turn h := by simp [turn, mul_add]

lemma loc_turn : realLine.LocalDiffeo circleStructure turn :=
  (Manifold.Orientation.positive_real (f := fun h => 2*π*h) (by fun_prop) (fun _ => by simp; positivity)).regular.comp isLocalDiffeomorph_circle_exp

lemma centerAngle_unique {h} (a : 0 ≤ h) (b : h < 3/2) (e : turn h = turn (9/16)) : h = 9/16 := by
  have p : 0 < 2*π := by positivity
  apply (mul_right_inj' p.ne').mp
  rcases lt_or_ge h 1 with l|l
  · exact Circle.exp_injOn_Ico (a := 0) (b := 2*π) (by simp)
      ⟨by positivity, mul_lt_of_lt_one_right p l⟩
      ⟨by positivity, mul_lt_of_lt_one_right p (by norm_num)⟩ e
  exact Circle.exp_injOn_Ico (a := 2*π*(1/2)) (b := 2*π*(3/2)) (by linarith)
    ⟨mul_le_mul_of_nonneg_left (by linarith) p.le, mul_lt_mul_of_pos_left b p⟩
    ⟨mul_le_mul_of_nonneg_left (by norm_num) p.le, mul_lt_mul_of_pos_left (by norm_num) p⟩ e

lemma loc_sub (c : ℝ) : realLine.LocalDiffeo realLine (fun x => c-x) := by
  let d : realLine.Diffeo realLine :=
    { toFun := fun x => c-x
      invFun := fun x => c-x
      left_inv := sub_sub_cancel c
      right_inv := sub_sub_cancel c
      contMDiff_toFun := (contDiff_const.sub contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.sub contDiff_id).contMDiff }
  exact d.isLocalDiffeomorph

lemma loc_div : realLine.LocalDiffeo realLine (fun x => x/256) :=
  (Manifold.Orientation.positive_real (by fun_prop) (fun _ => by norm_num)).regular

lemma loc_add (c : ℝ) : realLine.LocalDiffeo realLine (fun x => c+x) :=
  (Manifold.Orientation.positive_real (by fun_prop) (fun _ => by simp)).regular

lemma loc_topAngle : realLine.LocalDiffeo realLine topAngle := topAngle.positive.regular

lemma loc_bottomAngle : realLine.LocalDiffeo realLine bottomAngle := (loc_sub _).comp loc_div

end Clocks

open BoundaryFraming.AlternatingStrips

abbrev page := Cylinder.manifold smoothTorus

abbrev ends := Cylinder.boundary smoothTorus

abbrev sides := Cylinder.manifold ends

abbrev faces := page.sum page

abbrev EdgeTori := Cylinder.boundary ends

abbrev FaceDomain := smoothTorus.X × ClosedBand

def side (x : ends.X × ClosedBand) : ThreeTorus :=
  Sum.elim (fun z => (z, turn (leftAngle x.2.val))) (fun z => (z, turn (rightAngle x.2.val))) x.1

def face : FaceDomain ⊕ FaceDomain → ThreeTorus :=
  Sum.elim (fun x => (x.1, turn (topAngle x.2.val))) (fun x => (x.1, turn (bottomAngle x.2.val)))

def joint (x : EdgeTori.X × Band) : ThreeTorus :=
  let left := x.2.val - 1
  let right := -(x.2.val - 1)
  Sum.elim
    (Sum.elim (fun z => (z, turn (topAngle left))) (fun z => (z, turn (topAngle right))))
    (Sum.elim (fun z => (z, turn (bottomAngle left))) (fun z => (z, turn (bottomAngle right)))) x.1

lemma angleMap_localDiffeo {f : ℝ → ℝ} (l : realLine.LocalDiffeo realLine f) :
    (smoothTorus.atlas.prod bandAtlas).LocalDiffeo threeTorus.atlas
      (fun x => (x.1, turn (f x.2.val))) :=
  smoothTorus.atlas.id_local.prod
    ((Manifold.Orientation.positive_band_val.regular.comp l).comp loc_turn)

lemma meets_left (x : EdgeTori.X) (t : Half) :
    side (sides.collar.map (x, t)) = joint (x, Band.neg t) := by
  rcases x with (z|z)|(z|z) <;> refine Prod.ext rfl ?_
  · change turn (leftAngle (t.val-1)) = turn (topAngle (-t.val - 1))
    rw [arcs.start _ (by linarith [t.prop.1])]
    exact congrArg turn (by unfold leftAngle; ring)
  · change turn (rightAngle (t.val-1)) = turn (topAngle (-(-t.val - 1)))
    rw [arcs.finish _ (by linarith [t.prop.1]), ← turn_add]
    exact congrArg turn (by unfold rightAngle; ring)
  · change turn (leftAngle (-(t.val-1))) = turn (bottomAngle (-t.val - 1))
    exact congrArg turn (by unfold leftAngle bottomAngle; ring)
  · change turn (rightAngle (-(t.val-1))) = turn (bottomAngle (-(-t.val - 1)))
    exact congrArg turn (by unfold rightAngle bottomAngle; ring)

lemma meets_right (x : EdgeTori.X) (t : Half) :
    face (faces.collar.map (x, t)) = joint (x, Band.pos t) := by
  rcases x with (z|z)|(z|z) <;> rfl

def boundaryCut : BoundaryCut sides faces threeTorus where
  sideMap := side
  faceMap := face
  bicollar := joint
  side_collar := meets_left
  face_collar := meets_right
  side_local := SmoothStructure.localDiffeo_of_sum_prod smoothTorus.atlas smoothTorus.atlas bandAtlas _
    (angleMap_localDiffeo ((loc_sub 18).comp loc_div))
    (angleMap_localDiffeo ((loc_add 14).comp loc_div))
  face_local := SmoothStructure.localDiffeo_of_sum _ _ threeTorus.atlas (angleMap_localDiffeo loc_topAngle) (angleMap_localDiffeo loc_bottomAngle)
  bicollar_local := by
    have l : realLine.LocalDiffeo realLine (fun x => x - 1) :=
      (Manifold.Orientation.positive_real (by fun_prop) (fun _ => by simp)).regular
    have r : realLine.LocalDiffeo realLine (fun x => -(x - 1)) := by
      simp_rw [neg_sub]; exact loc_sub _
    apply SmoothStructure.localDiffeo_of_sum_prod
    · exact SmoothStructure.localDiffeo_of_sum_prod _ _ _ _ (angleMap_localDiffeo
          (l.comp loc_topAngle)) (angleMap_localDiffeo (r.comp loc_topAngle))
    · exact SmoothStructure.localDiffeo_of_sum_prod _ _ _ _ (angleMap_localDiffeo
          (l.comp loc_bottomAngle)) (angleMap_localDiffeo (r.comp loc_bottomAngle))

def mid : ClosedBand := ⟨0, by constructor <;> norm_num⟩

def origin : FaceDomain ⊕ FaceDomain := inl ((1 : Circle × Circle), mid)

lemma topAngle_zero : topAngle 0 = 9/16 :=
  (arcs.middle 0 (by norm_num)).trans (zero_add _)

lemma center : face origin = (1, turn (9/16)) := Prod.ext rfl (congrArg turn topAngle_zero)

lemma shortArc_ne_center {r} (h : r ∈ Icc (1/32) (3/32)) : turn r ≠ turn (9/16) := by
  obtain ⟨a, b⟩ := h
  intro e
  linarith [centerAngle_unique (by linarith) (by linarith) e]

local instance : T2Space ends.X :=
  inferInstanceAs (T2Space (smoothTorus.X ⊕ smoothTorus.X))

lemma weld : (sides.collar.span faces.collar).IsPushout side face := by
  have : T2Space threeTorus.X := inferInstanceAs (T2Space ThreeTorus)
  have : PreconnectedSpace threeTorus.X :=
    inferInstanceAs (PreconnectedSpace ((Circle × Circle) × Circle))
  apply boundaryCut.weld origin
  · rintro ⟨z|z,t⟩ e
    · have k : turn (leftAngle t.val) = turn (9/16) :=
        congrArg Prod.snd (e.trans center)
      exact shortArc_ne_center (by unfold leftAngle; constructor <;> linarith [t.prop.1, t.prop.2]) k
    · have k : turn (rightAngle t.val) = turn (9/16) :=
        congrArg Prod.snd (e.trans center)
      exact shortArc_ne_center (by unfold rightAngle; constructor <;> linarith [t.prop.1, t.prop.2]) k
  · rintro (⟨z,t⟩|⟨z,t⟩) e
    · apply congrArg inl
      refine Prod.ext (congrArg (fun a : ThreeTorus => a.1) e) (Subtype.ext (topAngle.inj ?_))
      refine (centerAngle_unique ?_ ?_ (congrArg Prod.snd (e.trans center))).trans
        topAngle_zero.symm
      · refine le_trans ?_ (topAngle.mono t.prop.1)
        rw [arcs.start _ (by norm_num)]; norm_num
      · refine lt_of_le_of_lt (topAngle.mono t.prop.2) ?_
        rw [arcs.finish _ (by norm_num)]; norm_num
    · have k : turn (bottomAngle t.val) = turn (9/16) :=
        congrArg Prod.snd (e.trans center)
      exact (shortArc_ne_center (by unfold bottomAngle; constructor <;> linarith [t.prop.1, t.prop.2]) k).elim

abbrev slit := CollarGluing.mk _ _ weld

lemma smoothCut : slit.Smooth threeTorus.atlas := boundaryCut.smoothCut _

abbrev prismCorner := CollaredCylinder.corner page

local instance : CompactSpace EdgeTori.X :=
  inferInstanceAs (CompactSpace (ends.X ⊕ ends.X))

abbrev Slab := FaceDomain × ClosedBand

local instance : SecondCountableTopology smoothTorus.X :=
  inferInstanceAs (SecondCountableTopology (Circle × Circle))

abbrev slab : RegionOver threeTorus :=
  { X := Slab, manifold := slit.roundCorner Rounding.standard prismCorner _ smoothCut }

namespace Fiber
variable (z : smoothTorus.X)

abbrev setCoord {A : Type} (x : smoothTorus.X × A) := (z, x.2)

abbrev prism (p : Slab) := (setCoord z p.1, p.2)

abbrev ends : RoundedPrism.ends.X → RoundedPrism.ends.X := Sum.map (fun _ => z) (fun _ => z)

abbrev joint : EdgeTori.X → EdgeTori.X := Sum.map (Fiber.ends z) (Fiber.ends z)

abbrev side : RoundedPrism.ends.X × ClosedBand → RoundedPrism.ends.X × ClosedBand :=
  Prod.map (Fiber.ends z) id

abbrev face : FaceDomain ⊕ FaceDomain → FaceDomain ⊕ FaceDomain := Sum.map (setCoord z) (setCoord z)

lemma slit_side (x) : setCoord z (slit.i x) = slit.i (Fiber.side z x) := by
  rcases x with ⟨x|x,t⟩ <;> rfl

lemma slit_face (y) : setCoord z (slit.j y) = slit.j (Fiber.face z y) := by
  rcases y with y|y <;> rfl

lemma side_cuff (x t) :
    Fiber.side z (sides.collar.map (x, t)) = sides.collar.map (Fiber.joint z x, t) := by
  rcases x with x|x <;> rfl

lemma face_cuff (x t) :
    Fiber.face z (faces.collar.map (x, t)) = faces.collar.map (Fiber.joint z x, t) := by
  rcases x with (x|x)|(x|x) <;> rfl

lemma seam (x t) : setCoord z (slit.tube (x, t)) = slit.tube (Fiber.joint z x, t) := by
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [slit.tube_pos, slit.tube_pos, slit_face, face_cuff]
  · rw [slit.tube_neg, slit.tube_neg, slit_side, side_cuff]

open Manifold.Gluing.Rounding

lemma fix_side (x t) : Prod.map (setCoord z) id (slit.tile standard (x, t)) =
    slit.tile standard (Fiber.side z x, t) := by
  by_cases h : x ∈ range sides.collar.map
  · obtain ⟨⟨a, v⟩, rfl⟩ := h
    rw [slit.tile_collar, side_cuff, slit.tile_collar]
    exact Prod.ext (seam ..) rfl
  have back : ∃ z', Fiber.side z' (Fiber.side z x) = x := by
    rcases x with ⟨x|x,_⟩ <;> exact ⟨x,rfl⟩
  have k : Fiber.side z x ∉ range sides.collar.map := by
    rintro ⟨⟨a, v⟩, l⟩
    obtain ⟨z', m⟩ := back
    rw [← l, side_cuff] at m
    exact h ⟨_, m⟩
  rw [slit.tile_off _ _ _ h, slit.tile_off _ _ _ k]
  exact Prod.ext (slit_side ..) rfl

lemma seam' (x t) : setCoord z (slit.swap.tube (x, t)) = slit.swap.tube (Fiber.joint z x, t) := by
  rw [slit.tube_swap, seam, slit.tube_swap]

lemma fix_face (x t) : Prod.map (setCoord z) id (slit.swap.tile standard.flip (x, t)) =
    slit.swap.tile standard.flip (Fiber.face z x, t) := by
  by_cases h : x ∈ range faces.collar.map
  · obtain ⟨⟨a, v⟩, rfl⟩ := h
    rw [slit.swap.tile_collar, face_cuff, slit.swap.tile_collar]
    exact Prod.ext (seam' ..) rfl
  have back : ∃ z', Fiber.face z' (Fiber.face z x) = x := by
    rcases x with x|x <;> exact ⟨x.1,rfl⟩
  have k : Fiber.face z x ∉ range faces.collar.map := by
    rintro ⟨⟨a, v⟩, l⟩
    obtain ⟨z', m⟩ := back
    rw [← l, face_cuff] at m
    exact h ⟨_, m⟩
  rw [slit.swap.tile_off _ _ _ h, slit.swap.tile_off _ _ _ k]
  exact Prod.ext (slit_face ..) rfl

lemma smooth_wall (w) :
    prism z (slit.rounding standard prismCorner w) =
    slit.rounding standard prismCorner (Prod.map (setCoord z) id w) := by
  rcases slit.tiles_cover standard w with ⟨⟨x,t⟩,rfl⟩|⟨⟨y,t⟩,rfl⟩
  · rw [fix_side, slit.rounding_red, slit.rounding_red]
    rcases x with ⟨_|_,_⟩ <;> rfl
  · rw [fix_face, slit.rounding_blue, slit.rounding_blue]
    rcases y with _|_ <;> rfl

abbrev interior (q : slab.manifold.inner.domain.X) : slab.manifold.inner.domain.X :=
  ((z, q.1.2), q.2)

lemma rise (x) :
    interior z (slab.manifold.innerCollar x) = slab.manifold.innerCollar (setCoord z x.1, x.2) := by
  apply slab.manifold.inner.open_emb.injective
  change prism z (slab.manifold.inner.f _) = slab.manifold.inner.f (slab.manifold.innerCollar _)
  rw [slab.manifold.map_innerCollar, slab.manifold.map_innerCollar]
  exact smooth_wall ..

end Fiber

open CapGluing
open Lattice.CollarWidth (thickness)
open Manifold.Collars.InteriorModel

open Manifold.Gluing.Rounding

def intervalChart : bandAtlas.Diffeo realLine where
  toEquiv := bandEquiv.toEquiv
  contMDiff_toFun x := (widen_smooth x.val x.property).contMDiffAt.comp x
    (IsLocalDiffeomorphAt.contMDiffAt (localDiffeo_val (-1) 1 x))
  contMDiff_invFun x := SmoothStructure.contMDiffAt_cancel_left (localDiffeo_val (-1) 1 (bandEquiv.symm x)) Subtype.val_injective
    (compress_smooth.contMDiff x)

def cartesian : (realLine.prod realLine).Diffeo planeStructure where
  toEquiv := Complex.equivRealProdCLM.symm.toEquiv
  contMDiff_toFun := Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
    (ContMDiff.prodMk_space contMDiff_fst contMDiff_snd)
  contMDiff_invFun := Complex.reCLM.contDiff.contMDiff.prodMk Complex.imCLM.contDiff.contMDiff

def rectangle := (SmoothStructure.prodCongr intervalChart intervalChart).trans cartesian

def plane : Model slab (smoothTorus.prod complexPlane) :=
  (SmoothStructure.prodAssoc smoothTorus.atlas bandAtlas bandAtlas).trans
    (SmoothStructure.prodCongr (Diffeomorph.refl ..) rectangle)

abbrev fiberOrigin : smoothTorus.X := (1 : Circle × Circle)

def slabShell : ProductModel (S := smoothTorus) (B := smoothCircle) slab where
  model := plane
  trace x := (plane (slab.manifold.innerCollar ((fiberOrigin, x.1), x.2))).2
  collar_eq z x t := by
    have h := Fiber.rise z ((fiberOrigin, x), t)
    change _ = slab.manifold.innerCollar ((z, x), t) at h
    rw [← h]
    rfl

abbrev round : RegionOver threeTorus := { X := Cap, manifold := capBody }

abbrev ball := OpenPartialHomeomorph.univUnitBall (E := ℂ)

abbrev innerDiskAtlas := thickness.collaredDisk.inner.domain.atlas

lemma ball_target : (thickness.oneSidedRegion.inside : Set ℂ) = ball.target :=
  thickness.disk_diff_rim

lemma disc_here : innerDiskAtlas.LocalDiffeo planeStructure Subtype.val :=
  SmoothStructure.localDiffeoAt_inclusion _

def roundDisc : innerDiskAtlas.Diffeo planeStructure where
  toFun x := ball.symm x.val
  invFun v := ⟨ball v, ball_target.ge (ball.map_source (mem_univ v))⟩
  left_inv x := Subtype.ext (ball.right_inv (ball_target ▸ x.property))
  right_inv v := ball.left_inv (mem_univ v)
  contMDiff_toFun x := by
    have hx : x.val ∈ ball.target := ball_target ▸ x.property
    have k : ContDiffOn ℝ ∞ ball.symm ball.target :=
      OpenPartialHomeomorph.contDiffOn_univUnitBall_symm
    exact (k.contDiffAt (ball.open_target.mem_nhds hx)).contMDiffAt.comp
      x (disc_here.contMDiff x)
  contMDiff_invFun v := SmoothStructure.contMDiffAt_cancel_left (disc_here _) Subtype.val_injective
    (OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff v)

def roundShell : ProductModel (S := smoothTorus) (B := smoothCircle) RoundedPrism.round where
  model := SmoothStructure.prodCongr (Diffeomorph.refl ..) roundDisc
  trace x := roundDisc (thickness.collaredDisk.innerCollar x)
  collar_eq z x t := by
    have h :
        RoundedPrism.round.manifold.innerCollar ((z, x), t) =
          (z, thickness.collaredDisk.innerCollar (x, t)) := by
      apply RoundedPrism.round.manifold.inner.open_emb.injective
      rw [RoundedPrism.round.manifold.map_innerCollar]
      exact Prod.ext rfl (thickness.collaredDisk.map_innerCollar (x, t)).symm
    rw [h]; rfl

def PreservesFiber (c : CollaredEquiv slab RoundedPrism.round) : Prop :=
  ∀ z p, c.homeomorph (Fiber.prism z p) = (z, (c.homeomorph p).2)

lemma exists_comparison :
    ∃ c : CollaredEquiv slab RoundedPrism.round, (∀ x, c.boundaryMap x = x) ∧ PreservesFiber c := by
  have : Nonempty smoothTorus.X := ⟨fiberOrigin⟩
  obtain ⟨c, a, h, k⟩ := slabShell.fill roundShell
  refine ⟨c, h, fun z p => ?_⟩
  rcases slab.manifold.inner_or_boundary p with ⟨p,rfl⟩|⟨x,rfl⟩
  · obtain ⟨⟨w, v⟩, rfl⟩ := slabShell.model.symm.surjective p
    change c.homeomorph (slabShell.param (z, v)) = (z, (c.homeomorph (slabShell.param (w, v))).2)
    rw [k, k]
    rfl
  · rw [show Fiber.prism z (slab.manifold.collar.boundary x) = slab.manifold.collar.boundary
        (Fiber.setCoord z x)
        from Fiber.smooth_wall z (x, 0),
        c.map_boundary, c.map_boundary, h, h]
    rfl

def comparison := exists_comparison.choose

lemma comparison_bd (x) : comparison.boundaryMap x = x := exists_comparison.choose_spec.1 x

end RoundedPrism
end Decomposition.Caps

end

end OAI.Geometry.ExoticSphere
