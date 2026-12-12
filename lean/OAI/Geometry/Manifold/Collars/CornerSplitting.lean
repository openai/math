import OAI.Geometry.Manifold.Collars.CornerFaces
import OAI.Geometry.Manifold.Gluing.SuccessiveGluing

/-!
A splitting along a common corner face gives inclusions of both sides, together with the induced
maps on their seam and exterior faces.
-/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)

variable {n : ℕ}

structure CornerSplitting (M A B : Region (n+1)) (N : Region n) [CompactSpace N.boundary.X] where
  leftExterior : RegionOver N.boundary
  rightExterior : RegionOver N.boundary
  cut : ProperCut A B M N.overBoundary leftExterior rightExterior
  left_pattern : cut.left.rounding = Rounding.standard
  right_pattern : cut.right.rounding = Rounding.standard

structure CutSide (M A : Region (n+1)) (N : Region n) [CompactSpace N.boundary.X] where
  outerFace : RegionOver N.boundary
  site : RoundedCorner A N.overBoundary outerFace
  standardRounding : site.rounding = Rounding.standard
  i : site.M → M.X
  edge : outerFace.X → M.boundary.X
  emb : IsClosedEmbedding i
  incl_boundary : ∀ x, i (site.corner.blue.boundary x) = M.manifold.collar.boundary (edge x)
  preimage_boundary : i ⁻¹' range M.manifold.collar.boundary = range site.corner.blue.boundary

variable {M A B : Region (n+1)} {N : Region n} [CompactSpace N.boundary.X]
namespace CornerSplitting
variable (j : CornerSplitting M A B N)

abbrev toCornerCut (W : CompactPiece (n+1)) (j : CornerSplitting W.region A B N) : CornerCut W :=
  CornerCut.ofCut j.cut j.left_pattern j.right_pattern

lemma turning :
    j.cut.gluing.swap.boundaryManifold.atlas.LocalDiffeo j.cut.gluing.boundaryManifold.atlas
      id := by
  obtain ⟨e, r, _⟩ := j.cut.gluing.swap_preservesCollar
  rw [← r]
  exact e.isLocalDiffeomorph

abbrev turn :=
  IsLocalDiffeomorph.diffeomorphOfBijective j.turning bijective_id

def swapChange : CollaredEquiv { X := j.cut.M, manifold := j.cut.gluing.swap.gluedManifold }
    { X := j.cut.M, manifold := j.cut.gluing.gluedManifold } where
  homeomorph := .refl _
  boundaryMap := j.turn
  preservesGerm := by
    obtain ⟨e, r, w⟩ := j.cut.gluing.swap_preservesCollar
    have h : e = j.turn := DFunLike.coe_injective r
    rw [← h]
    exact w.preservesGerm

def swap : CornerSplitting M B A N where
  leftExterior := j.rightExterior
  rightExterior := j.leftExterior
  cut := {
    left := j.cut.right
    right := j.cut.left
    M := j.cut.M
    Z := j.cut.Z
    gluing := j.cut.gluing.swap
    gluedEquiv := j.swapChange.trans j.cut.gluedEquiv }
  left_pattern := j.right_pattern
  right_pattern := j.left_pattern

def L : CutSide M A N where
  outerFace := j.leftExterior
  site := j.cut.left
  standardRounding := j.left_pattern
  i := j.cut.i
  edge := j.cut.gluedEquiv.boundaryMap ∘ j.cut.gluing.p
  emb := j.cut.sides.pushout.closed_left
  incl_boundary x := (congrArg j.cut.gluedEquiv.homeomorph (j.cut.gluing.collarMap_left x 0).symm).trans
    (j.cut.gluedEquiv.map_boundary _)
  preimage_boundary := Set.ext fun _ =>
    (j.cut.gluedEquiv.mem_boundary_iff _).trans (Set.ext_iff.mp j.cut.gluing.preimage_left_boundary _)

def R : CutSide M B N where
  outerFace := j.rightExterior
  site := j.cut.right
  standardRounding := j.right_pattern
  i := j.cut.j
  edge := j.cut.gluedEquiv.boundaryMap ∘ j.cut.gluing.q
  emb := j.cut.sides.pushout.closed_right
  incl_boundary := j.swap.L.incl_boundary
  preimage_boundary := j.swap.L.preimage_boundary

end CornerSplitting

namespace CutSide
variable (w : CutSide M A N)

def inclusion : A.X → M.X := w.i ∘ w.site.roundedEquiv.homeomorph.symm

def seamCollar (x : N.X) (t : Half) := w.i (w.site.corner.red.map (x, t))

def seam (x : N.X) := w.seamCollar x 0

abbrev seamInBoundary := CornerFaces.leftFace w.site

abbrev outerInBoundary := CornerFaces.rightFace w.site

lemma inclusion_closedEmbedding : IsClosedEmbedding w.inclusion :=
  w.emb.comp w.site.roundedEquiv.homeomorph.symm.isClosedEmbedding

lemma inclusion_site (x) : w.inclusion (w.site.roundedEquiv.homeomorph x) = w.i x :=
  congrArg _ (w.site.roundedEquiv.homeomorph.symm_apply_apply x)

lemma boundary_seamInBoundary (x) :
    A.manifold.collar.boundary (w.seamInBoundary x) =
      w.site.roundedEquiv.homeomorph (w.site.corner.red.boundary x) :=
  (w.site.roundedEquiv.map_boundary _).symm.trans
    (congrArg w.site.roundedEquiv.homeomorph (w.site.gluing.rounding_left_zero w.site.rounding
          w.site.corner x))

lemma seam_seamInBoundary (x) :
    w.inclusion (A.manifold.collar.boundary (w.seamInBoundary x)) = w.seam x := by
  rw [boundary_seamInBoundary, inclusion_site]; rfl

lemma boundary_outerInBoundary (x) :
    A.manifold.collar.boundary (w.outerInBoundary x) =
      w.site.roundedEquiv.homeomorph (w.site.corner.blue.boundary x) :=
  (w.site.roundedEquiv.map_boundary _).symm.trans
    (congrArg w.site.roundedEquiv.homeomorph (w.site.gluing.rounding_right_zero w.site.rounding
          w.site.corner x))

lemma edge_outerInBoundary (x) :
    w.inclusion (A.manifold.collar.boundary (w.outerInBoundary x)) = M.manifold.collar.boundary
      (w.edge x) := by
  rw [boundary_outerInBoundary, inclusion_site, w.incl_boundary]

lemma outerInBoundary_cornerCoords (x t) :
    M.manifold.collar.boundary (w.edge (w.outerFace.manifold.collar.map (x, t))) =
      w.seamCollar (N.manifold.collar.boundary x) t := by
  rw [← w.incl_boundary]
  exact congrArg w.i (w.site.corner.commutes x 0 t).symm

lemma edge_inj : Injective w.edge := by
  intro x y h
  have e := congrArg M.manifold.collar.boundary h
  rw [← w.incl_boundary, ← w.incl_boundary] at e
  exact w.site.corner.blue.isClosedEmbedding_boundary.injective (w.emb.injective e)

lemma seamCollar_inj {x y t u} (h : w.seamCollar x t = w.seamCollar y u) : x = y ∧ t = u :=
  Prod.mk.inj (w.site.corner.red.emb.injective (w.emb.injective h))

lemma at_edge (x : A.boundary.X) (y)
    (h : w.inclusion (A.manifold.collar.boundary x) = M.manifold.collar.boundary y) :
    ∃ z, w.outerInBoundary z = x ∧ w.edge z = y := by
  have e : w.site.roundedEquiv.homeomorph.symm (A.manifold.collar.boundary x) ∈
      range w.site.corner.blue.boundary := by
    rw [← w.preimage_boundary]; exact ⟨_, h.symm⟩
  obtain ⟨z, hz⟩ := e
  have s : w.outerInBoundary z = x := by
    apply A.manifold.collar.isClosedEmbedding_boundary.injective
    rw [w.boundary_outerInBoundary z, hz, Homeomorph.apply_symm_apply]
  exact ⟨z, s, M.manifold.collar.isClosedEmbedding_boundary.injective
      (by rw [← edge_outerInBoundary, s, h])⟩

lemma strict (x : A.boundary.X) (y)
    (h : w.inclusion (A.manifold.collar.boundary x) = M.manifold.collar.boundary y)
    (away : M.manifold.collar.boundary y ∉ range w.seam) :
    ∃ z, w.outerInBoundary (w.outerFace.manifold.inner.f z) = x ∧
      w.edge (w.outerFace.manifold.inner.f z) = y := by
  obtain ⟨z, rfl, rfl⟩ := w.at_edge x y h
  have hz : z ∈ range w.outerFace.manifold.inner.f := by
    rw [w.outerFace.manifold.mem_inner_iff]
    rintro ⟨v, rfl⟩
    exact away ⟨_, (w.outerInBoundary_cornerCoords v 0).symm⟩
  obtain ⟨z, rfl⟩ := hz
  exact ⟨z, rfl, rfl⟩

lemma pos_strict {K : OpenManifold (n+1)} {u : Orientation.Field K}
    {a : Orientation.Field A.boundary} {m : Orientation.Field M.boundary}
      {b : Orientation.Field w.outerFace.manifold.inner.domain}
    (blue : Orientation.PreservesOrientation b a (w.outerInBoundary ∘ w.outerFace.manifold.inner.f))
    (edge : Orientation.PreservesOrientation b m (w.edge ∘ w.outerFace.manifold.inner.f))
    {x : K.X → A.boundary.X} {y : K.X → M.boundary.X}
    (h : ∀ z, w.inclusion (A.manifold.collar.boundary (x z)) = M.manifold.collar.boundary (y z))
    (away : ∀ z, M.manifold.collar.boundary (y z) ∉ range w.seam)
    (pos : Orientation.PreservesOrientation u m y) :
    Orientation.PreservesOrientation u a x := by
  choose g gx gy using fun z => w.strict _ _ (h z) (away z)
  rw [show y = (w.edge ∘ w.outerFace.manifold.inner.f) ∘ g from funext fun z => (gy z).symm] at pos
  have gp := edge.of_comp_left (w.edge_inj.comp w.outerFace.manifold.inner.open_emb.injective) pos
  rw [show x = (w.outerInBoundary ∘ w.outerFace.manifold.inner.f) ∘
      g from funext fun z => (gx z).symm]
  exact gp.comp blue

end CutSide

end

end OAI.Geometry.Manifold.Collars
