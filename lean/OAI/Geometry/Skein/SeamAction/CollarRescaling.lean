import OAI.Geometry.ExoticSphere.PageFibration.IsotopicBands
import OAI.Geometry.Manifold.Collars.DepthIsotopies
import OAI.Geometry.Skein.SeamAction.BoundaryPieces

/-!
Collars can be rescaled compatibly on both sides of a cut.
-/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Collars.InteriorCuts
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function _root_.Topology TopologicalSpace Filter

section Standard
variable {b : OpenManifold 2} {L R : Manifold.Collars.OrientedBody b}

private lemma root_nonempty (L R : Manifold.Collars.OrientedBody b) :
    ∃ X, Nonempty (ClosedCut L.toRegionOver R.toRegionOver X) := by
  let s : ClosedSpan b.X L.X R.X :=
    ⟨_, _, L.manifold.collar.isClosedEmbedding_boundary, R.manifold.collar.isClosedEmbedding_boundary⟩
  let cut : CollarGluing L.manifold.collar R.manifold.collar s.Pushout := ⟨_, _, s.isPushout⟩
  exact ⟨⟨_, CollaredManifold.gluedAtlas L.manifold R.manifold s.isPushout⟩,
      ⟨cut, cut.smooth_gluedAtlas⟩⟩

private lemma sec {X} (c : ClosedCut L.toRegionOver R.toRegionOver X) :
    SecondCountableTopology X.X := by
  have := X.atlas.toModel.toHomeomorph.secondCountableTopology
  have := X.atlas.toModel.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace X.atlas.H X.X
  have : SigmaCompactSpace X.X := by
    have := c.gluing.pushout.closed_left.locallyCompactSpace
    have := c.gluing.pushout.closed_right.locallyCompactSpace
    constructor
    rw [show univ = range c.gluing.i ∪ range c.gluing.j by
      exact Subset.antisymm (fun z _ => c.gluing.pushout.onto z) (subset_univ _)]
    rw [← Sum.elim_range]
    exact isSigmaCompact_range (Continuous.sumElim
      c.gluing.pushout.closed_left.continuous c.gluing.pushout.closed_right.continuous)
  exact ChartedSpace.secondCountable_of_sigmaCompact X.atlas.H X.X

theorem Cutting.available {Y : Manifold.Collars.OrientedManifold 2} (P Q : BoundaryPiece Y) :
    Nonempty (Cutting P Q) := by
  obtain ⟨X, ⟨c⟩⟩ := root_nonempty P.neg Q.cell
  obtain ⟨w, l, r⟩ :=
    Orientation.exists_closedCut_field c P.neg.orientation Q.cell.orientation
      (by rw [Q.boundaryOrientation, P.west_boundaryOrientation])
  let M : Manifold.Collars.OrientedManifold 3 := { toOpenManifold := X, orientation := w, hausdorff := c.gluing.pushout.hausdorff, secondCountable := sec c }
  refine ⟨⟨M, {
    toCollarGluing := c.gluing
    smoothCut := c.smooth
    left := ⟨_, ?_, c.gluing.pushout.closed_left.injective.comp P.neg.manifold.inner.open_emb.injective⟩
    right := ⟨_, ?_, c.gluing.pushout.closed_right.injective.comp Q.cell.manifold.inner.open_emb.injective⟩
    viaLeft := rfl
    viaRight := rfl
  }⟩⟩
  · change Manifold.Orientation.PreservesOrientation P.neg.orientation _ _
    rw [← l]
    exact Manifold.Orientation.positive_pullOrientation c.smooth.red w
  · change Manifold.Orientation.PreservesOrientation Q.cell.orientation _ _
    rw [← r]
    exact Manifold.Orientation.positive_pullOrientation c.smooth.blue w

def Cutting.standard {Y : Manifold.Collars.OrientedManifold 2} (P Q : BoundaryPiece Y) :
    Cutting P Q :=
  Classical.choice (available P Q)

end Standard

variable {Y Y' : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
  {P' Q' : BoundaryPiece Y'}
  {k : Manifold.Collars.OrientedEmbedding Y Y'} {d : OpenUnit}

namespace Cutting
variable (S : Cutting P Q)

/-- Express as a setwise disjoint union. -/
def list : Y.X ⊕ (Σ b, (S.boundaryPiece b).inside.X) ≃ S.whole.X :=
  Equiv.ofBijective
    (Sum.elim S.splittingData.midsection (fun p => (S.insert p.1).f p.2)) (by
      constructor
      · rintro (y|⟨b,x⟩) (y'|⟨b',x'⟩) e
        · exact congrArg _ (congrArg Prod.fst (S.splittingData.band.inj e))
        · exact (S.heart_not b' y ⟨x', e.symm⟩).elim
        · exact (S.heart_not b y' ⟨x, e⟩).elim
        · obtain rfl := S.same_side e
          exact congrArg _ (congrArg _ ((S.insert b).inj e))
      · intro z; rcases S.cover z with ⟨y,rfl⟩ | ⟨b,x,rfl⟩
        · exact ⟨.inl y, rfl⟩
        · exact ⟨.inr ⟨b, x⟩, rfl⟩)

end Cutting

namespace CutEmbeddingAt

section
variable {S : Cutting P Q} {T : Cutting P' Q'}
  (f : (b : Bool) → PieceEmbeddingAt d k (S.boundaryPiece b) (T.boundaryPiece b))

private def glueSides : S.whole.X → T.whole.X :=
  T.list ∘ Sum.map k.f (Sigma.map id (fun b => (f b).place.f)) ∘ S.list.symm

private lemma glueSides_inj : Injective (glueSides f) :=
  T.list.injective.comp ((Sum.map_injective.mpr ⟨k.inj,
    (injective_id.sigma_map fun b => (f b).place.inj)⟩).comp S.list.symm.injective)

private lemma glueSides_insert (b x) :
    glueSides f ((S.insert b).f x) = (T.insert b).f ((f b).place.f x) := by
  change glueSides f (S.list (.inr ⟨b, x⟩)) = _
  rw [glueSides, comp_apply, comp_apply, Equiv.symm_apply_apply]
  rfl

private lemma glueSides_run (y t) (h : |t.val| < d.val) :
    glueSides f (S.split.tube (y, t)) = T.split.tube (k.f y, t) := by
  rcases signed_cases t with rfl | ⟨b,t,rfl⟩
  · change glueSides f (S.list (.inl y)) = _
    rw [glueSides, comp_apply, comp_apply, Equiv.symm_apply_apply]
    rfl
  rw [abs_signed] at h
  rw [← S.insert_collarMap, glueSides_insert, (f b).map_collar _ _ h, T.insert_collarMap]

private lemma glueSides_pos :
    Manifold.Orientation.PreservesOrientation S.whole.orientation T.whole.orientation
      (glueSides f) := by
  apply Manifold.Orientation.positive_of
  intro z; rcases S.cover z with ⟨y,rfl⟩ | ⟨b,x,rfl⟩
  · apply (S.splittingData.band.preservesOrientation.pointwise (y, 0)).of_comp_right
    have p :
        Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand Y.orientation)
          (Manifold.Orientation.withBand Y'.orientation) (Prod.map k.f id) := by
      rw [Manifold.Orientation.withBand_eq, Manifold.Orientation.withBand_eq]
      exact k.preservesOrientation.prod (Manifold.Orientation.PreservesOrientation.identity _)
    refine ((p.comp T.splittingData.band.preservesOrientation).pointwise _).germ ?_
    filter_upwards [((continuous_subtype_val.comp continuous_snd).abs.continuousAt
         (x:=(y,(0:Band)))).eventually_lt (continuousAt_const (y:=d.val)) (by
          change |(0:ℝ)| < d.val; rw [abs_zero]; exact d.property.1)]
      with u hu using (glueSides_run f u.1 u.2 hu).symm
  · apply ((S.insert b).preservesOrientation.pointwise x).of_comp_right
    exact ((((f b).side b).preservesOrientation.comp (T.insert b).preservesOrientation).pointwise
        _).germ
      (Eventually.of_forall fun u => (glueSides_insert f b u).symm)

private def gluedMap : CutEmbeddingAt d k S T where
  place := ⟨_, glueSides_pos f, glueSides_inj f⟩
  west := f false
  east := f true
  left := glueSides_insert f false
  right := glueSides_insert f true

end

def glue (S : Cutting P Q) (T : Cutting P' Q')
    (p : PieceEmbeddingAt d k P P') (q : PieceEmbeddingAt d k Q Q') : CutEmbeddingAt d k S T :=
  gluedMap fun
    | false => p
    | true => q

variable {S : Cutting P Q} {T : Cutting P' Q'}

lemma ext_sides {u v : CutEmbeddingAt d k S T} (l : u.west = v.west) (r : u.east = v.east) :
    u = v := by
  apply ext
  funext z; rcases S.cover z with ⟨y,rfl⟩ | ⟨b,x,rfl⟩
  · rw [u.heart, v.heart]
  have e : u.pieceEmbedding b = v.pieceEmbedding b := by cases b; exact l; exact r
  rw [u.insert, v.insert, e]

end CutEmbeddingAt

open ExoticSphere.PageFibration

variable {Y'' : Manifold.Collars.OrientedManifold 2} {P'' Q'' : BoundaryPiece Y''}
  {k' : Manifold.Collars.OrientedEmbedding Y' Y''}

namespace CollarRescaling

/-- Change of coordinates by isotopy. -/
structure Scale (M : Manifold.Collars.OrientedManifold 3) where
  isotopy : Isotopy M.toOpenManifold
  onto (t) : Surjective (isotopy.f t)

namespace Scale
variable {M N : Manifold.Collars.OrientedManifold 3} (a : Scale M) (b : Scale N)

def up : Manifold.Collars.OrientedEmbedding M M := a.isotopy.place 1

def down : Manifold.Collars.OrientedEmbedding M M := (a.isotopy.inverse a.onto).place 1

lemma surj : Surjective a.up.f := a.onto 1

lemma cancel (x) : a.down.f (a.up.f x) = x := Isotopy.left _ a.onto _ _

def conj (p : Manifold.Collars.OrientedEmbedding M N) : Manifold.Collars.OrientedEmbedding M N :=
  a.down.comp (p.comp b.up)

lemma conj_up (p : Manifold.Collars.OrientedEmbedding M N) (x) :
    (a.conj b p).f (a.up.f x) = b.up.f (p.f x) :=
  congrArg (b.up.f ∘ p.f) (a.cancel x)

private lemma isotopic_to_endpoint (p : Isotopy M.toOpenManifold) :
    IsotopicEmbedding (.refl _) (p.place 1) :=
  ⟨_, Manifold.Collars.OrientedEmbedding.ext_fun p.start, rfl, p.sm⟩

lemma isotopic (p : Manifold.Collars.OrientedEmbedding M N) : IsotopicEmbedding p (a.conj b p) :=
  (isotopic_to_endpoint (a.isotopy.inverse a.onto)).compose
    ((IsotopicEmbedding.refl p).compose (isotopic_to_endpoint b.isotopy))

end Scale

def collarRescaling (d : OpenUnit) := (DepthIsotopy.exists_depthIsotopy d width).choose

lemma target (d : OpenUnit) : (collarRescaling d).orderIso 1 d = width :=
  (DepthIsotopy.exists_depthIsotopy d width).choose_spec

def onBoundaryPiece (d : OpenUnit) (P : BoundaryPiece Y) : Scale P.inside :=
  ⟨_, (collarRescaling d).extendToInterior_surjective P.cell⟩

lemma collarMap_up (d) (P : BoundaryPiece Y) (y t) :
    (onBoundaryPiece d P).up.f (P.collarMap (y, t)) = P.collarMap (y,
        (collarRescaling d).orderIso 1 t) :=
  DepthIsotopy.extend_innerCollar ..

def onCutting (d : OpenUnit) (S : Cutting P Q) : Scale S.whole :=
  ⟨_, (collarRescaling d).ontoSplit S.split⟩

lemma left_up (d) (S : Cutting P Q) (x) :
    (onCutting d S).up.f (S.split.left.f x) = S.split.left.f ((onBoundaryPiece d P).up.f x) :=
  DepthIsotopy.left ..

lemma right_up (d) (S : Cutting P Q) (x) :
    (onCutting d S).up.f (S.split.right.f x) = S.split.right.f ((onBoundaryPiece d Q).up.f x) :=
  DepthIsotopy.right ..

end CollarRescaling
open CollarRescaling

namespace PieceEmbeddingAt

variable (p : PieceEmbeddingAt d k P P')

def collarRescaling : PieceEmbedding k P P' where
  place := (onBoundaryPiece d P).conj (onBoundaryPiece d P') p.place
  meets x y t h := by
    obtain ⟨t, rfl⟩ := ((CollarRescaling.collarRescaling d).orderIso 1).surjective t
    obtain ⟨x, rfl⟩ := (onBoundaryPiece d P).surj x
    rw [← target d, OrderIso.lt_iff_lt] at h
    rw [Scale.conj_up]
    simp only [← collarMap_up, (onBoundaryPiece d P').up.inj.eq_iff,
        (onBoundaryPiece d P).up.inj.eq_iff]
    exact p.meets x y t h

lemma collarRescaling_up (x) :
    p.collarRescaling.place.f ((onBoundaryPiece d P).up.f x) =
    (onBoundaryPiece d P').up.f (p.place.f x) :=
  Scale.conj_up ..

lemma collarRescaling_thenP (q : PieceEmbeddingAt d k' P' P'') :
    (p.thenP q).collarRescaling = p.collarRescaling.thenP q.collarRescaling := by
  apply ext
  funext x
  obtain ⟨x, rfl⟩ := (onBoundaryPiece d P).surj x
  rw [collarRescaling_up]
  change _ = q.collarRescaling.place.f (p.collarRescaling.place.f _)
  rw [collarRescaling_up, collarRescaling_up]
  rfl

lemma collarRescaling_isotopic : IsotopicEmbedding p.place p.collarRescaling.place :=
  Scale.isotopic ..

end PieceEmbeddingAt

namespace CutEmbeddingAt
variable {S : Cutting P Q} {T : Cutting P' Q'} {U : Cutting P'' Q''}
  (w : CutEmbeddingAt d k S T)

def collarRescaling : CutEmbedding k S T where
  west := w.west.collarRescaling
  east := w.east.collarRescaling
  place := (onCutting d S).conj (onCutting d T) w.place
  left x := by
    obtain ⟨x, rfl⟩ := (onBoundaryPiece d P).surj x
    rw [← left_up, Scale.conj_up, w.left, left_up, PieceEmbeddingAt.collarRescaling_up]
  right x := by
    obtain ⟨x, rfl⟩ := (onBoundaryPiece d Q).surj x
    rw [← right_up, Scale.conj_up, w.right, right_up, PieceEmbeddingAt.collarRescaling_up]

lemma collarRescaling_isotopic : IsotopicEmbedding w.place w.collarRescaling.place :=
  Scale.isotopic ..

end CutEmbeddingAt

end

end OAI.Geometry.Skein.SeamAction
