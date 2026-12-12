import OAI.Geometry.Manifold.Collars.CornerFaces

/-!
Embeddings of two collared pieces that agree along a common face induce an embedding of their
union. The induced orientation restricts to the given orientations on the pieces.
-/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open Gluing Cutting
open Set Function Filter _root_.Topology
open TangentOrientation
open Sum (inl inr)

namespace GlueEmbeddings
variable {n : ℕ} {A B : CollaredPiece n}

lemma boundary_eq_iff (p : CollarEmbedding A B) (x y) :
    B.body.collar.boundary y = p.f x ↔
      ∃ z, A.body.collar.boundary z = x ∧ p.boundaryEmbedding.f z = y :=
  let ⟨_, k, h⟩ := p.meets
  eq_comm.trans ((h x y 0 k.le).trans
    (exists_congr fun _ => and_congr eq_comm eq_comm))

lemma collar (p : CollarEmbedding A B) :
    ∃ d : Half, 0 < d ∧ ∀ t ≤ d, ∀ z,
      p.f (A.collar z t) = B.collar (p.boundaryEmbedding.f z) t :=
  let ⟨_, k, h⟩ := p.meets
  ⟨_, k, fun _ g z => (h _ _ _ g).mpr ⟨z, rfl, rfl⟩⟩

abbrev chamber {K : OpenManifold n} (C : OrientedBody K) : CollaredPiece n := ⟨K, C⟩

abbrev sourceCut {K : OpenManifold n} (L R : OrientedBody K) :=
  CollarGluing.canonical L.manifold R.manifold

def gluedManifold {K : OpenManifold n} (L R : OrientedBody K) : OpenManifold (n+1) :=
  ⟨_, CollaredManifold.gluedAtlas L.manifold R.manifold (sourceCut L R).pushout⟩

variable {K K' : OpenManifold n} {L R : OrientedBody K} {No So : OrientedBody K'}
    {Z : OpenManifold (n+1)}

structure CompatiblePair (L R : OrientedBody K) (No So : OrientedBody K')
    (Z : OpenManifold (n+1)) where
  targetCut : CollarGluing No.manifold.collar So.manifold.collar Z.X
  smoothCut : targetCut.Smooth Z.atlas
  left : CollarEmbedding (chamber L) (chamber No)
  right : CollarEmbedding (chamber R) (chamber So)
  agree : left.boundaryEmbedding.f = right.boundaryEmbedding.f

namespace CompatiblePair
variable (k : CompatiblePair L R No So Z)

def gluedMap : (gluedManifold L R).X → Z.X :=
  (sourceCut L R).pushout.desc (k.targetCut.i ∘ k.left.f) (k.targetCut.j ∘ k.right.f)

lemma cross_iff (x y) :
    k.targetCut.i (k.left.f x) = k.targetCut.j (k.right.f y) ↔ (sourceCut L R).i x =
      (sourceCut L R).j y := by
  rw [k.targetCut.pushout.eq_iff, (sourceCut L R).pushout.eq_iff]
  constructor
  · rintro ⟨z, a, b⟩
    obtain ⟨v, h, rfl⟩ := (boundary_eq_iff k.left ..).mp a
    obtain ⟨w, g, e⟩ := (boundary_eq_iff k.right ..).mp b
    obtain rfl := k.right.boundaryEmbedding.inj (e.trans (congrFun k.agree _))
    exact ⟨_, h, g⟩
  rintro ⟨v, h, g⟩
  exact ⟨_, (boundary_eq_iff k.left ..).mpr ⟨_, h, rfl⟩,
    (boundary_eq_iff k.right ..).mpr ⟨_, g, congrFun k.agree.symm _⟩⟩

lemma leftMap (x) : k.gluedMap ((sourceCut L R).i x) = k.targetCut.i (k.left.f x) :=
  (sourceCut L R).pushout.desc_left ..

lemma rightMap (x) : k.gluedMap ((sourceCut L R).j x) = k.targetCut.j (k.right.f x) := by
  change _ = (k.targetCut.j ∘ k.right.f) x
  exact (sourceCut L R).pushout.desc_right
    (fun z => (k.cross_iff ..).mpr ((sourceCut L R).pushout.commutes z)) x

lemma inj : Injective k.gluedMap := by
  intro x y
  rcases (sourceCut L R).pushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases (sourceCut L R).pushout.onto y with ⟨y,rfl⟩|⟨y,rfl⟩
  · rw [k.leftMap, k.leftMap, k.targetCut.pushout.closed_left.injective.eq_iff,
        k.left.embedding.injective.eq_iff]
    exact congrArg _
  · rw [k.leftMap, k.rightMap]
    exact (k.cross_iff ..).mp
  · rw [k.rightMap, k.leftMap]
    exact fun h => ((k.cross_iff ..).mp h.symm).symm
  rw [k.rightMap, k.rightMap, k.targetCut.pushout.closed_right.injective.eq_iff,
      k.right.embedding.injective.eq_iff]
  exact congrArg _

lemma leftMap_in :
    k.gluedMap ∘ ((sourceCut L R).i ∘ L.manifold.inner.f) =
      (k.targetCut.i ∘ No.manifold.inner.f) ∘ k.left.inside.f :=
  funext fun x => (k.leftMap _).trans (congrArg k.targetCut.i (congrFun k.left.interior x))

lemma rightMap_in :
    k.gluedMap ∘ ((sourceCut L R).j ∘ R.manifold.inner.f) =
      (k.targetCut.j ∘ So.manifold.inner.f) ∘ k.right.inside.f :=
  funext fun x => (k.rightMap _).trans (congrArg k.targetCut.j (congrFun k.right.interior x))

lemma through (x) :
    k.gluedMap ∘ (sourceCut L R).tube =ᶠ[𝓝 (x, 0)] k.targetCut.tube ∘
      Prod.map k.left.boundaryEmbedding.f id := by
  obtain ⟨d, h, p⟩ := collar k.left
  obtain ⟨e, g, q⟩ := collar k.right
  filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt
    (Ioo_mem_nhds (neg_lt_zero.mpr (show 0 < d.val from h))
      (show 0 < e.val from g))] with ⟨y, t⟩ hy
  change k.gluedMap ((sourceCut L R).tube (y, t)) = k.targetCut.tube (k.left.boundaryEmbedding.f y,
      t)
  rcases Band.pos_or_neg t with ⟨t,rfl⟩|⟨t,rfl⟩
  · rw [CollarGluing.tube_pos, k.rightMap, CollarGluing.tube_pos, k.agree]
    exact congrArg k.targetCut.j (q t (le_of_lt hy.2) y)
  rw [CollarGluing.tube_neg, k.leftMap, CollarGluing.tube_neg]
  exact congrArg k.targetCut.i (p t (le_of_lt (show t.val < d.val from neg_lt_neg_iff.mp hy.1)) y)

lemma loc_edge (x) :
    (gluedManifold L R).atlas.LocalDiffeoAt Z.atlas k.gluedMap ((sourceCut L R).tube (x, 0)) :=
  SmoothStructure.LocalDiffeoAt.cancel_right ((sourceCut L R).smooth_gluedAtlas.tube_local (x, 0))
    (SmoothStructure.LocalDiffeoAt.congr_of_eventuallyEq (SmoothStructure.LocalDiffeo.comp
      (SmoothStructure.LocalDiffeo.prod k.left.boundaryEmbedding.preservesOrientation.regular bandAtlas.id_local) k.smoothCut.tube_local _) (k.through x).symm)

lemma loc : (gluedManifold L R).atlas.LocalDiffeo Z.atlas k.gluedMap := by
  intro z
  rcases (sourceCut L R).pushout.onto z with ⟨x,rfl⟩|⟨x,rfl⟩
  · rcases L.manifold.inner_or_boundary x with ⟨x,rfl⟩|⟨y,rfl⟩
    · apply SmoothStructure.LocalDiffeoAt.cancel_right ((sourceCut L R).smooth_gluedAtlas.red x)
      rw [k.leftMap_in]
      exact SmoothStructure.LocalDiffeo.comp k.left.inside.preservesOrientation.regular
        k.smoothCut.red _
    rw [← (sourceCut L R).tube_zero]; exact k.loc_edge _
  rcases R.manifold.inner_or_boundary x with ⟨x,rfl⟩|⟨y,rfl⟩
  · apply SmoothStructure.LocalDiffeoAt.cancel_right ((sourceCut L R).smooth_gluedAtlas.blue x)
    rw [k.rightMap_in]
    exact SmoothStructure.LocalDiffeo.comp k.right.inside.preservesOrientation.regular
      k.smoothCut.blue _
  rw [show (sourceCut L R).j (R.manifold.collar.boundary y) = (sourceCut L R).tube (y, 0) from
    ((sourceCut L R).tube_pos y 0).symm]; exact k.loc_edge _

end CompatiblePair

structure OrientedPair (L R : OrientedBody K) (No So : OrientedBody K') (Z : OpenManifold (n+1))
    (M : OrientedManifold (n+1)) extends CompatiblePair L R No So Z where
  identification : Z.atlas.Diffeo M.atlas
  left_preserves : Orientation.PreservesOrientation No.orientation M.orientation (identification ∘ (targetCut.i ∘ No.manifold.inner.f))
  right_preserves : Orientation.PreservesOrientation So.orientation M.orientation (identification ∘ (targetCut.j ∘ So.manifold.inner.f))

namespace OrientedPair
variable {M : OrientedManifold (n+1)} (v : OrientedPair L R No So Z M)

lemma move : (gluedManifold L R).atlas.LocalDiffeo M.atlas (v.identification ∘ v.gluedMap) :=
  SmoothStructure.LocalDiffeo.comp v.loc v.identification.isLocalDiffeomorph

lemma injective : Injective (v.identification ∘ v.gluedMap) := v.identification.injective.comp v.inj

lemma emb : IsEmbedding (v.identification ∘ v.gluedMap) :=
  (SmoothStructure.LocalDiffeo.isOpenEmbedding v.move v.injective).isEmbedding

def orientedManifold : OrientedManifold (n+1) where
  toOpenManifold := gluedManifold L R
  orientation := Orientation.pullOrientation v.move M.orientation
  hausdorff := v.emb.t2Space
  secondCountable := v.emb.isInducing.secondCountableTopology

def embedding : OrientedEmbedding v.orientedManifold M :=
  ⟨_, Orientation.positive_pullOrientation v.move M.orientation, v.injective⟩

lemma positive_leftMap :
    Orientation.PreservesOrientation L.orientation v.orientedManifold.orientation
      ((sourceCut L R).i ∘ L.manifold.inner.f) := by
  apply v.embedding.preservesOrientation.of_comp_left v.embedding.inj
  change Orientation.PreservesOrientation _ _ (v.identification ∘ (v.gluedMap ∘ _))
  rw [v.leftMap_in]
  exact v.left.inside.preservesOrientation.comp v.left_preserves

lemma positive_rightMap :
    Orientation.PreservesOrientation R.orientation v.orientedManifold.orientation
      ((sourceCut L R).j ∘ R.manifold.inner.f) := by
  apply v.embedding.preservesOrientation.of_comp_left v.embedding.inj
  change Orientation.PreservesOrientation _ _ (v.identification ∘ (v.gluedMap ∘ _))
  rw [v.rightMap_in]
  exact v.right.inside.preservesOrientation.comp v.right_preserves

def cut : OrientedCut v.orientedManifold L R where
  toCollarGluing := sourceCut L R
  smoothCut := (sourceCut L R).smooth_gluedAtlas
  left := ⟨_, v.positive_leftMap, (sourceCut L R).pushout.closed_left.injective.comp
    L.manifold.inner.open_emb.injective⟩
  right := ⟨_, v.positive_rightMap, (sourceCut L R).pushout.closed_right.injective.comp
    R.manifold.inner.open_emb.injective⟩
  viaLeft := rfl
  viaRight := rfl

end OrientedPair
end GlueEmbeddings

def GlueEmbeddings.glueExterior {n : ℕ} {K : OpenManifold n} {L R : OrientedBody K}
    {M : CompactPiece (n+1)} (s : CornerCut M)
    (l : CollarEmbedding (GlueEmbeddings.chamber L) s.leftExteriorPiece.toCollaredPiece)
      (r : CollarEmbedding (GlueEmbeddings.chamber R) s.rightExteriorPiece.toCollaredPiece)
    (g : l.boundaryEmbedding.f = r.boundaryEmbedding.f) :
    GlueEmbeddings.OrientedPair L R s.leftExteriorPiece.toCollaredPiece.cell
      s.rightExteriorPiece.toCollaredPiece.cell s.cut.gluing.boundaryManifold
      M.toCollaredPiece.orientedBoundary where
  targetCut := s.cut.boundaryGluing
  smoothCut := s.cut.smooth_boundaryGluing
  left := l
  right := r
  agree := g
  identification := s.cut.gluedEquiv.boundaryMap
  left_preserves := s.edgeL_pos
  right_preserves := s.edgeR_pos

end

end OAI.Geometry.Manifold.Collars
