import OAI.Geometry.Manifold.Collars.BodyFilling
import OAI.Geometry.Manifold.SurfaceOrientation

/-!
A collared embedding pulls back the interior orientation. Compatibility with an oriented
boundary chart detects the sign on a connected interior, and pushing the collar inward
preserves this sign.
-/

namespace OAI.Geometry.Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting TangentOrientation
open Set Function Filter _root_.Topology

def Collars.BodyEmbedding.inducedBody {X : Type} [TopologicalSpace X] {n : ℕ} {a : OpenManifold n}
    {A : CollaredManifold X a} (R : Collars.CompactPiece n) (i : Collars.BodyEmbedding A R.body) :
      Collars.CompactBody a where
  X := X
  manifold := A
  hausdorff := i.emb.isEmbedding.t2Space
  secondCountable := i.emb.isEmbedding.isInducing.secondCountableTopology
  compact := i.emb.compactSpace
  orientation := Orientation.pullOrientation i.reg R.cell.orientation

lemma Collars.BodyEmbedding.preserves_boundaryOrientation {m : ℕ} {A B : Collars.CompactPiece m}
    (j : Collars.BodyEmbedding A.body B.body)
    (pos : Orientation.PreservesOrientation A.cell.orientation B.cell.orientation j.inside)
    {T : OpenManifold m} (w : Orientation.Field T)
    {a : T.X → A.bd.X} (ra : T.atlas.LocalDiffeo A.bd.atlas a)
    {b : T.X → B.bd.X} (rb : T.atlas.LocalDiffeo B.bd.atlas b)
    (e : ∀ x h, j.point (A.body.collar.map (a x, h)) =
      B.body.collar.map (b x, h)) :
    Orientation.PreservesOrientation w A.outward a ↔ Orientation.PreservesOrientation w B.outward
      b := by
  have E : B.body.innerCollar ∘ Prod.map b id = j.inside ∘ A.body.innerCollar ∘ Prod.map a id := by
    funext x
    apply B.body.inner.open_emb.injective
    simp only [comp_apply, j.formula, A.body.map_innerCollar, B.body.map_innerCollar]
    exact (e x.1 (toHalf x.2)).symm
  unfold Collars.CompactPiece.outward Collars.CompactBody.outward
  rw [Orientation.Boundary.positive_boundary_iff _ _ _ ra,
      Orientation.Boundary.positive_boundary_iff _ _ _ rb, E]
  exact Orientation.Boundary.positive_comp_iff ((ra.prod unitIntervalAtlas.id_local).comp
      A.body.innerCollar_local) pos

lemma Orientation.Boundary.bodyMap_positive_iff_on_boundary {n : ℕ} {A B T : OpenManifold n}
    (M : RegionOver A) (N : RegionOver B)
    {u : Orientation.Field M.manifold.inner.domain} (v : Orientation.Field N.manifold.inner.domain)
      {w : Orientation.Field T}
    {f : T.X → A.X}
    (j : Collars.BodyMap M.manifold N.manifold)
    (conn : PreconnectedSpace M.manifold.inner.domain.X) (nt : Nonempty T.X)
    (hf : Orientation.PreservesOrientation w (Orientation.boundary M u) f) :
    Orientation.PreservesOrientation u v j.inside ↔ Orientation.PreservesOrientation w
      (Orientation.boundary N v) (j.edge ∘ f) :=
  Orientation.Boundary.positive_iff_on_boundary M N conn nt hf
    (SmoothStructure.LocalDiffeo.comp hf.regular j.localDiffeo) j.regular
    (fun x t => (j.map_innerCollar (f x) t).symm)

section
variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  {A T E : OpenManifold n} [CompactSpace T.X]
  (C : BoundaryPairing A T E)
  (P : CollaredManifold M A)
  (u : Orientation.Field P.inner.domain)

lemma Orientation.Boundary.positive_innerPush :
    Orientation.PreservesOrientation u u (C.innerPush P) := by
  let S := C.pairedCollar P
  let d := CollarShift.threshold
  have fixed (x : P.inner.domain.X) (h : P.inner.f x ∉ S.truncation d) :
      Orientation.PreservesOrientationAt u u (C.innerPush P) x := by
    apply ((Orientation.PreservesOrientation.identity u).pointwise x).germ
    filter_upwards [P.inner.open_emb.continuous.continuousAt
      ((S.isCompact_truncation d).isClosed.isOpen_compl.mem_nhds h)] with y hy
    apply P.inner.open_emb.injective
    rw [C.map_innerPush]
    exact (S.reparam_eq_self hy _ CollarShift.shift_eq_self).symm
  apply Orientation.positive_of
  intro x
  by_cases h : P.inner.f x ∈ range S.map
  · obtain ⟨⟨y, t⟩, eq⟩ := h
    have zero : t ≠ 0 := by
      rintro rfl
      exact P.inner_not_boundary x ⟨C.paired y, eq⟩
    obtain ⟨w, rfl⟩ := Band.exists_toHalf zero
    let i (v : OpenUnit) := P.innerCollar (C.paired y, v)
    have k (v) : P.inner.f (i v) = S.map (y, toHalf v) := P.map_innerCollar _
    have : PreconnectedSpace OpenUnit := Subtype.preconnectedSpace isPreconnected_Ioo
    have con := isPreconnected_range (f := i)
      (P.innerCollar_local.contMDiff.continuous.comp (continuous_const.prodMk continuous_id))
    let z : OpenUnit := ⟨7/8, by norm_num⟩
    exact (fixed (i z) (by
      rw [k, S.mem_truncation_iff]; change ¬ ((7 : ℝ)/8 ≤ 3/4); norm_num)).extend con
        (fun v _ => C.local_innerPush P v) (mem_range_self _)
          ⟨w, P.inner.open_emb.injective ((k w).trans eq)⟩
  exact fixed _ (S.outside_truncation h)

lemma Orientation.Boundary.positive_of_pushIn {X : OpenManifold (n+1)} (v : Orientation.Field X)
    {f : M → X.X}
    (r : P.inner.domain.atlas.LocalDiffeo X.atlas (f ∘ P.inner.f))
    (h : Orientation.PreservesOrientation u v ((f ∘ C.pushIn P) ∘ P.inner.f)) :
    Orientation.PreservesOrientation u v (f ∘ P.inner.f) := by
  have g := Orientation.positive_pullOrientation r v
  have e : (f ∘ C.pushIn P) ∘ P.inner.f =
      (f ∘ P.inner.f) ∘ C.innerPush P :=
    funext fun x => congrArg f (C.map_innerPush P x).symm
  rw [e] at h
  rw [h.uniq ((Orientation.Boundary.positive_innerPush C P _).comp g)]
  exact g

end

end

end OAI.Geometry.Manifold
