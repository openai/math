import OAI.Geometry.ExoticSphere.TorusCollar.Compression
import OAI.Geometry.Manifold.Collars.PiecePartitions
import OAI.Geometry.Skein.SeamRestriction

/-!
The actions at the two ends of a torus collar intertwine through the cut bimodule.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace TorusCollar
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein Skein.TangleCategory Decomposition Skein.FramedFamily Skein.PhasedTangle
  Skein.CylinderMovie Skein.EnhancedSewing AnnularWords Sweep OAI.Algebra.BigradedComplex
  OAI.CategoryTheory.BigradedDG

variable {s t : PhasedSite .lifted} {x : EnhancedSewing.PhasedTangle s}
variable {R : PhasedCategories} {A : CylinderAlgebra .lifted}
variable {M : Models} {b : CylinderOps} {T : SweepSystem R b M}

variable {V : OpenManifold 2}

attribute [local instance] sep

lemma CollarEmbedding.productAtHeight_of_factorization [T1Space V.X] {E : OpenManifold 1}
    (c : CollarEmbedding M s) (x : EnhancedSewing.PhasedTangle s)
    {a : M.torus.X → V.X} (ha : M.torus.atlas.LocalDiffeo V.atlas a)
    {g : E.X → Band} (hg : E.atlas.LocalDiffeo openBand.atlas g)
    {f : V.X × E.X → s.piece.inside.X} (hf : (V.prod E).atlas.LocalDiffeo s.piece.inside.atlas f)
    (e : c.f ∘ Prod.map id g = f ∘ Prod.map a id)
    {q : PhasedPoints .lifted V} {p : MarkedTorus M}
    (eq : gaugePull _ a 1 (boundaryOfBeads q).field = (boundaryOfBeads p).field)
    (u : E.X)
    (h : ∀ z, gaugePull (V.prod E) f 1 (decoratedTangle x).field (a z, u) =
      gaugePull (V.prod E) Prod.fst 1 (boundaryOfBeads q).field (a z, u)) :
    c.ProductAtHeight x p (g u) := by
  intro z
  have G : LocalDiffeoAt (M.torus.toOpenManifold.prod E) (torusBand M) (Prod.map id g) (z, u) :=
    localDiffeoAt_id.prod (hg u)
  have A' : LocalDiffeoAt M.torus.toOpenManifold V a z := ha z
  have A : LocalDiffeoAt (M.torus.toOpenManifold.prod E) (V.prod E) (Prod.map a id) (z, u) :=
    A'.prod localDiffeoAt_id
  have C : LocalDiffeoAt (torusBand M) (Inner s.piece) c.f (z, g u) := c.reg _
  have F : LocalDiffeoAt (V.prod E) (Inner s.piece) f (a z, u) := hf _
  refine (gaugePull_cancel G.bij.2 (g := 1)).mp ?_
  unfold productMarking
  rw [CollaredCut.CutCollar.pullField_comp G.smoothAt C.smoothAt, e,
    CollaredCut.CutCollar.pullField_comp G.smoothAt smoothAt_fst,
    ← CollaredCut.CutCollar.pullField_comp A.smoothAt F.smoothAt, ← eq]
  refine (gaugePull_mono (h z)).trans ?_
  rw [CollaredCut.CutCollar.pullField_comp A.smoothAt smoothAt_fst]
  exact (CollaredCut.CutCollar.pullField_comp smoothAt_fst A'.smoothAt _).symm

lemma CollarEmbedding.through (c : CollarEmbedding M s)
    {a : M.torus.X → s.piece.bd.X} (ha : M.torus.atlas.LocalDiffeo s.piece.bd.atlas a)
    (e : ∀ z t, s.piece.body.innerCollar (a z, t) = c.f (z, ClosedBand.innerLeft t)) :
    ∃ p, ∀ x : EnhancedSewing.PhasedTangle s, ∃ d : Band, ∀ t, t < d → c.ProductAtHeight x p t := by
  have : T2Space s.piece.bd.X := s.piece.orientedBoundary.hausdorff
  obtain ⟨p, eq⟩ := marking (p := s.ends) ha
  refine ⟨p, fun x => ?_⟩
  obtain ⟨d, k⟩ := (decoratedTangle x).collar
  refine ⟨ClosedBand.innerLeft d, fun t (ht : t.val < d.val - 1) => ?_⟩
  let u : OpenUnit := ⟨t.val+1, by linarith only [t.prop.1], by linarith only [ht, d.prop.2]⟩
  have lt : u < d := show t.val+1 < d.val by linarith
  rw [show t = ClosedBand.innerLeft u from Subtype.ext (add_sub_cancel_right ..).symm]
  exact c.productAtHeight_of_factorization x ha (E := openUnitInterval) ClosedBand.innerLeft_local
    (strip_here s.piece)
    (funext fun _ => (e ..).symm) eq u (fun z => k (a z, u) lt)

def ClosedCollar.minus (c : ClosedCollar M s) : ClosedCollar M s.minus where
  f := c.f
  reg := c.reg
  inj := c.inj
  closed := c.closed
  interior := c.interior
  through := by
    obtain ⟨p, h⟩ := c.through
    exact ⟨p, fun x => h x.unminus⟩

def CollarEmbedding.Restriction (c : CollarEmbedding M s) (a : M.torus.X → s.piece.bd.X) : Prop :=
  ∃ (k : M.torus.X → M.torus.X) (g : OpenUnit → Band),
    ∀ z t, s.piece.body.innerCollar (a z, t) = c.f (k z, g t)

lemma CollarEmbedding.Restriction.pre {c : CollarEmbedding M s} {a : M.torus.X → s.piece.bd.X}
    (h : c.Restriction a) (l : M.torus.X → M.torus.X) : c.Restriction (a ∘ l) := by
  obtain ⟨k, g, h⟩ := h
  exact ⟨k ∘ l, g, fun _ _ => h _ _⟩

namespace Pipes

variable {I : Type} {W : Manifold.Collars.CompactPiece 2}
  (p : Manifold.Collars.CylinderDecomposition I W) (i : I)
open Manifold.TorusGluing

abbrev inside := (p.component i).bodyMap.inside

abbrev toLo : smoothTorus.X → W.bd.X := (p.component i).edge ∘ Sum.inl

abbrev toHi : smoothTorus.X → W.bd.X := (p.component i).edge ∘ Sum.inr

lemma lo (z t) :
    W.body.innerCollar (toLo p i z, t) = inside p i (z, ClosedBand.innerLeft t) := by
  apply W.body.inner.open_emb.injective
  exact (W.body.map_innerCollar ..).trans (((p.component i).bodyMap.formula
        (z, ClosedBand.innerLeft t)).trans
    ((p.component i).collar (.inl z) (toHalf t))).symm

lemma hi (z t) :
    W.body.innerCollar (toHi p i z, t) = inside p i (z, ClosedBand.innerRight t) := by
  apply W.body.inner.open_emb.injective
  exact (W.body.map_innerCollar ..).trans (((p.component i).bodyMap.formula
        (z, ClosedBand.innerRight t)).trans
    ((p.component i).collar (.inr z) (toHalf t))).symm

variable (M)

include p M in
lemma interior : NoCompactInteriorComponent W.toCollaredPiece := by
  intro x hx
  obtain ⟨⟨i, y⟩, rfl⟩ := p.bodyDecomposition.inside_union.surjective x
  have h := p.bodyDecomposition.inside_embedding i
  apply hasInterior M y
  exact (h.isCompact_preimage hx).of_isClosed_subset isClosed_connectedComponent
    (h.continuous.mapsTo_connectedComponent y)

variable (q : PhasedPoints .lifted W.bd)

def closedCollar : ClosedCollar M ⟨W.toCollaredPiece, q⟩ where
  f := inside p i
  reg := (p.component i).bodyMap.regular
  inj := (p.bodyDecomposition.inside_embedding i).injective
  interior := interior M p
  closed := (p.bodyDecomposition.inside_embedding i).isClosed_range
  through := CollarEmbedding.through _ (a := toLo p i)
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeo_inl _ _) (p.component i).localDiffeo) (lo p i)

lemma lo_restriction : (closedCollar M p i q).Restriction (toLo p i) :=
  ⟨id, _, lo p i⟩

lemma hi_restriction : (closedCollar M p i q).Restriction (toHi p i) :=
  ⟨id, _, hi p i⟩

end Pipes
end TorusCollar

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace TorusCollar
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein Skein.TangleCategory Decomposition Skein.FramedFamily Skein.PhasedTangle
  Skein.CylinderMovie Skein.EnhancedSewing AnnularWords Sweep OAI.Algebra.BigradedComplex
  OAI.CategoryTheory.BigradedDG

variable {s t : PhasedSite .lifted} {x : EnhancedSewing.PhasedTangle s}
variable {R : PhasedCategories} {A : CylinderAlgebra .lifted}
variable {M : Models} {b : CylinderOps} {T : SweepSystem R b M}

lemma FactorsThroughProduct.interval {X : Type} {a b c : (torusBand M).X → X} {f g}
    (h : a = c ∘ Prod.map id f)
    (k : b = c ∘ Prod.map id g)
    (r : range f ⊆ range g) : FactorsThroughProduct a b := by
  choose d e using fun t => r (mem_range_self (f := f) t)
  exact ⟨id, d, by
    rw [h, k]
    exact funext fun _ => congrArg c (Prod.ext rfl (e _).symm)⟩

lemma both_sides (H : PhasedComparison R A) (sound : IndependentOfSlice T) {p : MarkedTorus M}
    (c : CollarEmbedding M s) (r : ∀ᶠ t in 𝓝 (0 : Band), c.ProductAtHeight x p t) :
    ∃ (u v : UnitSlice M b x) (f g : Band → OpenUnit),
      u.f = c.f ∘ Prod.map id (negBand ∘ f) ∧
      v.f = c.f ∘ Prod.map id (posBand ∘ g) ∧
      u.mode T = v.mode T := by
  obtain ⟨⟨l, h⟩, ⟨lo, hi⟩, ok⟩ := (nhds_basis_Ioo _).mem_iff.mp r
  obtain ⟨w, d, dw, rd⟩ := CollarEmbedding.subcollar_unitSlice_eq b (lo.trans hi) (fun _ h => ok h)
  obtain ⟨u, f, uf, rf⟩ := CollarEmbedding.subcollar_unitSlice b lo
    (fun _ h => ok ⟨h.1, h.2.trans hi⟩)
  obtain ⟨v, g, vg, rg⟩ := CollarEmbedding.subcollar_unitSlice b hi
    (fun _ h => ok ⟨lo.trans h.1, h.2⟩)
  let f' (t) : OpenUnit :=
    ⟨-(f t).val, neg_pos.mpr (rf (mem_range_self t)).2, neg_lt.mpr (f t).prop.1⟩
  let g' (t) : OpenUnit := ⟨(g t).val, (rg (mem_range_self t)).1, (g t).prop.2⟩
  have e : negBand ∘ f' = f := funext fun _ => Subtype.ext (neg_neg _)
  refine ⟨u, v, f', g', by rw [e, uf], vg, ?_⟩
  rw [sound.inside H w u (.interval uf dw (by
    rw [rd]
    exact rf.trans (Ioo_subset_Ioo le_rfl hi.le))),
    sound.inside H w v (.interval vg dw (by
      rw [rd]
      exact rg.trans (Ioo_subset_Ioo lo.le le_rfl)))]

variable {Y : Manifold.Collars.OrientedManifold 3} {V : OpenManifold 2}
  {L N : Manifold.Collars.OrientedBody V}
variable (g : Manifold.Collars.OrientedCut Y L N)
variable {q : PhasedPoints .lifted V} {c : Gluing}

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

lemma intertwines (H : PhasedComparison R A) (sound : IndependentOfSlice T) (rig : c.PreservesSeam)
    (u : ClosedCollar M (endAt L q)) (v : ClosedCollar M (endAt N q))
    {a : M.torus.X → V.X} (ha : M.torus.atlas.LocalDiffeo V.atlas a) (hinj : Injective a)
    (hu : u.Restriction a) (hv : v.Restriction a)
    (x y) (i : ℤ) :
    (R.one ((c.pair g q).slotL y)).mapCohomology (u.mode T i x) =
      (R.one ((c.pair g q).slotR x)).mapCohomology (v.mode T i y) := by
  let z : CollarEmbedding M (closedSite .lifted Y) :=
    ⟨g.tube ∘ Prod.map a id,
      SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod ha openBand.atlas.id_local) g.here_run,
      g.isOpenEmbedding_tube.injective.comp (hinj.prodMap injective_id)⟩
  have : T2Space V.X := (Manifold.Collars.CollaredPiece.orientedBoundary ⟨_, L⟩).hausdorff
  obtain ⟨p, e⟩ := marking (p := q) ha
  obtain ⟨d, r⟩ := rig.collar g q x y
  have read : ∀ᶠ t in 𝓝 (0 : Band), z.ProductAtHeight (c.join g q x y) p t := by
    have ct : Continuous (fun t : Band => |t.val|) := continuous_subtype_val.abs
    have k : |(0 : Band).val| < d.val := abs_zero.trans_lt d.prop.1
    filter_upwards [(isOpen_lt ct continuous_const).mem_nhds k] with t ht
    exact z.productAtHeight_of_factorization _ ha (E := openBand) openBand.atlas.id_local g.here_run
      rfl e t
      (fun _ => r _ _ ht)
  obtain ⟨m, n, f, l, mf, nl, eq⟩ := both_sides H sound z read
  have mw : FactorsThroughProduct m.f (g.left.f ∘ u.f) := by
    obtain ⟨k, h, hk⟩ := hu
    refine ⟨k, h ∘ f, (mf.trans (funext fun w =>
      (g.left_innerCollar (a w.1) (f w.2)).symm.trans (congrArg _ (hk _ _))))⟩
  have nw : FactorsThroughProduct n.f (g.right.f ∘ v.f) := by
    obtain ⟨k, h, hk⟩ := hv
    refine ⟨k, h ∘ l, (nl.trans (funext fun w =>
      (g.right_innerCollar (a w.1) (l w.2)).symm.trans (congrArg _ (hk _ _))))⟩
  rw [← (c.embeddings_eq g q).1] at mw
  rw [← (c.embeddings_eq g q).2] at nw
  rw [u.placed H sound _ m mw, v.placed H sound _ n nw, eq]

end TorusCollar

end

end OAI.Geometry.ExoticSphere
