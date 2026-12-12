import OAI.CategoryTheory.BigradedDG.Morita.BarCommutator
import OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence
import OAI.Geometry.ExoticSphere.Excision.ExactCuts
import OAI.Geometry.ExoticSphere.Sweep.BoundaryCollars
import OAI.Geometry.ExoticSphere.Sweep.CyclicSweep

/-!
Shorten the boundary collar to move sweep coefficients through a cut. Compare the resulting actions
in the reduced and lifted theories.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep.Sliding
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.CylinderMovie
  Skein.EnhancedSewing AnnularWords Sweep OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {s u : PhasedSite h}
  {R : PhasedCategories} {A : CylinderAlgebra h} {i : ℤ}

namespace CollarRestriction
variable (d : OpenUnit)

def bend (x : Half) : Half :=
  ⟨d.val*x.val, mul_nonneg d.prop.1.le x.prop.1,
    (mul_lt_of_lt_one_right d.prop.1 x.prop.2).trans d.prop.2⟩

lemma mono : StrictMono (bend d) :=
  fun x y h => mul_lt_mul_of_pos_left (show x.val < y.val from h) d.prop.1

lemma reach (x : Half) : x ∈ range (bend d) ↔ x.val < d.val := by
  constructor
  · rintro ⟨x, rfl⟩; exact mul_lt_of_lt_one_right d.prop.1 x.prop.2
  · intro lt
    exact ⟨⟨_, div_nonneg x.prop.1 d.prop.1.le, (div_lt_one d.prop.1).mpr lt⟩,
      Subtype.ext (mul_div_cancel₀ x.val d.prop.1.ne')⟩

lemma emb : IsOpenEmbedding (bend d) := by
  have ind : IsEmbedding (bend d) := by
    refine ⟨IsInducing.of_comp (g := fun x : Half => x.val / d.val)
      ((continuous_const.mul continuous_subtype_val).subtype_mk _)
      (continuous_subtype_val.div_const _) ?_, (mono d).injective⟩
    convert IsInducing.subtypeVal using 1
    funext x
    exact mul_div_cancel_left₀ _ d.prop.1.ne'
  refine ⟨ind, ?_⟩
  rw [show range (bend d) = {x | x.val < d.val} from ext (reach d)]
  exact isOpen_lt continuous_subtype_val continuous_const

def inner (x : OpenUnit) : OpenUnit :=
  ⟨_, mul_pos d.prop.1 x.prop.1, (bend d (toHalf x)).prop.2⟩

lemma reg : openUnitInterval.atlas.LocalDiffeo openUnitInterval.atlas (inner d) := by
  let p := Manifold.Collars.IncreasingDiffeo.affine d.val 0 d.prop.1
  have e : Subtype.val ∘ inner d = p ∘ Subtype.val :=
    funext fun x => (add_zero _).symm
  intro x
  exact SmoothStructure.cancel_left (localDiffeo_val 0 1 _) Subtype.val_injective
    (e.symm ▸ SmoothStructure.LocalDiffeo.comp (localDiffeo_val 0 1) p.positive.regular x)

variable (M : Manifold.Collars.CollaredPiece 2)

def strap : Collar M.bd.X M.X where
  map := M.body.collar.map ∘ Prod.map id (bend d)
  emb := M.body.collar.emb.comp (.prodMap .id (emb d))
  closed := by
    have e : bend d 0 = 0 := Subtype.ext (mul_zero _)
    change IsClosed (range (fun x => M.body.collar.map (x, bend d 0)))
    rw [e]
    exact M.body.collar.closed

def body : CollaredManifold M.X M.bd where
  collar := strap d M
  inner := M.body.inner
  mem_inner_iff x := by
    have e : bend d 0 = 0 := Subtype.ext (mul_zero _)
    have k : (strap d M).boundary = M.body.collar.boundary :=
      funext fun y => congrArg (M.collar y) e
    rw [k]
    exact M.body.mem_inner_iff _
  collar_local := by
    convert SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod M.bd.atlas.id_local (reg d))
      M.body.innerCollar_local using 1
    funext z
    apply M.body.inner.open_emb.injective
    rw [M.body.inner.map_pull, comp_apply, M.body.map_innerCollar]
    rfl

def restrictedPiece : Manifold.Collars.CollaredPiece 2 :=
  ⟨M.bd, { M.cell with
    manifold := body d M
    proper := by
      intro t
      convert M.cell.proper (bend d t) using 1
      ext x
      constructor
      · rintro ⟨⟨y, u⟩, h, rfl⟩; exact ⟨(y, bend d u), (mono d).monotone h, rfl⟩
      · rintro ⟨⟨y, u⟩, (h : u.val ≤ _), rfl⟩
        obtain ⟨u, rfl⟩ := (reach d u).mpr (h.trans_lt ((reach d _).mp (mem_range_self _)))
        exact ⟨(y, u), (mono d).le_iff_le.mp h, rfl⟩ }⟩

lemma rise :
    (CollarRestriction.restrictedPiece d M).body.innerCollar = M.body.innerCollar ∘ Prod.map id (inner d) :=
  funext fun z => M.body.inner.open_emb.injective
    (((CollarRestriction.restrictedPiece d M).body.map_innerCollar z).trans (M.body.map_innerCollar
          (Prod.map id (inner d) z)).symm)

lemma low (z) : M.interiorDepth ((CollarRestriction.restrictedPiece d M).body.innerCollar z) < d.val := by
  rw [rise]
  exact (M.interiorDepth_innerCollar _ _).trans_lt (mul_lt_of_lt_one_right d.prop.1 z.2.prop.2)

abbrev cell (s : PhasedSite h) : PhasedSite h := ⟨CollarRestriction.restrictedPiece d s.piece, s.ends⟩

lemma cell_wire (x : EnhancedSewing.PhasedTangle s) :
    ∃ z : EnhancedSewing.PhasedTangle (cell d s), (decoratedTangle z).field =
      (decoratedTangle x).field := by
  refine ⟨basedTangle _ (@realize _ _ (site (cell d s)) _ (decoratedTangle x).compatible
        (decoratedTangle x).trivialAtInfinity ?_), rfl⟩
  obtain ⟨t, ht⟩ := (decoratedTangle x).collar
  refine ⟨t, fun y hy => ?_⟩
  change gaugePull (CollarDomain s.piece) (CollarRestriction.restrictedPiece d s.piece).body.innerCollar 1
    (decoratedTangle x).field y =
    gaugePull (CollarDomain s.piece) Prod.fst 1 (site s).boundary.field y
  have f : LocalDiffeoAt (CollarDomain s.piece) (CollarDomain s.piece)
      (Prod.map id (inner d)) y := localDiffeoAt_id.prod (reg d _)
  rw [rise, ← Cylinder.pullField_comp f.smoothAt (strip_here s.piece _).smoothAt]
  have lo : inner d y.2 < y.2 := mul_lt_of_lt_one_left y.2.prop.1 d.prop.2
  exact (gaugePull_mono (ht _ (lo.trans hy))).trans (Cylinder.pullField_comp f.smoothAt smoothAt_fst
      _)

lemma transfer (H : PhasedComparison R A) (x y : EnhancedSewing.PhasedTangle s) :
    ∃ k : UnaryOp s (cell d s), k.embedding.f = id ∧
      Injective ((R.one k).mapCohomology (i := x) (i' := y)) := by
  obtain ⟨z, hz⟩ := cell_wire d x
  let e : Manifold.Collars.OrientedEmbedding s.piece.inside s.piece.inside :=
    ⟨id, .identity _, injective_id⟩
  obtain ⟨k, hk, ok⟩ := unary_exists (u := cell d s) e x z ((gaugePull_id _).trans hz)
  obtain ⟨l, hl, ol⟩ := unary_exists (s := cell d s) e z x ((gaugePull_id _).trans hz.symm)
  refine ⟨k, hk, fun a b h => ?_⟩
  have iden : k.comp l = .self s := by
    refine phasedUnary_span ?_ x ((congrArg l.obj ok).trans ol)
    change l.embedding.f ∘ k.embedding.f = id
    rw [hl, hk]
    rfl
  have g : (R.one (k.comp l)).mapCohomology a = (R.one (k.comp l)).mapCohomology b := by
    rw [H.followed, H.followed, h]
  rwa [iden, H.self, H.self] at g

lemma cell_hasProductFrame (k : UnaryOp s (cell d s)) (hk : k.embedding.f = id)
    (f : (Sliding.Band Y).X → s.piece.inside.X) (x : EnhancedSewing.PhasedTangle s)
      (p : SurfacePoints h Y) (t : Manifold.Gluing.Band)
    (r : HasProductFrame f x p t) : HasProductFrame (s := cell d s) f (k.obj x) p t := by
  have m :
      gaugePull (Inner s.piece) k.embedding.f 1 (decoratedTangle (k.obj x)).field =
        (decoratedTangle x).field :=
    (phasedUnary k).pull_insert (fun _ => decoratedTangle x) ()
  rw [hk, gaugePull_id] at m
  intro y; rw [m]; exact r y

end CollarRestriction

/-- Statement on true seams only. -/
def CommutesAcrossSeam (R : PhasedCategories) (h : PhaseMode) : Prop :=
  ∀ {s : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2} [PreconnectedSpace Y.X]
    {i} (r : BandOperator Y h R i) (σ : Seam s Y)
    {x y} {p q} (j : BandFactorization Y (s := s) x) (k : BandFactorization Y (s := s) y),
    (∀ t, HasProductFrame σ.band.f x p t) → (∀ t, HasProductFrame σ.band.f y q t) →
    (∀ g : Manifold.Gluing.Band → Manifold.Gluing.Band,
      σ.band.f = j.f ∘ Prod.map id g →
      σ.band.f = k.f ∘ Prod.map id g →
      (R.C s).LocallyNilpotentCommutator (j.inducedOperator r) (k.inducedOperator r))

abbrev BandEmbedding (Y : Manifold.Collars.OrientedManifold 2) (s : PhasedSite h) :=
  Manifold.Collars.OrientedEmbedding (Sliding.Band Y) s.piece.inside

lemma exists_subband [PreconnectedSpace Y.X] (e : BandEmbedding Y s) {a b : Manifold.Gluing.Band}
    (lt : a < b) :
    ∃ (f : BandEmbedding Y s) (g : Manifold.Gluing.Band → Manifold.Gluing.Band),
      f.f = e.f ∘ Prod.map id g ∧ ∀ t, g t ∈ Ioo a b := by
  obtain ⟨k, r, i, kb⟩ := TorusCollar.CollarEmbedding.intervalSegment lt
  obtain ⟨f, g, -, hf⟩ := align
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod Y.atlas.id_local r) e.preservesOrientation.regular)
    (e.inj.comp (injective_id.prodMap i))
  exact ⟨f, k ∘ g, hf, fun _ => kb (mem_range_self _)⟩

local instance bandIcc : CompactIccSpace Manifold.Gluing.Band :=
  ⟨by
    intro a b; apply IsInducing.subtypeVal.isCompact_iff.mpr
    convert (isCompact_Icc (a := a.val) (b := b.val)) using 1
    ext t
    constructor
    · rintro ⟨w, h, rfl⟩; exact h
    · exact fun h => ⟨⟨_, a.prop.1.trans_le h.1, h.2.trans_lt b.prop.2⟩, h, rfl⟩⟩

lemma midCompact [CompactSpace Y.X] (a b : Manifold.Gluing.Band) :
    IsCompact (Prod.snd ⁻¹' Icc a b : Set (Sliding.Band Y).X) :=
  (show (Prod.snd ⁻¹' Icc a b : Set (Sliding.Band Y).X) =
    (univ : Set Y.X) ×ˢ Icc a b by ext; exact (and_iff_right (mem_univ _)).symm) ▸
    isCompact_univ.prod isCompact_Icc

lemma mid_closed [CompactSpace Y.X] (e : BandEmbedding Y s) (r : Half) :
    IsClosed (e.f '' {z | |z.2.val| ≤ r.val}) := by
  have l : (-1 : ℝ) < r.val := neg_one_lt_zero.trans_le r.prop.1
  let a : Manifold.Gluing.Band := ⟨-r.val, neg_lt_neg r.prop.2, neg_lt.mp l⟩
  let b : Manifold.Gluing.Band := ⟨r.val, l, r.prop.2⟩
  rw [show {z : (Sliding.Band Y).X | |z.2.val| ≤ r.val} =
      Prod.snd ⁻¹' Icc a b from ext fun z => show |z.2.val| ≤ r.val ↔ _ from abs_le]
  exact ((midCompact ..).image e.embedding.continuous).isClosed

lemma hasProductFrame_subband (e : BandEmbedding Y s) {x : EnhancedSewing.PhasedTangle s}
    {p : SurfacePoints h Y}
    (f : BandEmbedding Y s) (g : Manifold.Gluing.Band → Manifold.Gluing.Band)
    (m : f.f = e.f ∘ Prod.map id g)
    (r : ∀ t, HasProductFrame e.f x p (g t)) :
    ∀ t, HasProductFrame f.f x p t :=
  fun t y => congrFun
    ((HasProductFrame.foot e.preservesOrientation.regular e.inj f g m r).trans (straight_pen p))
      (y, t)

lemma CommutesAcrossSeam.commutes_interior [PreconnectedSpace Y.X] [CompactSpace Y.X]
    (P : CommutesAcrossSeam R h) (H : PhasedComparison R A)
    (r : BandOperator Y h R i) (e : BandEmbedding Y s)
    {x y : EnhancedSewing.PhasedTangle s} {p q : SurfacePoints h Y} (j : BandFactorization Y x)
      (k : BandFactorization Y y)
    (rx : ∀ t, HasProductFrame e.f x p t) (ry : ∀ t, HasProductFrame e.f y q t)
    (jx : j.f = e.f) (ky : k.f = e.f) :
    (R.C s).LocallyNilpotentCommutator (j.inducedOperator r) (k.inducedOperator r) := by
  obtain ⟨a, b, lt⟩ := exists_pair_lt Manifold.Gluing.Band
  obtain ⟨f, g, m, hg⟩ := exists_subband e lt
  obtain ⟨d, hd⟩ := s.piece.avoid ((midCompact a b).image e.embedding.continuous)
  let σ : Seam (CollarRestriction.cell d s) Y :=
    ⟨f, mid_closed (s := s) f, Set.disjoint_left.mpr (by
      rintro _ ⟨z, rfl⟩ ⟨w, eq⟩
      have lo := CollarRestriction.low d s.piece w
      have hi := hd (f.f z) (by
        rw [m]; exact ⟨(z.1, g z.2), Ioo_subset_Icc_self (hg z.2), rfl⟩)
      exact lo.not_ge (eq.symm ▸ hi.le))⟩

  obtain ⟨u, hu, inj⟩ := CollarRestriction.transfer d H x y
  apply Morita.LocalNilpotence.locallyNilpotentCommutator_pullback _ inj
  rw [← j.inducedOperator_push H, ← k.inducedOperator_push H]
  refine P r σ (j.push u) (k.push u)
    (fun t => CollarRestriction.cell_hasProductFrame d u hu f.f x p t (hasProductFrame_subband e f g m (fun _ => rx _) _))
    (fun t => CollarRestriction.cell_hasProductFrame d u hu f.f y q t (hasProductFrame_subband e f g m (fun _ => ry _) _))
    g ?_ ?_
  · change f.f = (u.embedding.f ∘ j.f) ∘ _
    rw [m, jx, hu, id_comp]
  · change f.f = (u.embedding.f ∘ k.f) ∘ _
    rw [m, ky, hu, id_comp]

lemma path_span [CompactSpace Y.X]
    (e : BandEmbedding Y s) (K : Set s.piece.inside.X) (cp : IsCompact K)
    (small : range e.f ⊆ K) (x : EnhancedSewing.PhasedTangle s) :
    ∃ (x' : EnhancedSewing.PhasedTangle s) (p : SurfacePoints h Y),
      Nonempty (ObjectPath (decoratedTangle x) (decoratedTangle x')) ∧
      ∀ᶠ t in 𝓝 0, HasProductFrame e.f x' p t := by
  classical
  let G : CollaredCut.CutCollar h :=
    ⟨s, Y.toOpenManifold, e.f, fun _ => e.preservesOrientation.regular _, e.inj,
      fun u v => ((midCompact ..).image e.embedding.continuous).isClosed,
      (by
        refine ⟨fun z => if z ∈ K then 0 else (decoratedTangle x).field z,
          (CollaredCut.UniformEnds.act (decoratedTangle x)).mono
            (mem_of_superset cp.compl_mem_cocompact (fun z m _ => ite_eq_right m)),
          fun z => ite_eq_left (small (mem_range_self z))⟩)⟩
  obtain ⟨f, hf, w, p, r⟩ := G.straighten (decoratedTangle x) 0
  exact ⟨basedTangle s (f 1), p, ⟨⟨f, hf, rfl, w.reparam (r := id) ⟨fun _ _ => trivial,
          fun _ _ => smoothAt_id.smoothGermWithin⟩⟩⟩,
    r.mono fun _ m => m ()⟩

lemma path_pair [CompactSpace Y.X] [PreconnectedSpace Y.X]
    (e : BandEmbedding Y s) (x y : EnhancedSewing.PhasedTangle s) :
    ∃ (f : BandEmbedding Y s) (g : Manifold.Gluing.Band → Manifold.Gluing.Band), f.f = e.f ∘
      Prod.map id g ∧
    ∃ (x' y' : EnhancedSewing.PhasedTangle s) (p q : SurfacePoints h Y),
      Nonempty (ObjectPath (decoratedTangle x) (decoratedTangle x')) ∧
        Nonempty (ObjectPath (decoratedTangle y) (decoratedTangle y')) ∧
      (∀ t, HasProductFrame f.f x' p t) ∧ (∀ t, HasProductFrame f.f y' q t) := by
  obtain ⟨a, b, lt⟩ := exists_pair_lt Manifold.Gluing.Band
  obtain ⟨f, g, m, hg⟩ := exists_subband e lt
  have k := path_span f _ ((midCompact a b).image e.embedding.continuous) (by
    rintro _ ⟨z, rfl⟩; rw [m]
    exact ⟨(z.1, g z.2), Ioo_subset_Icc_self (hg z.2), rfl⟩)
  obtain ⟨x', p, jx, rx⟩ := k x
  obtain ⟨y', q, jy, ry⟩ := k y
  obtain ⟨c, d, ⟨lo, hi⟩, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (rx.and ry)
  obtain ⟨e', u, v, hu⟩ := exists_subband f (lo.trans hi)
  exact ⟨e', g ∘ u, (v.trans (by rw [m]; rfl)), x', y', p, q, jx, jy,
    hasProductFrame_subband f e' u v (fun t => (h (hu t)).1),
    hasProductFrame_subband f e' u v (fun t => (h (hu t)).2)⟩

end Sweep.Sliding

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep.Sliding
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.CylinderMovie
  Skein.EnhancedSewing AnnularWords Sweep OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {s u : PhasedSite h}
  {R : PhasedCategories} {A : CylinderAlgebra h} {i : ℤ}

open Skein.SweepTrace

variable {P : TangleCategories} {F : SweepTrace.Sweep P} {L : PhaseLift P}

lemma near_forward {I J : Type} {C : Morita.IndexedCategory I} {D : Morita.IndexedCategory J}
    {f : I → J} (G : Morita.QuasiFunctor C D f)
    {x y : I} (surj : Surjective ((G.mapCohomology (i := x) (i' := y))))
    {a : C.cohomHom x x} {b : C.cohomHom y y} (n : C.LocallyNilpotentCommutator a b) :
    D.LocallyNilpotentCommutator (G.mapCohomology a) (G.mapCohomology b) := by
  have sem :
      Semiconj G.mapCohomology (fun z => b ⋄ z - z ⋄ a) (fun t => G.mapCohomology b ⋄ t -
          t ⋄ G.mapCohomology a) :=
    fun z => by rw [map_sub,G.mapCohomology_mul,G.mapCohomology_mul]
  intro t
  obtain ⟨z, rfl⟩ := surj t
  obtain ⟨k, hk⟩ := n z
  exact ⟨k, (sem.iterate_right k z).symm.trans (by rw [hk, map_zero])⟩

lemma coeff_reparametrization (F : SweepTrace.Sweep P) {s t : Site}
    (c : CircleFamily s annulusModel) (d : CircleFamily t annulusModel)
    (u : UnaryPlacement s t) (k : Manifold.Gluing.Band → Manifold.Gluing.Band)
    (e : ∀ x y r, u.s.f (c.f (x, y, r)) = d.f (x, y, k r))
    (a : s.obj) {x : annulusModel.X} (g : PathClass x x) :
    Algebra.LaurentSeriesAtInfinity.mapAlg ((P.one u).onEnd a) (F.trace c a g) =
      F.trace d (u.obj a) g := by
  have cd : IsOpenEmbedding d.f := SmoothStructure.LocalDiffeo.isOpenEmbedding d.localDiffeo d.inj
  have ck : Continuous (fun r => ((1 : Circle), (1 : Circle), k r)) :=
    cd.isInducing.continuous_iff.mpr
      ((u.s.embedding.continuous.comp
        (c.localDiffeo.contMDiff.continuous.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).congr
            (fun r => e _ _ _))
  let t : C(Manifold.Gluing.Band, Manifold.Gluing.Band) := ⟨k, ck.snd.snd⟩
  have : ContractibleSpace Manifold.Gluing.Band :=
    (convex_Ioo _ _).contractibleSpace ⟨_, (0 : Manifold.Gluing.Band).prop⟩
  obtain ⟨_, r⟩ := id_nullhomotopic Manifold.Gluing.Band
  let j : C(annulusModel.X, annulusModel.X) := (.prodMap (.id _) t)
  have hj : j.Homotopic (.id _) := .prodMap (.refl _) ((r.comp (.refl t)).trans r.symm)
  rw [F.push u c d j (fun z w => e z w.1 w.2) a g, TorusCollar.transport_homotopic F d hj]
  induction g using Quotient.inductionOn with
  | _ => rfl

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

namespace Lifted

variable (t : LiftsBalancedProducts L F) {M : Models} {b : PhasedPoints .lifted M.torus.cylinder.bd}

include t in
lemma exists_lifted_coeff (x : BandWire (Y := M.torus) b) (i : ℤ) :
    ∃ z, (L.drop (BandSite (Y := M.torus) b)).mapCohomology (i := x) (i' := x) z =
      (F.torusTrace M _ x.tangle i).val ∧ Morita.Homogeneous (Morita.denominatorDegree i) z := by
  let c := torusEmbedding M (BandSite (Y := M.torus) b).site.p
  obtain ⟨m, a⟩ := (F.trace c x.tangle generator).bound
  obtain ⟨n, d⟩ := (F.trace c x.tangle generator.symm).bound
  have v : F.torusTrace M _ x.tangle i ∈ ((L.drop (BandSite (Y := M.torus) b)).onEnd x).range := by
    unfold Sweep.torusTrace
    rw [a.mul_eq d]
    apply Subalgebra.sum_mem
    intro j _
    have h := t c x (fun _ : Unit => generator)
      [([((), true)], j), ([((), false)], i-j)] (by rintro ⟨⟩; simp [exponent])
    simpa [evaluate] using h
  obtain ⟨z, hz⟩ := v
  have hz' :
      (L.drop (BandSite (Y := M.torus) b)).mapCohomology z.val =
        (F.torusTrace M _ x.tangle i).val :=
    congrArg Morita.CohomologyEnd.val hz
  refine ⟨z.val, hz', ?_⟩
  apply (L.drop _).mapCohomology.reflects_degree (L.inj (TorusCollar.hasInterior M) x x)
  rw [hz', Sweep.torusTrace, a.mul_eq d]
  unfold Morita.Homogeneous
  apply Submodule.sum_mem
  intro j _
  have hj :
      Morita.denominatorDegree i = Morita.denominatorDegree j + Morita.denominatorDegree
        (i - j) := by
    ext <;> simp only [Morita.denominatorDegree, Prod.fst_add, Prod.snd_add] <;> ring

  rw [hj]
  exact (F.homogeneous c x.tangle generator j).mul (F.homogeneous c x.tangle generator.symm (i-j))

def bandOperator (i : ℤ) : BandOperator M.torus .lifted L.phased i where
  coefficient x := (exists_lifted_coeff t x i).choose
  graded x := (exists_lifted_coeff t x i).choose_spec.2
  natural x u k h := by
    have z := coeff_reparametrization F (torusEmbedding M _) (torusEmbedding M _) u.underlying k
      (fun z y v => congrFun h ((y, z), v)) x.tangle (x := (1, 0))
    have eq :
        Algebra.LaurentSeriesAtInfinity.mapAlg ((P.one u.underlying).onEnd x.tangle)
          (F.torusTrace M _ x.tangle) =
        F.torusTrace M _ (u.obj x).tangle := by
      unfold Sweep.torusTrace
      rw [map_mul, z, z]
    apply L.inj (TorusCollar.hasInterior M) (u.obj x) (u.obj x)
    rw [L.push_one, (exists_lifted_coeff t x i).choose_spec.1,
        (exists_lifted_coeff t (u.obj x) i).choose_spec.1, ← eq]
    rfl

variable {T : SweepSystem L.phased Cylinder.labelOperations M}

include t in
lemma bandOperator_on_socket (roll : LiftsTorusTrace L F T) (i) {s : PhasedSite .lifted}
    {e : Sweep.TorusCollar M s}
    {x} (a : Slice Cylinder.labelOperations e x) :
    (∀ t, HasProductFrame e.f x a.p t) ∧
    ∃ j : BandFactorization M.torus x, j.f = e.f ∧ j.inducedOperator (bandOperator t i) =
      a.operator T i := by
  rcases a with ⟨p, k, rfl, rfl⟩
  let j : BandFactorization M.torus _ := ⟨_, Cylinder.labelOperations.unit p, k, rfl⟩
  have r :
      gaugePull (BandManifold M.torus) j.f 1 (decoratedTangle
          (k.obj (Cylinder.labelOperations.unit p))).field = productFrame p :=
    j.read.trans (TorusCollar.productMarking_unit _ _)
  refine ⟨fun z y => congrFun r (y, z), j, rfl, ?_⟩
  rw [← TorusCollar.UnitSlice.ofSlice_operator]
  change (L.phased.one k).mapCohomology ((bandOperator (M := M) t i).coefficient
      (Cylinder.labelOperations.unit p)) = (L.phased.one k).mapCohomology (T.mode p i)
  congr 1
  exact L.inj (TorusCollar.hasInterior M) _ _
    (((exists_lifted_coeff t (M := M) (Cylinder.labelOperations.unit p) i).choose_spec.1).trans (roll p i).symm)

include t in
lemma slides (seamCommutationHyp : CommutesAcrossSeam L.phased .lifted) {A : CylinderAlgebra .lifted}
    (H : PhasedComparison L.phased A)
    (roll : LiftsTorusTrace L F T) : SlidingLaw T := by
  intro s e x y a v i
  have : PreconnectedSpace M.torus.X := inferInstanceAs (PreconnectedSpace (Circle × Circle))
  have : CompactSpace M.torus.X := inferInstanceAs (CompactSpace (Circle × Circle))
  obtain ⟨rx, j, hj, hx⟩ := bandOperator_on_socket t roll i a
  obtain ⟨ry, k, hk, hy⟩ := bandOperator_on_socket t roll i v
  rw [← hx, ← hy]
  exact seamCommutationHyp.commutes_interior H _ (s := s) e j k rx ry hj hk

end Lifted

namespace Bare
open Manifold.TorusGluing Manifold.Surface
open scoped _root_.Manifold ContDiff

abbrev model : Manifold.Collars.OrientedManifold 2 where
  toOpenManifold := smoothTorus
  orientation := Manifold.Orientation.torusOrientation
  hausdorff := inferInstanceAs (T2Space (Circle × Circle))
  secondCountable := inferInstanceAs (SecondCountableTopology (Circle × Circle))

local instance : PreconnectedSpace model.X := inferInstanceAs (PreconnectedSpace (Circle × Circle))
local instance : CompactSpace model.X := inferInstanceAs (CompactSpace (Circle × Circle))

private def productChart := (smoothCircle.atlas.prodAssoc smoothCircle.atlas openBand.atlas).symm

def cyclicStrip (b : PhasedPoints .bare model.cylinder.bd) :
    CircleFamily (BandSite (Y := model) b).site annulusModel where
  f := fun (x, y, r) => ((x, y), r)
  localDiffeo := productChart.isLocalDiffeomorph
  inj := productChart.injective

variable (L : PhaseLift P) (F : SweepTrace.Sweep P)

lemma exists_graded_lift (b : PhasedPoints .bare model.cylinder.bd)
    {x : annulusModel.X} (g : PathClass x x) (i : ℤ) (z : BandWire (Y := model) b) :
    ∃ v : (L.phased.C _).cohomHom z z, (L.drop _).mapCohomology v =
      (F.trace (cyclicStrip b) z.tangle g i).val ∧ Morita.Homogeneous (Morita.denominatorDegree i)
      v := by
  obtain ⟨v, hv⟩ := (L.bare _ z z).surjective (F.trace (cyclicStrip b) z.tangle g i).val
  refine ⟨v, hv, (L.drop _).mapCohomology.reflects_degree (L.bare _ z z).injective ?_⟩
  rw [hv]
  exact F.homogeneous ..

def bandOperator {x : annulusModel.X} (g : PathClass x x) (i : ℤ) :
    BandOperator model .bare L.phased i where
  coefficient z := (exists_graded_lift L F _ g i z).choose
  graded z := (exists_graded_lift L F _ g i z).choose_spec.2
  natural z u k h := by
    apply (L.bare _ _ _).injective
    rw [L.push_one, (exists_graded_lift L F _ g i z).choose_spec.1,
      (exists_graded_lift L F _ g i (u.obj z)).choose_spec.1,
      ← coeff_reparametrization F (cyclicStrip _) (cyclicStrip _) u.underlying k
        (fun x y r => congrFun h ((x, y), r)) z.tangle g]
    rfl

lemma bandOperator_on_strip {s : PhasedSite .bare} (c : CircleFamily s.site annulusModel)
    (f : BandEmbedding model s) (k : Manifold.Gluing.Band → Manifold.Gluing.Band)
    (h : ∀ x y t, f.f ((x, y), t) = c.f (x, y, k t))
    {z : EnhancedSewing.PhasedTangle s} {p : SurfacePoints .bare model} (r : ∀ t,
        HasProductFrame f.f z p t)
    {x : annulusModel.X} (g : PathClass x x) (i : ℤ) :
    ∃ j : BandFactorization model z, j.f = f.f ∧
      (L.drop s).mapCohomology (j.inducedOperator (bandOperator L F g i)) =
        (F.trace c z.tangle g i).val := by
  obtain ⟨u, hu, rfl⟩ := unary_exists (s := morphismSite p p) (u := s)
    f (Cylinder.labelOperations.straight p) z (by
      rw [straight_pen]
      exact funext fun ⟨y, t⟩ => r t y)
  let w := Cylinder.labelOperations.straight p
  refine ⟨⟨_, w, u, rfl⟩, hu, ?_⟩
  change (L.drop s).mapCohomology ((L.phased.one u).mapCohomology
      ((exists_graded_lift L F _ g i w).choose)) = _
  rw [L.push_one, (exists_graded_lift L F _ g i w).choose_spec.1,
    ← coeff_reparametrization F (cyclicStrip _) c u.underlying k
      (fun x y t => (congrFun hu ((x, y), t)).trans (h x y t)) w.tangle g]
  rfl

abbrev bareSite (s : Site) : PhasedSite .bare :=
  ⟨s.m, s.p, 1, ⟨fun _ => rfl, fun _ _ _ => continuousWithinAt_const, by simp⟩,
    by simp, Classical.propDecidable _⟩

abbrev liftWire {s : Site} (a : s.obj) : EnhancedSewing.PhasedTangle (bareSite s) :=
  basedTangle _ (unphasedDecoratedTangle _ a)

def MotionNatural : Prop :=
  ∀ {s : Site} {a b a' b' : DecoratedTangle (unphased s)}, ObjectPath a a' → ObjectPath b b' →
    ∀ (c : CircleFamily s annulusModel) {x : annulusModel.X} (g : PathClass x x) (i : ℤ),
      (P.C s).LocallyNilpotentCommutator (F.trace c a'.tangle g i).val
        (F.trace c b'.tangle g i).val →
      (P.C s).LocallyNilpotentCommutator (F.trace c a.tangle g i).val (F.trace c b.tangle g i).val

lemma bare_slides (seamCommutationHyp : CommutesAcrossSeam L.phased .bare) {A : CylinderAlgebra .bare}
    (H : PhasedComparison L.phased A)
    (leg : MotionNatural F) : NearbyCoefficients F := by
  intro s c x g a b i
  obtain ⟨e, k, -, he⟩ := align (Y := model)
    (SmoothStructure.LocalDiffeo.comp productChart.symm.isLocalDiffeomorph c.localDiffeo)
    (c.inj.comp productChart.symm.injective)
  obtain ⟨f, j, hf, y, z, p, q, ⟨ja⟩, ⟨jb⟩, ry, rz⟩ :=
    path_pair (s := bareSite s) e (liftWire a) (liftWire b)
  have v : ∀ x y t, f.f ((x, y), t) = c.f (x, y, (k ∘ j) t) := by
    intros; rw [hf, he]; rfl
  obtain ⟨u, hu, hx⟩ := bandOperator_on_strip L F (s := bareSite s) c f _ v ry g i
  obtain ⟨w, hw, hy⟩ := bandOperator_on_strip L F (s := bareSite s) c f _ v rz g i
  exact leg ja jb c g i (hx ▸ hy ▸ near_forward (L.drop _) (L.bare _ _ _).2
    (seamCommutationHyp.commutes_interior H (bandOperator L F g i) f u w ry rz hu hw))

end Bare
end Sweep.Sliding

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep.Sliding
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.CylinderMovie
  Skein.EnhancedSewing AnnularWords Sweep OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {s u : PhasedSite h}
  {R : PhasedCategories} {A : CylinderAlgebra h} {i : ℤ}

open Skein.SweepTrace Skein.WeightedTangle Skein.SpatialAlgebra

variable {Z : GlobalDiagram .bare} {w : IsLocal Z} {F : SweepTrace.Sweep w.places}

lemma bareWire_smoothFamily {s : TangleCategory.Site} {x y : DecoratedTangle (unphased s)}
    (j : ObjectPath x y) :
    DecoratedTanglePlot (fun p : Topology.Prism.interval => bareWire (s := s)
        (j.curve p.val).tangle) := by
  have i : SmoothChangeOn (vec ℝ) R unitIntervalSet unitIntervalSet id :=
    ⟨fun _ h => h, fun _ _ => (smoothAt_of_global contDiff_id.contMDiff _).smoothGermWithin⟩
  exact (j.smoothFamily.forget.reparam i).family.plot

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

private lemma along {P : Topology.Prism} {s : Color (allSignatures .bare) P}
    (w : IsLocal Z) (x y : ObjectFamily s) (p q : P)
    {a : (actual Z (s.signature p)).cohomHom (x.get p) (x.get p)}
    {b : (actual Z (s.signature p)).cohomHom (y.get p) (y.get p)}
    (n : (actual Z (s.signature q)).LocallyNilpotentCommutator
      ((bareTheory w).move x.pp x.pp p q a) ((bareTheory w).move y.pp y.pp p q b)) :
    (actual Z (s.signature p)).LocallyNilpotentCommutator a b := by
  let u (p : P) : Morita.QuasiFunctor (fiber Z s) (actual Z (s.signature p)) (fun x => x.get p) :=
    fieldGraph (sample Z s p)
  have key (p) {x y} (v : (fiber Z s).cohomHom x y) :
      stepMap p v = (u p).mapCohomology v := (Morita.toQuasiFunctor_cohomology (CategoryTheory.DG.toFun (sample Z s p)) x y v).symm
  have ff (p) : Bijective ((u p).mapCohomology (i := x) (i' := y)) :=
    (congrArg (fun f => Bijective f) (funext (key p (x := x) (y := y)))).mp (stepMap_bij w x y p)
  obtain ⟨a, rfl⟩ := (stepMap_bij w x x p).2 a
  obtain ⟨b, rfl⟩ := (stepMap_bij w y y p).2 b
  rw [bareTheory_move w p q a, bareTheory_move w p q b, key, key] at n
  rw [key, key]
  exact near_forward _ (ff p).2 (Morita.LocalNilpotence.locallyNilpotentCommutator_pullback _
      (ff q).1 n)

lemma motionNatural (air : MotionInvariant F) : Bare.MotionNatural F := by
  intro s a b a' b' j k c x g i n
  rw [← j.start, ← k.start]
  rw [← j.finish, ← k.finish] at n
  let t : Color (allSignatures .bare) Topology.Prism.interval :=
    stageColor (BackgroundPlot.const (unphased s))
  refine along w (s := t) ⟨_, bareWire_smoothFamily j⟩ ⟨_, bareWire_smoothFamily k⟩ 0 1 ?_
  exact Eq.mpr
    (congr (congrArg (fun x y => (actual Z (unphased s)).LocallyNilpotentCommutator x y)
      (air.fixed (bareWire_smoothFamily j) c g 0 1 i)) (air.fixed (bareWire_smoothFamily k) c g 0 1 i)) n

end Sweep.Sliding

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep.Sliding
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.CylinderMovie
  Skein.EnhancedSewing AnnularWords Sweep OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {s u : PhasedSite h}
  {R : PhasedCategories} {A : CylinderAlgebra h} {i : ℤ}

/-! Over a true seam label the `BandOperator` once on the source cuff, once on target. -/

open Skein.SeamGrammar (contractProfile)

lemma readsSeam_of_canonical {σ : Seam s Y} (c : σ.Split) : ReadsSeam c.gluing := by
  intro p z y
  have f :
      LocalDiffeoAt (BandManifold Y) (BandManifold Y) (Prod.map id contractProfile.bandMap)
        (y, 0) :=
    localDiffeoAt_id.prod (contractProfile.bandMap_pos.regular 0)
  rw [← σ.band.inj (σ.narrowBand_zero y)]
  unfold productFrame
  rw [← gaugePull_cancel (g := 1) f.bij.2, Cylinder.pullField_comp f.smoothAt
      (place_here _ _).smoothAt,
    Cylinder.pullField_comp f.smoothAt smoothAt_fst]
  exact (c.closeOperation_read p).uno_field z y

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

lemma near_of_commutes {I : Type} {C : Morita.IndexedCategory I} {x y} {a : C.cohomHom x x}
    {b : C.cohomHom y y}
    (k : ∀ z : C.cohomHom x y, b ⋄ z = z ⋄ a) :
    C.LocallyNilpotentCommutator a b :=
  fun z => ⟨1, sub_eq_zero.mpr (k z)⟩

lemma BandOperator.near_outer [PreconnectedSpace Y.X]
    (r : BandOperator Y h R i) (H : PhasedComparison R A)
    (p q : SurfacePoints h Y) (x y : EnhancedSewing.PhasedTangle (morphismSite p q))
      (m n : EnhancedSewing.PhasedTangle u) :
    (R.C (morphismSite p q) ⊠ R.C u).LocallyNilpotentCommutator
      (i := (x, m)) (j := (y, n))
      (Morita.crossProduct (r.coefficient x) ((R.C u).one m))
      (Morita.crossProduct (r.coefficient y) ((R.C u).one n)) :=
  Morita.TensorFractions.locallyNilpotent_crossProduct
    (near_of_commutes (r.comm H p q))
    (near_of_commutes (fun _ => by rw [Morita.id_cohomComp, Morita.cohomComp_id]))
    ⟨-i, by
      rw [show Morita.CentralFractions.antidiagonal (-i) =
          Morita.denominatorDegree
          i by simp [Morita.CentralFractions.antidiagonal, Morita.denominatorDegree]]
      exact r.graded _⟩
    Morita.TensorFractions.pure_one

variable {K : BallOperations} {S : FilmEvaluation K R}

lemma cross [PreconnectedSpace Y.X]
    (H : PhasedComparison R A) (r : BandOperator Y h R i)
    {σ : Seam s Y} (j : σ.Balance Cylinder.labelOperations S)
    (ex : Seam.ExcisionLaw j) (p q : SurfacePoints h Y)
    (z : EnhancedSewing.PhasedTangle (cutChamber j.toSplit p)) (w : EnhancedSewing.PhasedTangle
        (cutChamber j.toSplit q)) :
    (R.C s).LocallyNilpotentCommutator
      ((R.one (j.close p)).mapCohomology ((cutCollar p j.toJoin true).boundaryOperator r z))
      ((R.one (j.close q)).mapCohomology ((cutCollar q j.toJoin false).boundaryOperator r w)) := by
  refine Morita.LocalNilpotence.locallyNilpotentDifference_mate_even (j.square p q) (ex.excise p q)
    (d := Morita.denominatorDegree i) (show Even (2*i) from ⟨i, two_mul i⟩)
    (fun v => Morita.crossProduct (r.coefficient v.1) ((R.C _).one v.2))
    ?_ (BoundaryCollar.graded ..) (BoundaryCollar.graded ..) (fun x y => r.near_outer H p q x.1 y.1 x.2 y.2) ?_ ?_
  · intro v
    simpa only [add_zero] using
      (r.graded v.1).crossProduct ((R.C _).one_degree v.2)
  · rintro ⟨x, m⟩
    have a := (source p j.toJoin H r q x m).trans
      (H.freezeL (j.source p q) (r.coefficient x) m).symm
    exact (congrArg _ a).mp (near_of_commutes (BoundaryCollar.comm _ H r))
  · rintro ⟨x, m⟩
    have a := (target p j.toJoin H r q x m).trans
      (H.freezeL (j.target p q) (r.coefficient x) m).symm
    exact (congrArg (fun v => (R.C _).LocallyNilpotentCommutator v _) a).mp
      (near_of_commutes (BoundaryCollar.comm _ H r))

def SeamRestricts (J : Joining Cylinder.labelOperations S) : Prop :=
  ∀ {h : PhaseMode} {s : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2} (σ : Seam s Y),
    ReadsSeam (J.atSeam σ).toJoin

lemma commutesAcrossSeam (H : PhasedComparison R A)
    {J : Joining Cylinder.labelOperations S} (t : SeamRestricts J) (ex : ExactCuts J) :
    CommutesAcrossSeam R h := by
  intro s Y _ i r σ x y p q n m rx ry g en em
  let j := J.atSeam σ
  obtain ⟨z, rfl⟩ := close_reach p j.toJoin (t σ) x rx
  obtain ⟨w, rfl⟩ := close_reach q j.toJoin (t σ) y ry
  rw [← closing p j.toJoin H r true z n g en, ← closing q j.toJoin H r false w m g em]
  exact cross H r j (ex σ) p q z w

end Sweep.Sliding

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Sweep
open Skein.EnhancedSewing

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions
attribute [local irreducible] Excision.Chamber.chamberExtension

namespace Sliding

theorem seamRestriction : SeamRestricts Excision.seamBalance := by
  intro h s Y σ
  exact readsSeam_of_canonical σ.canonical

theorem seamCommutation (h : PhaseMode) : CommutesAcrossSeam Excision.phaseLift.phased h :=
  commutesAcrossSeam (J := Excision.seamBalance) (Excision.Chamber.reflection.cylinderRealization h)
    seamRestriction Excision.exact_seamCuts

theorem sliding : Skein.SweepTrace.NearbyCoefficients bareSweep ∧ ∀ M, SlidingLaw (cyclicSweep M) :=
  ⟨ Bare.bare_slides (L := Excision.phaseLift) (F := bareSweep) (seamCommutation .bare)
      (Excision.Chamber.reflection.cylinderRealization .bare)
      (motionNatural (w := Excision.Chamber.chamberPair.isLocal .bare) sweepData.motionInvariant),
    fun M => Lifted.slides (L := Excision.phaseLift) (F := bareSweep) (T := cyclicSweep M)
      (sweepData.lifts_products Excision.Phase.orbitAndCompression) (seamCommutation .lifted)
      (Excision.Chamber.reflection.cylinderRealization .lifted) (agreesOnTorus M) ⟩

theorem bare_slides : Skein.SweepTrace.NearbyCoefficients bareSweep :=
  sliding.1

end Sliding

theorem sweep_slides : ∀ M, SlidingLaw (cyclicSweep M) :=
  Sliding.sliding.2

end Sweep

end

end OAI.Geometry.ExoticSphere
