import OAI.Geometry.ExoticSphere.Sweep.BandInsertion
import OAI.Geometry.Skein.EnhancedSewing.Excision

/-!
Identify the two faces of a cut along a clopen boundary component and construct the collar
embeddings used for insertion.
-/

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

/-! Cuff geometry at a clopen boundary summand. -/
local instance t1Space (U : OpenManifold 2) : T1Space U.X := U.atlas.I.t1Space U.X

section
variable {U V W : OpenManifold 2}

structure Face (p : PhasedPoints h U) (q : PhasedPoints h V) where
  f : U.X → V.X
  emb : IsClosedEmbedding f
  here x : LocalDiffeoAt U V f x
  read : gaugePull U f 1 (boundaryOfBeads q).field = (boundaryOfBeads p).field

namespace Face

def comp {p : PhasedPoints h U} {q : PhasedPoints h V} {r : PhasedPoints h W}
    (l : Face p q) (k : Face q r) : Face p r where
  f := k.f ∘ l.f
  emb := k.emb.comp l.emb
  here := SmoothStructure.LocalDiffeo.comp l.here k.here
  read := by
    rw [← l.read, ← k.read]
    exact funext fun x => (Cylinder.pullField_comp (l.here x).smoothAt (k.here _).smoothAt _).symm

def inl (p : PhasedPoints h U) (q : PhasedPoints h V) :
    Face p (Cylinder.ends.disjointUnion p q) where
  f := Sum.inl
  emb := .inl
  here := U.atlas.localDiffeo_inl V.atlas
  read := by
    exact (Cylinder.ends_disjointUnion p q).symm ▸ Cylinder.disjointUnion_inl _ _

def inr (p : PhasedPoints h U) (q : PhasedPoints h V) :
    Face q (Cylinder.ends.disjointUnion p q) where
  f := Sum.inr
  emb := .inr
  here := U.atlas.localDiffeo_inr V.atlas
  read := (Cylinder.ends_disjointUnion p q).symm ▸ Cylinder.disjointUnion_inr _ _

lemma edge_iff {M : Manifold.Collars.CollaredPiece 2} {b : PhasedPoints h M.bd}
    {p : PhasedPoints h U}
    (l : Face p b)
    (a : Field (Inner M)) {T : OpenManifold 1} (v : T.X → OpenUnit)
    (r : T.atlas.LocalDiffeo openUnitInterval.atlas v) (z : U.X × T.X) :
    MatchesBoundary M (boundaryOfBeads b).field a (Prod.map l.f v z) ↔
    gaugePull (U.prod T) (M.body.innerCollar ∘ Prod.map l.f v) 1 a z =
      gaugePull (U.prod T) Prod.fst 1 (boundaryOfBeads p).field z := by
  have k : LocalDiffeoAt (U.prod T) (CollarDomain M) (Prod.map l.f v) z := (l.here _).prod (r _)
  rw [MatchesBoundary, ← gaugePull_cancel (g := 1) k.bij.2, Cylinder.pullField_comp k.smoothAt
      (strip_here M _).smoothAt,
    Cylinder.pullField_comp k.smoothAt smoothAt_fst, ← l.read, Cylinder.pullField_comp smoothAt_fst (l.here _).smoothAt]
  rfl

end Face
end

lemma arc_reg : openBand.atlas.LocalDiffeo openUnitInterval.atlas (collarTime true) := by
  have e : Subtype.val ∘ collarTime true =
      (Manifold.Collars.IncreasingDiffeo.affine (1/4) (1/4) (by norm_num)) ∘ Subtype.val := by
    funext z; change (1+z.val)/4 = (1/4)*z.val + 1/4; ring
  intro x
  exact SmoothStructure.cancel_left (localDiffeo_val 0 1 _) Subtype.val_injective
    (e.symm ▸ SmoothStructure.LocalDiffeo.comp (localDiffeo_val (-1) 1) (Manifold.Collars.IncreasingDiffeo.positive _).regular x)

lemma arc_strict : StrictMono (collarTime true) := by
  intro a b (h : a.val < b.val)
  change (1+a.val)/4 < (1+b.val)/4
  linarith

lemma to_arc (t : OpenUnit) (h : t < halfDepth) : ∃ z, collarTime true z = t := by
  change t.val < 1/2 at h
  exact ⟨⟨4*t.val-1, by constructor <;> linarith [t.prop.1]⟩,
    Subtype.ext (by change (1+(4*t.val-1))/4 = t.val; ring)⟩

lemma arc_low (d : OpenUnit) : ∃ z, collarTime true z < d := by
  obtain ⟨t, h⟩ := exists_lt (min halfDepth d)
  obtain ⟨z, rfl⟩ := to_arc t (lt_min_iff.mp h).1
  exact ⟨z, (lt_min_iff.mp h).2⟩

def Face.boundaryCollar {p : SurfacePoints h Y} (l : Face p s.ends) : BoundaryCollar Y s where
  f := s.piece.body.innerCollar ∘ Prod.map l.f (collarTime true)
  reg := SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod l.here arc_reg) s.piece.body.innerCollar_local
  inj := s.piece.innerCollar_embedding.injective.comp (l.emb.injective.prodMap arc_strict.injective)
  closed := by
    let d := collarTime true 0
    have small : d < halfDepth := by change (1+(0:ℝ))/4 < 1/2; norm_num
    have k : IsClosed ({x | s.piece.interiorDepth x ≤ d.val} \
        (s.piece.body.innerCollar '' (Prod.fst ⁻¹' (range l.f)ᶜ))) :=
      (isClosed_le s.piece.interiorDepth_continuous continuous_const).sdiff
        (s.piece.innerCollar_embedding.isOpenMap _ (l.emb.isClosed_range.isOpen_compl.preimage continuous_fst))
    convert k using 1
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, ht, rfl⟩
      exact ⟨(s.piece.interiorDepth_innerCollar _ _).trans_le (arc_strict.monotone ht),
        fun ⟨a, h, e⟩ => h (s.piece.innerCollar_embedding.injective e ▸ mem_range_self y)⟩
    · rintro ⟨(h : s.piece.interiorDepth x ≤ d.val), n⟩
      obtain ⟨y, t, rfl⟩ := s.piece.interiorDepth_low (h.trans_lt d.prop.2)
      obtain ⟨y, rfl⟩ := show y ∈ range l.f from by_contradiction fun a => n ⟨(y, t), a, rfl⟩
      have low : t ≤ d := (s.piece.interiorDepth_innerCollar _ _).symm.trans_le h
      obtain ⟨z, rfl⟩ := to_arc t (low.trans_lt small)
      exact ⟨(y, z), arc_strict.le_iff_le.mp low, rfl⟩
  p := p
  low x := by
    obtain ⟨d, r⟩ := (decoratedTangle x).collar
    obtain ⟨t, m⟩ := arc_low d
    exact ⟨t, fun t' lt y =>
      (l.edge_iff _ _ arc_reg (y, t')).mp (r _ ((arc_strict lt).trans m))⟩

abbrev morphismSite (p q : SurfacePoints h Y) := Cylinder.labelOperations.atQ p q

lemma BandOperator.comm [PreconnectedSpace Y.X] (r : BandOperator Y h R i)
    (H : PhasedComparison R A)
    (p q : SurfacePoints h Y) {x y : EnhancedSewing.PhasedTangle (morphismSite p q)}
    (f : (R.C (morphismSite p q)).cohomHom x y) :
    r.coefficient y ⋄ f = f ⋄ r.coefficient x := by
  let c : BoundaryCollar Y (morphismSite p q) := Face.boundaryCollar (Face.inl p q)
  have e (x) : c.boundaryOperator r x = r.coefficient x := by
    obtain ⟨⟨_, z, k, rfl⟩, b, g, hg, -⟩ := c.nearBoundary_bounded x 0
    exact (c.boundaryOperator_eq H r _ b).trans
      (r.natural z k (ClosedBand.innerLeft ∘ collarTime true ∘ g)
        (funext fun a => (congrFun hg a).trans (Cylinder.cylinder_rise_inl ..)))
  rw [← e, ← e]
  exact c.comm H r f

lemma small_from_deep {s : PhasedSite h} {a : Field (Inner s.piece)}
    (collar : ∀ᶠ x in nearBoundary s.piece, MatchesBoundary s.piece (boundaryOfBeads s.ends).field a
        x)
    (deep : ∀ d : OpenUnit, ∀ᶠ z in cocompact s.piece.inside.X,
      d.val ≤ s.piece.interiorDepth z → a z = 0) :
    ∀ᶠ z in atInfinity s.piece, a z = 0 := by
  obtain ⟨d, hd⟩ := collar
  obtain ⟨K, hk, k⟩ := mem_cocompact.mp (boundaryOfBeads s.ends).trivialAtInfinity
  have bd : IsCompact (Icc (0 : Half) (toHalf d)) := by
    apply IsInducing.subtypeVal.isCompact_iff.mpr
    convert (isCompact_Icc (a := 0) (b := d.val)) using 1
    ext t
    constructor
    · rintro ⟨w, h, rfl⟩; exact h
    · exact fun h => ⟨⟨_, h.1, h.2.trans_lt d.prop.2⟩, h, rfl⟩
  filter_upwards [(deep d).filter_mono (atInfinity_le s.piece), show ∀ᶠ z in atInfinity s.piece,
      s.piece.interiorInclusion z ∉ s.piece.body.collar.map '' (K ×ˢ Icc 0 (toHalf d)) from
      tendsto_comap.eventually (((hk.prod bd).image s.piece.body.collar.emb.continuous).compl_mem_cocompact)]
    with z hi hz
  rcases lt_or_ge (s.piece.interiorDepth z) d.val with low|high
  · obtain ⟨y, t, rfl⟩ := s.piece.interiorDepth_low (low.trans d.prop.2)
    rw [Manifold.Collars.CollaredPiece.interiorDepth_innerCollar] at low
    have m : y ∉ K := fun i =>
      hz ⟨(y, toHalf t), ⟨i, t.prop.1.le, low.le⟩, (s.piece.interiorInclusion_innerCollar _ _).symm⟩
    apply (gaugePull_cancel (c := 0) (g := 1) (strip_here s.piece (y, t)).bij.2).mp
    rw [hd (y, t) low]
    exact (gaugePull_mono (c := 0) (k m).2).trans (by rw [gaugePull_zero, gaugePull_zero])
  exact hi high

lemma act_deep (x : EnhancedSewing.PhasedTangle s) (d : OpenUnit) :
    ∀ᶠ z in cocompact s.piece.inside.X,
      d.val ≤ s.piece.interiorDepth z → (decoratedTangle x).field z = 0 := by
  obtain ⟨K, hk, k⟩ := (eventually_atInfinity _ _).mp (decoratedTangle x).trivialAtInfinity
  exact mem_of_superset (s.piece.compact_deep hk d.prop.1).compl_mem_cocompact
    fun z hz deep => k z (fun a => hz ⟨a, deep⟩)

variable {σ : Seam s Y}

abbrev CutSite (c : σ.Split) : Manifold.Collars.CollaredPiece 2 := ⟨_, c.body⟩

lemma high_join (c : σ.Split) (z : (CutSite c).inside.X)
    (d : OpenUnit) (deep : d.val ≤ (CutSite c).interiorDepth z) :
    d.val ≤ s.piece.interiorDepth (c.join.f z) := by
  by_contra! low
  obtain ⟨y, t, e⟩ := s.piece.interiorDepth_low (low.trans d.prop.2)
  rw [← e, Manifold.Collars.CollaredPiece.interiorDepth_innerCollar] at low
  obtain rfl := c.join.inj ((c.outside y t).trans e)
  exact low.not_ge (deep.trans_eq ((CutSite c).interiorDepth_innerCollar _ _))

lemma away_join (c : σ.Split) (z : (CutSite c).inside.X) (d : OpenUnit)
    (deep : d.val ≤ (CutSite c).interiorDepth z) :
    c.join.f z ∉ σ.band.f '' {a | |a.2.val| < d.val} := by
  rintro ⟨⟨y,t⟩,(l : |t.val| < d.val),e⟩
  rcases lt_trichotomy 0 t.val with pos|eq|neg
  · let u : OpenUnit := ⟨_, pos, t.prop.2⟩
    obtain rfl := c.join.inj ((c.enter y u).trans e)
    exact ((CutSite c).interiorDepth_innerCollar _ _).trans_lt (abs_lt.mp l).2 |>.not_ge deep
  · obtain rfl : t = 0 := Subtype.ext eq.symm
    exact c.complement.subset (mem_range_self z) ⟨y, e⟩
  · let u : OpenUnit := ⟨_, neg_pos.mpr neg, neg_lt.mp t.prop.1⟩
    obtain rfl := c.join.inj ((c.leave y u).trans
      ((show σ.band.f (y, ⟨-u.val, neg_lt_neg u.prop.2, (neg_lt_zero.mpr u.prop.1).trans zero_lt_one⟩) = σ.band.f (y, t) from
        congrArg σ.band.f (Prod.ext rfl (Subtype.ext (neg_neg t.val)))).trans e))
    exact ((CutSite c).interiorDepth_innerCollar _ _).trans_lt (neg_lt.mp (abs_lt.mp l).1) |>.not_ge
      deep

lemma deep_join (c : σ.Split) (x : EnhancedSewing.PhasedTangle s) (d : OpenUnit) :
    ∀ᶠ z in cocompact (CutSite c).inside.X,
      d.val ≤ (CutSite c).interiorDepth z →
        gaugePull (Inner (CutSite c)) c.join.f 1 (decoratedTangle x).field z = 0 := by
  let U := σ.band.f '' {a | |a.2.val| < d.val}
  have ho : IsOpen U := σ.band.embedding.isOpenMap _
    (isOpen_lt (continuous_subtype_val.comp continuous_snd).abs continuous_const)
  obtain ⟨K, hk, k⟩ := mem_cocompact.mp (act_deep x d)
  have cp : IsCompact (c.join.f ⁻¹' (K ∩ Uᶜ)) := by
    apply c.join.embedding.isInducing.isCompact_iff.mpr
    rw [image_preimage_eq_of_subset]
    · exact hk.inter_right ho.isClosed_compl
    · rw [c.complement]
      rintro _ h ⟨y, rfl⟩
      exact h.2 ⟨_,show |(0:ℝ)| < d.val from (abs_zero.trans_lt d.prop.1),rfl⟩
  filter_upwards [cp.compl_mem_cocompact] with z hz deep
  have w : c.join.f z ∉ K := fun m => hz ⟨m, away_join c z d deep⟩
  exact (gaugePull_mono (c := 0) (k w (high_join c z d deep))).trans (by rw [gaugePull_zero];rfl)

abbrev cutChamber (c : σ.Split) (p : SurfacePoints h Y) := c.cutSite Cylinder.labelOperations p p

variable (c : σ.Split) (p : SurfacePoints h Y)

def east : Face p (cutChamber c p).ends :=
  (Face.inl p p).comp (Face.inl _ _)

def west : Face p (cutChamber c p).ends :=
  (Face.inr p p).comp (Face.inl _ _)

def rear : Face s.ends (cutChamber c p).ends := Face.inr _ _

abbrev faceCollar {U : OpenManifold 2} {b : PhasedPoints h U}
    (l : Face b (cutChamber c p).ends) :=
  c.join.f ∘ (CutSite c).body.innerCollar ∘ Prod.map l.f id

abbrev pullbackFrame (x : EnhancedSewing.PhasedTangle s) : Field (Inner (CutSite c)) :=
  gaugePull _ c.join.f 1 (decoratedTangle x).field

lemma faceCollar_frame {U : OpenManifold 2} {b : PhasedPoints h U}
    (l : Face b (cutChamber c p).ends)
    (x : EnhancedSewing.PhasedTangle s) (z : U.X × OpenUnit) :
    MatchesBoundary (CutSite c) (boundaryOfBeads (cutChamber c p).ends).field (pullbackFrame c x)
      (l.f z.1, z.2) ↔
    gaugePull (U.prod openUnitInterval) (faceCollar c p l) 1 (decoratedTangle x).field z =
      gaugePull (U.prod openUnitInterval) Prod.fst 1 (boundaryOfBeads b).field z := by
  have k : LocalDiffeoAt (U.prod openUnitInterval) (Inner (CutSite c))
      ((CutSite c).body.innerCollar ∘ Prod.map l.f id) z :=
    SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod l.here openUnitInterval.atlas.id_local)
      (CutSite c).body.innerCollar_local z
  exact (l.edge_iff _ _ openUnitInterval.atlas.id_local z).trans
    (iff_of_eq (congrArg (fun x => x = _) (Cylinder.pullField_comp k.smoothAt (place_here c.join _).smoothAt _)))

def right (t : OpenUnit) : Manifold.Gluing.Band :=
  ⟨t.val, (neg_one_lt_zero.trans t.prop.1), t.prop.2⟩

def left (t : OpenUnit) : Manifold.Gluing.Band :=
  ⟨-t.val, neg_lt_neg t.prop.2, (neg_lt_zero.mpr t.prop.1).trans zero_lt_one⟩

lemma faceCollar_east : faceCollar c p (east c p) = σ.band.f ∘ Prod.map id right :=
  funext fun z => c.enter z.1 z.2

lemma faceCollar_west : faceCollar c p (west c p) = σ.band.f ∘ Prod.map id left :=
  funext fun z => c.leave z.1 z.2

lemma product_frame_at_cut (l : Face p (cutChamber c p).ends) (v : OpenUnit → Manifold.Gluing.Band)
    (f : faceCollar c p l = σ.band.f ∘ Prod.map id v)
    (x : EnhancedSewing.PhasedTangle s) (y : Y.X) (t : OpenUnit) (r : HasProductFrame σ.band.f x p
        (v t)) :
    MatchesBoundary (CutSite c) (boundaryOfBeads (cutChamber c p).ends).field (pullbackFrame c x)
      (l.f y, t) := by
  have k :
      LocalDiffeoAt (Y.toOpenManifold.prod openUnitInterval) (Inner s.piece) (faceCollar c p l)
        (y, t) :=
    SmoothStructure.LocalDiffeo.comp
      (SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.prod l.here openUnitInterval.atlas.id_local)
        (CutSite c).body.innerCollar_local)
      c.join.preservesOrientation.regular _
  have m :
      LocalDiffeoAt (Y.toOpenManifold.prod openUnitInterval) (BandManifold Y) (Prod.map id v)
        (y, t) :=
    SmoothStructure.cancel_left (σ.band.preservesOrientation.regular _) σ.band.inj (f ▸ k)
  apply (faceCollar_frame c p l x (y, t)).mpr
  rw [f, ← Cylinder.pullField_comp m.smoothAt (place_here σ.band _).smoothAt]
  exact (gaugePull_mono (r y)).trans (Cylinder.pullField_comp m.smoothAt smoothAt_fst
      (boundaryOfBeads p).field)

lemma restrict_wire (x : EnhancedSewing.PhasedTangle s) (r : ∀ t, HasProductFrame σ.band.f x p t) :
    ∃ z : EnhancedSewing.PhasedTangle (cutChamber c p), (decoratedTangle z).field =
      pullbackFrame c x := by
  have collar : ∀ᶠ t in nearBoundary (CutSite c),
      MatchesBoundary (CutSite c) (boundaryOfBeads (cutChamber c p).ends).field (pullbackFrame c x) t := by
    obtain ⟨d, hd⟩ := (decoratedTangle x).collar
    refine ⟨d, ?_⟩
    rintro ⟨((y|y)|y),t⟩ low
    · exact product_frame_at_cut c p _ _ (faceCollar_east c p) x y t (r _)
    · exact product_frame_at_cut c p _ _ (faceCollar_west c p) x y t (r _)
    · apply (faceCollar_frame c p (rear c p) x (y, t)).mpr
      rw [show faceCollar c p (rear c p) = s.piece.body.innerCollar from funext
          fun z => c.outside ..]
      exact hd _ low
  refine ⟨basedTangle _ (@realize _ _ (site (cutChamber c p)) _ ?_
    (small_from_deep (s := cutChamber c p) collar (deep_join c x)) collar), rfl⟩
  intro y
  have f := place_here c.join y
  exact ((decoratedTangle x).compatible _).pull f.smoothAt (.of_forall fun _ => trivial)
    GaugeAt.refl
    (fun hy => (((decoratedTangle x).compatible _).regularFrame.surjective hy).comp f.bij.2)

variable (j : σ.Join Cylinder.labelOperations)

def ReadsSeam : Prop :=
  ∀ p z, HasProductFrame σ.band.f ((j.close p).obj z) p 0

lemma close_reach (t : ReadsSeam j) (x : EnhancedSewing.PhasedTangle s)
    (r : ∀ t, HasProductFrame σ.band.f x p t) :
    ∃ z, (j.close p).obj z = x := by
  obtain ⟨z, hz⟩ := restrict_wire j.toSplit p x r
  refine ⟨z, (basedTangleEquiv _).injective (DecoratedTangle.ext (funext fun y => ?_))⟩
  change (decoratedTangle ((j.close p).obj z)).field y = (decoratedTangle x).field y
  by_cases m : y ∈ range j.join.f
  · obtain ⟨y, rfl⟩ := m
    apply (gaugePull_cancel (g := 1) (place_here j.join y).bij.2).mp
    refine congrFun (Eq.trans ?_ hz) y
    rw [← j.map p]
    exact (phasedUnary (j.close p)).pull_insert (fun _ => decoratedTangle z) ()
  · rw [j.complement, notMem_compl_iff] at m
    obtain ⟨y, rfl⟩ := m
    exact (gaugePull_cancel (g := 1) (place_here σ.band (y, 0)).bij.2).mp
      ((t p z y).trans (r 0 y).symm)

def cutFace (d : Bool) : Face p (cutChamber c p).ends :=
  if d then east c p else west c p

abbrev cutCollar (d : Bool) := Face.boundaryCollar (cutFace j.toSplit p d)

lemma loop_around (d : Bool) :
    ∃ v, (j.close p).embedding.f ∘ (cutCollar p j d).f = σ.band.f ∘ Prod.map id v := by
  rw [j.map]
  cases d
  · exact ⟨left ∘ collarTime true, funext fun z => j.leave ..⟩
  · exact ⟨right ∘ collarTime true, funext fun z => j.enter ..⟩

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology

lemma closing [PreconnectedSpace Y.X]
    (H : PhasedComparison R A) (r : BandOperator Y h R i) (d : Bool)
    (z : EnhancedSewing.PhasedTangle (cutChamber j.toSplit p)) (m : BandFactorization Y
        ((j.close p).obj z))
    (v : Manifold.Gluing.Band → Manifold.Gluing.Band) (e : σ.band.f = m.f ∘ Prod.map id v) :
    (R.one (j.close p)).mapCohomology ((cutCollar p j d).boundaryOperator r z) =
      m.inducedOperator r := by
  obtain ⟨k, hk, g, kg, -⟩ := (cutCollar p j d).nearBoundary_bounded z 0
  obtain ⟨f, ef⟩ := loop_around p j d
  rw [(cutCollar p j d).boundaryOperator_eq H r k hk, ← k.inducedOperator_push H]
  apply BandFactorization.nested H r _ m (v ∘ f ∘ g)
  change (j.close p).embedding.f ∘ k.f = _
  rw [kg, ← comp_assoc, ef, e]
  rfl

lemma source [PreconnectedSpace Y.X]
    (H : PhasedComparison R A) (r : BandOperator Y h R i) (q : SurfacePoints h Y)
    (x : EnhancedSewing.PhasedTangle (morphismSite p q)) (y : EnhancedSewing.PhasedTangle
        (j.cutSite Cylinder.labelOperations q p)) :
    (cutCollar p j true).boundaryOperator r ((j.source p q).obj x y) =
      (R.one ((j.source p q).slotL y)).mapCohomology (r.coefficient x) :=
  (cutCollar p j true).boundaryOperator_eq H r
    ⟨_, x, (j.source p q).slotL y, rfl⟩ ⟨id, (j.source_attaches p q).1, 0, by simp⟩

lemma target [PreconnectedSpace Y.X]
    (H : PhasedComparison R A) (r : BandOperator Y h R i) (q : SurfacePoints h Y)
    (x : EnhancedSewing.PhasedTangle (morphismSite p q)) (y : EnhancedSewing.PhasedTangle
        (j.cutSite Cylinder.labelOperations q p)) :
    (cutCollar q j false).boundaryOperator r ((j.target p q).obj x y) =
      (R.one ((j.target p q).slotL y)).mapCohomology (r.coefficient x) := by
  refine (cutCollar q j false).boundaryOperator_eq H r
    ⟨_, x, (j.target p q).slotL y, rfl⟩
    ⟨reverseBand, (j.target_attaches p q).1.trans ?_, 0, fun t _ => ⟨_, TorusCollar.reflectBand_reflectBand t⟩⟩
  rfl

end Sweep.Sliding

end

end OAI.Geometry.ExoticSphere
