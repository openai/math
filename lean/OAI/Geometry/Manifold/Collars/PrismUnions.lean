import OAI.Geometry.Manifold.Collars.DisjointUnions
import OAI.Geometry.Manifold.Collars.PrismFlow
import OAI.Geometry.Skein.EnhancedSewing.PageCharts

/-!
Compatible prism charts on a disjoint union glue along the full collars and descend to the pages.
-/

/-! The union is also on pages, with literal full collar identification. -/

namespace OAI.Geometry.Manifold.Collars.Prism

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing TangentOrientation Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

namespace DisjointUnion

variable {I : Type} {n : ℕ}
variable {V : I → CompactPiece (n+1)} {W : CompactPiece (n+1)}
  {N : I → CompactPiece n} {M : CompactPiece n}

abbrev Family (V : I → CompactPiece (n+1)) (N : I → CompactPiece n) :=
  (i : I) → Cut (V i) (N i)

variable (w : CollaredDecomposition (fun i => (V i).toCollaredPiece) W.toCollaredPiece)
  (m : CollaredDecomposition (fun i => (N i).toCollaredPiece) M.toCollaredPiece)
  (s : Family V N)

lemma cutFace_embedding {M : CompactPiece n} (c : Cut W M) (e) :
    Topology.IsClosedEmbedding (cutFace c e) := by
  cases e
  · exact c.pushout.closed_right
  exact c.pushout.closed_left

def faceMap (e : End) : M.X → W.bd.X :=
  m.whole.glue (fun i => w.boundaryMap i ∘ cutFace (s i) e)

lemma face_point (e i x) :
    faceMap w m s e (m.point i x) = w.boundaryMap i (cutFace (s i) e x) :=
  m.whole.desc_put (fun j => w.boundaryMap j ∘ cutFace (s j) e) i x

lemma face_embedding (e) : Topology.IsClosedEmbedding (faceMap w m s e) := by
  have c : Continuous (faceMap w m s e) :=
    m.whole_open.desc_continuous (fun i => (w.edge_open i).continuous.comp
      (cutFace_embedding (s i) e).continuous)
  exact c.isClosedEmbedding
    (m.whole.injective w.edge (fun i => (cutFace_embedding (s i) e).injective)
      (face_point w m s e))

lemma foot (e i y) :
    faceMap w m s e (M.body.collar.boundary (m.boundaryMap i y)) =
      w.boundaryMap i (cutFace (s i) e ((N i).body.collar.boundary y)) :=
  (congrArg (faceMap w m s e) (m.boundaryMap_comm i y)).trans (face_point ..)

lemma bottom_eq_top_iff (x z : M.X) :
    faceMap w m s .bottom x = faceMap w m s .top z ↔
      ∃ y, M.body.collar.boundary y = x ∧ M.body.collar.boundary y = z := by
  constructor
  · obtain ⟨i, x, rfl⟩ := m.whole.cover x
    obtain ⟨j, z, rfl⟩ := m.whole.cover z
    intro h
    have k := ((face_point w m s .bottom i x).symm.trans h).trans (face_point ..)
    obtain rfl := w.edge.tag k
    obtain ⟨y, rfl, rfl⟩ := ((s i).pushout.eq_iff _ _).mp (w.edge.inj i k)
    exact ⟨m.boundaryMap i y, m.boundaryMap_comm i y, m.boundaryMap_comm i y⟩
  rintro ⟨y, rfl, rfl⟩
  obtain ⟨i, y, rfl⟩ := m.edge.cover y
  exact (foot w m s .bottom i y).trans
    ((congrArg (w.boundaryMap i) (((s i).pushout.eq_iff _ _).mpr ⟨y, rfl, rfl⟩)).trans
      (foot w m s .top i y).symm)

def slit : CollarGluing M.body.collar M.body.collar W.bd.X where
  i := faceMap w m s .bottom
  j := faceMap w m s .top
  pushout := {
    closed_left := DisjointUnion.face_embedding w m s .bottom
    closed_right := DisjointUnion.face_embedding w m s .top
    eq_iff := bottom_eq_top_iff w m s
    onto := by
      intro z
      obtain ⟨i, x, rfl⟩ := w.edge.cover z
      rcases (s i).pushout.onto x with ⟨x,rfl⟩|⟨x,rfl⟩
      · exact Or.inl ⟨_, face_point w m s .bottom i x⟩
      exact Or.inr ⟨_, face_point w m s .top i x⟩
  }

lemma slit_run (i y u) :
    (slit w m s).tube (m.boundaryMap i y, u) = w.boundaryMap i ((s i).tube (y, u)) := by
  rcases Band.pos_or_neg u with ⟨d,rfl⟩|⟨d,rfl⟩
  · rw [(slit w m s).tube_pos, (s i).toCollarGluing.tube_pos]
    exact (congrArg (slit w m s).j (m.collar i y d).symm).trans
      (face_point w m s .top i _)
  rw [(slit w m s).tube_neg, (s i).toCollarGluing.tube_neg]
  exact (congrArg (slit w m s).i (m.collar i y d).symm).trans
    (face_point w m s .bottom i _)

lemma run_localDiffeo :
    (M.bd.atlas.prod bandAtlas).LocalDiffeo W.bd.atlas (slit w m s).tube := by
  let t := m.edge.pair (↥Band)
  refine t.localDiffeo (C := fun i => (N i).bd.prod openBand)
    (M := M.bd.prod openBand) (N := W.bd)
    (fun i => SmoothStructure.LocalDiffeo.prod (m.localDiffeo i) bandAtlas.id_local) ?_
  intro i
  rw [show (slit w m s).tube ∘ t.inclusion i = w.boundaryMap i ∘ (s i).tube from
    funext fun p => slit_run w m s i p.1 p.2]
  exact SmoothStructure.LocalDiffeo.comp (s i).smoothCut.tube_local (w.localDiffeo i)

def faceInner (e : End) : M.toCollaredPiece.inside.X → W.bd.X :=
  faceMap w m s e ∘ M.toCollaredPiece.interiorInclusion

lemma face_inner (e : End) (i : I) :
    faceInner w m s e ∘ m.core.inclusion i = w.boundaryMap i ∘ cutFaceInterior (s i) e :=
  funext fun z => (congrArg (faceMap w m s e) (m.interior_eq i z).symm).trans
    (face_point ..)

lemma pos_bottom :
    Orientation.PreservesOrientation M.cell.orientation.neg W.outward
      (faceInner w m s .bottom) := by
  refine m.core.positive (C := fun i => (N i).body.inner.domain)
    (M := M.body.inner.domain) (P := W.bd) (w := fun i => (N i).cell.orientation.neg)
    (fun i => (m.pos i).neg) ?_
  intro i
  rw [face_inner]
  have h := (s i).left.preservesOrientation
  rw [(s i).viaLeft] at h
  exact h.comp (w.boundaryMap_positive i)

lemma pos_top :
    Orientation.PreservesOrientation M.cell.orientation W.outward (faceInner w m s .top) := by
  refine m.core.positive (C := fun i => (N i).body.inner.domain)
    (M := M.body.inner.domain) (P := W.bd) (w := fun i => (N i).cell.orientation)
    m.pos ?_
  intro i
  rw [face_inner]
  have h := (s i).right.preservesOrientation
  rw [(s i).viaRight] at h
  exact h.comp (w.boundaryMap_positive i)

/-- Disjoint union cut. -/
def cut : Cut W M where
  toCollarGluing := slit w m s
  smoothCut := ⟨(pos_bottom w m s).regular, (pos_top w m s).regular, run_localDiffeo w m s⟩
  left := ⟨_, pos_bottom w m s,
    (DisjointUnion.face_embedding w m s .bottom).injective.comp M.body.inner.open_emb.injective⟩
  right := ⟨_, pos_top w m s,
    (DisjointUnion.face_embedding w m s .top).injective.comp M.body.inner.open_emb.injective⟩
  viaLeft := rfl
  viaRight := rfl

lemma cut_run (i y u) :
    (cut w m s).tube (m.boundaryMap i y, u) = w.boundaryMap i ((s i).tube (y, u)) :=
  slit_run w m s i y u

lemma cut_left (i x) :
    (cut w m s).i (m.point i x) = w.boundaryMap i ((s i).i x) :=
  face_point w m s .bottom i x

lemma cut_right (i x) :
    (cut w m s).j (m.point i x) = w.boundaryMap i ((s i).j x) :=
  face_point w m s .top i x

lemma faceInterior_of_union (e i z) :
    cutFaceInterior (cut w m s) e (m.componentInteriorMap i z) = w.boundaryMap i (cutFaceInterior (s i) e z) := by
  have h := congrFun (face_inner w m s e i) z
  cases e <;> exact h

variable {s} {g : CornerMap} (j : (i : I) → PrismChart (s i) g)

def closedMap : C(M.X × Time, W.X) :=
  ⟨(m.whole.pair (↥Time)).glue (fun i => w.point i ∘ (j i).f),
    (m.whole_open.pair _).desc_continuous
      (fun i => (w.point_embedding i).continuous.comp (j i).f.continuous)⟩

lemma closedMap_point (i x v) :
    closedMap w m j (m.point i x, v) = w.point i ((j i).f (x, v)) :=
  (m.whole.pair (↥Time)).desc_put (fun i => w.point i ∘ (j i).f) i (x, v)

def openMap : M.toCollaredPiece.inside.X × OpenUnit → W.toCollaredPiece.inside.X :=
  (m.core.pair (↥OpenUnit)).glue (fun i => w.componentInteriorMap i ∘ (j i).iso)

lemma openMap_componentInteriorMap (i z v) :
    openMap w m j (m.componentInteriorMap i z, v) = w.componentInteriorMap i ((j i).iso (z, v)) :=
  (m.core.pair (↥OpenUnit)).desc_put (fun i => w.componentInteriorMap i ∘ (j i).iso) i (z, v)

lemma openMap_bij : Bijective (openMap w m j) :=
  ⟨(m.core.pair (↥OpenUnit)).injective w.core
      (fun i => (j i).iso.injective)
      (fun i p => openMap_componentInteriorMap w m j i p.1 p.2),
   (m.core.pair (↥OpenUnit)).surjective w.core
      (fun i => (j i).iso.surjective)
      (fun i p => openMap_componentInteriorMap w m j i p.1 p.2)⟩

lemma openMap_localDiffeo :
    (M.toCollaredPiece.inside.atlas.prod unitIntervalAtlas).LocalDiffeo
      W.toCollaredPiece.inside.atlas (openMap w m j) := by
  let t := m.core.pair (↥OpenUnit)
  refine t.localDiffeo (C := fun i => (N i).body.inner.domain.prod openUnitInterval)
    (M := M.body.inner.domain.prod openUnitInterval) (N := W.body.inner.domain)
    (fun i => SmoothStructure.LocalDiffeo.prod (m.pos i).regular unitIntervalAtlas.id_local) ?_
  intro i
  rw [show openMap w m j ∘ t.inclusion i = w.componentInteriorMap i ∘ (j i).iso from
    funext fun p => openMap_componentInteriorMap w m j i p.1 p.2]
  exact SmoothStructure.LocalDiffeo.comp (j i).iso.isLocalDiffeomorph (w.pos i).regular

lemma closedMap_open (z : M.toCollaredPiece.inside.X) (u : OpenUnit) :
    closedMap w m j (M.toCollaredPiece.interiorInclusion z, closedTime u) =
      W.toCollaredPiece.interiorInclusion (openMap w m j (z, u)) := by
  obtain ⟨i, x, h⟩ := m.core.cover z
  rw [← show m.componentInteriorMap i x = z from h, ← m.interior_eq, openMap_componentInteriorMap]
  exact (closedMap_point w m j i _ _).trans
    ((congrArg (w.point i) ((j i).interior_eq x u)).trans (w.interior_eq i _))

lemma closedMap_edge (i y d v) :
    closedMap w m j (M.toCollaredPiece.collar (m.boundaryMap i y) d, v) =
      w.point i ((j i).f ((N i).toCollaredPiece.collar y d, v)) := by
  rw [← m.collar]
  exact closedMap_point ..

lemma closedMap_face (e : End) (z : M.toCollaredPiece.inside.X) :
    ∀ᶠ p : M.toCollaredPiece.inside.X × Half in 𝓝 (z, 0),
      closedMap w m j (M.toCollaredPiece.interiorInclusion p.1, e.time p.2) =
        W.toCollaredPiece.collar (cutFaceInterior (cut w m s) e p.1) p.2 := by
  obtain ⟨i, z, rfl⟩ := m.core.cover z
  let k := Prod.map (m.componentInteriorMap i) (id : Half → Half)
  have emb : Topology.IsOpenEmbedding k :=
    (m.core_open i).prodMap Topology.IsOpenEmbedding.id
  rw [show (m.core.inclusion i z, 0) = k (z, 0) from rfl, ← emb.map_nhds_eq (z, 0), eventually_map]
  filter_upwards [(j i).face e z] with ⟨x, d⟩ h
  change closedMap w m j (M.toCollaredPiece.interiorInclusion (m.componentInteriorMap i x), e.time d) =
    W.toCollaredPiece.collar (cutFaceInterior (cut w m s) e (m.componentInteriorMap i x)) d
  rw [← m.interior_eq, faceInterior_of_union]
  exact (closedMap_point w m j i _ _).trans
    ((congrArg (w.point i) h).trans (w.collar i _ _))

variable [Finite I]

def prismChart : PrismChart (cut w m s) g where
  iso := IsLocalDiffeomorph.diffeomorphOfBijective
    (openMap_localDiffeo w m j) (openMap_bij w m j)
  f := closedMap w m j
  interior_eq := closedMap_open w m j
  side y v := by
    obtain ⟨i, x, h⟩ := m.edge.cover y
    rw [← show m.boundaryMap i x = y from h, closedMap_edge, (j i).side, cut_run]
    exact w.collar ..
  product := by
    filter_upwards [eventually_all.mpr (fun i => (j i).product)] with d hd v y
    obtain ⟨i, x, h⟩ := m.edge.cover y
    rw [← show m.boundaryMap i x = y from h, closedMap_edge, hd i v, cut_run]
    exact w.collar ..
  face := closedMap_face w m j

lemma prismChart_point (i x v) :
    (DisjointUnion.prismChart w m j).f (m.point i x, v) = w.point i ((j i).f (x, v)) :=
  closedMap_point ..

end DisjointUnion

end

end OAI.Geometry.Manifold.Collars.Prism

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Function Filter
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.EnhancedSewing

section Split
variable {I : Type} {n : ℕ} {M : Manifold.Collars.CompactPiece n}
  {C : I → Manifold.Collars.CompactPiece n}

def Manifold.Collars.Split.collaredDecomposition (w : Manifold.Collars.Split I M) :
    Manifold.Collars.CollaredDecomposition (fun i => (w.part i).toCollaredPiece)
      M.toCollaredPiece where
  whole := ⟨fun i => (w.incl i).point, w.union⟩
  boundaryMap i := (w.incl i).edge
  componentInteriorMap i := (w.extendsPart i).choose
  localDiffeo i := (w.incl i).localDiffeo
  pos i := (w.extendsPart i).choose_spec.1
  collar i := (w.incl i).collar
  interior_eq i z := ((w.extendsPart i).choose_spec.2 z).symm

def Manifold.Collars.CollaredDecomposition.split (s : Manifold.Collars.CollaredDecomposition
      (fun i => (C i).toCollaredPiece) M.toCollaredPiece) :
    Manifold.Collars.Split I M where
  part := C
  incl i := {
    point := s.point i
    continuous := (s.point_embedding i).continuous
    edge := s.boundaryMap i
    localDiffeo := s.localDiffeo i
    collar := s.collar i
    regular := ⟨s.componentInteriorMap i, (s.pos i).regular, fun z => (s.interior_eq i z).symm⟩
  }
  union := s.whole.union
  extendsPart i := ⟨s.componentInteriorMap i, s.pos i, fun z => (s.interior_eq i z).symm⟩

end Split

namespace Manifold.Collars.Prism
variable {W : CompactPiece 3}

def PrismChart.parametrization {M : CompactPiece 2} {s : Cut W M} {g : CornerMap}
    (p : PrismChart s g) :
    PrismParametrization s where
  interiorDiffeo := p.iso
  parametrize := p.f
  via := p.interior_eq
  side := p.side
  product := by
    obtain ⟨d, h⟩ := halfWidth p.product
    exact ⟨toHalf d, d.2.1, fun u v hu => ⟨_, _, h u hu.le v⟩⟩
  bottom z := by rw [s.viaLeft]; exact p.face .bottom z
  top z := by rw [s.viaRight]; exact p.face .top z

/-- `PrismParametrization` with exact collars for the equator with this arclength profile. -/
def parametrization (t : Prism W) (p : BoundaryStretch) : PrismParametrization (t.equator p) :=
  (t.prismChart p).parametrization

def pageChart (t : Prism W) (w : Width) : PageChart t where
  cut := t.equator w.east
  prismParametrization := t.parametrization w.east
  mid := t.east_mid w
  top := t.top_subset w.east (by rw [w.east_zero]; norm_num)
  bottom := t.bottom_subset w.east (by rw [w.east_zero]; norm_num)

variable {I : Type} [Finite I] (v : Split I W)
variable (t : (i : I) → Prism (v.part i)) (w : Width)

def pages := DisjointUnion.compactPiece (fun i => (t i).page)

def pageCollaredDecomposition :
    CollaredDecomposition (fun i => (t i).page.toCollaredPiece) (pages v t).toCollaredPiece :=
  DisjointUnion.decomposeCompactPieces (fun i => (t i).page)

def extendedFaceFamily : DisjointUnion.Family v.part (fun i => (t i).page) :=
  fun i => ((t i).pageChart w).cut

def pageDecomposition : PageDecomposition v t where
  charts i := (t i).pageChart w
  page := pages v t
  incl := (pageCollaredDecomposition v t).split.incl
  pos := (pageCollaredDecomposition v t).split.extendsPart
  union := (pageCollaredDecomposition v t).whole.union
  cut := DisjointUnion.cut v.collaredDecomposition (pageCollaredDecomposition v t) (extendedFaceFamily v t w)
  prismParametrization := (DisjointUnion.prismChart v.collaredDecomposition (pageCollaredDecomposition v t)
    (s := extendedFaceFamily v t w) (fun i => (t i).prismChart w.east)).parametrization
  via := DisjointUnion.prismChart_point v.collaredDecomposition (pageCollaredDecomposition v t)
    (s := extendedFaceFamily v t w) (fun i => (t i).prismChart w.east)

lemma pageDecomposition_left (i x) :
    (pageDecomposition v t w).cut.i (((pageDecomposition v t w).incl i).point x) =
      (v.incl i).edge (((pageDecomposition v t w).charts i).cut.i x) :=
  DisjointUnion.cut_left v.collaredDecomposition (pageCollaredDecomposition v t)
    (extendedFaceFamily v t w) i x

lemma pageDecomposition_right (i x) :
    (pageDecomposition v t w).cut.j (((pageDecomposition v t w).incl i).point x) =
      (v.incl i).edge (((pageDecomposition v t w).charts i).cut.j x) :=
  DisjointUnion.cut_right v.collaredDecomposition (pageCollaredDecomposition v t)
    (extendedFaceFamily v t w) i x

end Manifold.Collars.Prism

def ExoticSphere.Decomposition.CapDecomposition.eastCharts
    {r : ExoticSphere.Decomposition.HeightSplitting}
    {p : ExoticSphere.Decomposition.SeamDecomposition r}
    {b : ExoticSphere.Decomposition.BarDecomposition p}
    (c : ExoticSphere.Decomposition.CapDecomposition b) (barSize capSize :
        Manifold.Collars.Prism.Width) :
    EastCharts c where
  barCharts := Manifold.Collars.Prism.pageDecomposition _ _ barSize
  capCharts := Manifold.Collars.Prism.pageDecomposition _ _ capSize

end

end OAI.Geometry
