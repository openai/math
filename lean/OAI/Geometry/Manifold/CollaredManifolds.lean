import OAI.Geometry.Manifold.Cutting.BoundaryOrientation
import OAI.Geometry.Manifold.Gluing.CollarShift

/-!
Compact pieces with oriented interiors and collars can be cut along a common face or thickened to
form prisms.
-/

namespace OAI.Geometry.Manifold

noncomputable section

open Gluing Cutting
open Function Set

variable {n : ℕ}

structure Collars.CompactBody (b : OpenManifold n) extends RegionOver b where
  compact : CompactSpace X
  orientation : Orientation.Field manifold.inner.domain
attribute [instance] Collars.CompactBody.compact

abbrev Collars.CompactBody.outward {b : OpenManifold n} (M : Collars.CompactBody b) :
    Orientation.Field b :=
  Orientation.boundary M.toRegionOver M.orientation

structure Collars.CompactPiece (n : ℕ) where
  bd : OpenManifold n
  cell : Collars.CompactBody bd
  [compact_edge : CompactSpace bd.X]
attribute [instance] Collars.CompactPiece.compact_edge

abbrev Collars.CompactPiece.region (M : Collars.CompactPiece n) : Region n :=
  ⟨_, M.cell.toRegionOver⟩

abbrev Collars.CompactPiece.X (M : Collars.CompactPiece n) := M.cell.X

abbrev Collars.CompactPiece.body (M : Collars.CompactPiece n) := M.cell.manifold

abbrev Collars.CompactPiece.outward (M : Collars.CompactPiece n) := M.cell.outward

structure Orientation.PreservesOrientation {a b : OpenManifold n} (u : Orientation.Field a)
    (v : Orientation.Field b)
    (f : a.X → b.X) : Prop where
  regular : a.atlas.LocalDiffeo b.atlas f
  preserves : TangentOrientation.AtlasOrientation.Preserves u v regular

def Collars.OrientedOnInterior (M N : Collars.CompactPiece n) (f : M.X → N.X) : Prop :=
  ∃ g : _ → _, Orientation.PreservesOrientation M.cell.orientation N.cell.orientation g ∧
    ∀ x, N.body.inner.f (g x) = f (M.body.inner.f x)

structure Collars.CornerCut (W : Collars.CompactPiece (n+1)) where
  seam : Collars.CompactPiece n
  L : Collars.CompactPiece (n+1)
  R : Collars.CompactPiece (n+1)
  leftExterior : Collars.CompactBody seam.bd
  rightExterior : Collars.CompactBody seam.bd
  cut : ProperCut L.region R.region W.region
    seam.cell.toRegionOver leftExterior.toRegionOver rightExterior.toRegionOver
  leftBend : cut.left.rounding = Rounding.standard
  rightBend : cut.right.rounding = Rounding.standard
  extendsL : Collars.OrientedOnInterior L W
    (cut.gluedEquiv.homeomorph ∘ cut.gluing.i ∘ cut.left.roundedEquiv.homeomorph.symm)
  extendsR : Collars.OrientedOnInterior R W
    (cut.gluedEquiv.homeomorph ∘ cut.gluing.j ∘ cut.right.roundedEquiv.homeomorph.symm)
  leftSeamOrientation : Orientation.PreservesOrientation seam.cell.orientation L.outward
    (cut.left.roundedEquiv.boundaryMap ∘ cut.left.gluing.i ∘ seam.body.inner.f)
  rightSeamOrientation : Orientation.PreservesOrientation seam.cell.orientation.neg R.outward
    (cut.right.roundedEquiv.boundaryMap ∘ cut.right.gluing.i ∘ seam.body.inner.f)
  leftExteriorOrientation : Orientation.PreservesOrientation leftExterior.orientation L.outward
    (cut.left.roundedEquiv.boundaryMap ∘ cut.left.gluing.j ∘ leftExterior.manifold.inner.f)
  rightExteriorOrientation : Orientation.PreservesOrientation rightExterior.orientation R.outward
    (cut.right.roundedEquiv.boundaryMap ∘ cut.right.gluing.j ∘ rightExterior.manifold.inner.f)

def Collars.CornerCut.edgeL {W : Collars.CompactPiece (n+1)} (s : Collars.CornerCut W) :
    s.leftExterior.X → W.bd.X :=
  s.cut.gluedEquiv.boundaryMap ∘ s.cut.gluing.p

def Collars.CornerCut.edgeR {W : Collars.CompactPiece (n+1)} (s : Collars.CornerCut W) :
    s.rightExterior.X → W.bd.X :=
  s.cut.gluedEquiv.boundaryMap ∘ s.cut.gluing.q

end

end OAI.Geometry.Manifold

namespace OAI.Geometry.Manifold.Collars

noncomputable section

open Gluing Cutting
open Function Set

variable {n : ℕ}

structure OrientedManifold (n : ℕ) extends OpenManifold n where
  orientation : Orientation.Field toOpenManifold
  [hausdorff : T2Space X]
  [secondCountable : SecondCountableTopology X]
attribute [instance] OrientedManifold.hausdorff OrientedManifold.secondCountable

def OrientedManifold.neg (M : OrientedManifold n) : OrientedManifold n where
  toOpenManifold := M.toOpenManifold
  orientation := M.orientation.neg

structure OrientedEmbedding (M N : OrientedManifold n) where
  f : M.X → N.X
  preservesOrientation : Orientation.PreservesOrientation M.orientation N.orientation f
  inj : Injective f

def ClosedSubcollars {X Y : Type} [TopologicalSpace X]
    (s : Y × Half → X) : Prop :=
  ∀ d : Half, IsClosed (s '' {q | q.2.val ≤ d.val})

structure OrientedBody {n : ℕ} (b : OpenManifold n) extends RegionOver b where
  proper : ClosedSubcollars manifold.collar.map
  orientation : Orientation.Field manifold.inner.domain

structure CollaredPiece (n : ℕ) where
  bd : OpenManifold n
  cell : OrientedBody bd

namespace CollaredPiece

variable (M : CollaredPiece n)

abbrev X := M.cell.X

abbrev body := M.cell.manifold

abbrev inside : OrientedManifold (n+1) :=
  ⟨M.body.inner.domain, M.cell.orientation⟩

abbrev interiorInclusion : M.inside.X → M.X := M.body.inner.f

abbrev region : Region n := ⟨_, M.cell.toRegionOver⟩

abbrev orientedBoundary : OrientedManifold n where
  toOpenManifold := M.bd
  orientation := Orientation.boundary M.cell.toRegionOver M.cell.orientation
  hausdorff := M.region.boundary_hausdorff
  secondCountable := M.region.boundary_secondCountable

abbrev collar : M.orientedBoundary.X → Half → M.X := Function.curry M.body.collar.map

def neg : CollaredPiece n where
  bd := M.bd
  cell := { M.cell with orientation := M.cell.orientation.neg }

end CollaredPiece

def CompactPiece.toCollaredPiece (m : CompactPiece n) : CollaredPiece n where
  bd := m.bd
  cell := { m.cell with
    proper := by
      intro d
      apply IsCompact.isClosed
      apply IsCompact.image _ m.body.collar.emb.continuous
      rw [show {q : m.bd.X × Half | q.2.val ≤ d.val} =
          univ ×ˢ Icc (0 : Half) d from by
        ext q
        exact ⟨fun h => ⟨trivial, q.2.2.1, h⟩, fun h => h.2.2⟩]
      apply isCompact_univ.prod
      apply Topology.IsEmbedding.subtypeVal.isCompact_iff.2
      have hr : Subtype.val '' Icc (0 : Half) d = Icc (0 : ℝ) d.val := by
        ext y
        exact ⟨fun ⟨x, h, e⟩ => e ▸ (show x.val ∈ _ from h),
          fun h => ⟨⟨y, h.1, lt_of_le_of_lt h.2 d.2.2⟩, h, rfl⟩⟩
      rw [hr]; exact isCompact_Icc }

def OrientedManifold.withoutBoundary (m : OrientedManifold (n+1)) : CollaredPiece n where
  bd := OpenManifold.empty n
  cell :=
    { (Region.ofClosed m.atlas).overBoundary with
      orientation := m.orientation
      proper := by
        intro d
        rw [eq_empty_of_isEmpty (s := {q : (OpenManifold.empty n).X × Half | q.2.val ≤ d.val}), image_empty]
        exact isClosed_empty }

/-- Across-boundary horizontal open embedding, full cartesianness on a positive collar width. -/
structure CollarEmbedding (M N : CollaredPiece n) where
  f : M.X → N.X
  embedding : Topology.IsOpenEmbedding f
  inside : OrientedEmbedding M.inside N.inside
  boundaryEmbedding : OrientedEmbedding M.orientedBoundary N.orientedBoundary
  interior : f ∘ M.interiorInclusion = N.interiorInclusion ∘ inside.f
  meets : ∃ d : Half, 0 < d ∧ ∀ x y t, t ≤ d →
    (f x = N.collar y t ↔ ∃ z, x = M.collar z t ∧ y = boundaryEmbedding.f z)

/-- Isotopy from identity on N compressing into M, preserving M. -/
def OrientedEmbedding.Compresses {M N : OrientedManifold n} (j : OrientedEmbedding M N) : Prop :=
  ∃ f : ℝ → OrientedEmbedding N N, (f 0).f = id ∧
    ((SmoothStructure.self ℝ (show Module.finrank ℝ ℝ = 1 by simp)).prod
      N.atlas).SmoothMap N.atlas (fun (t, x) => (f t).f x) ∧
    (∀ t, MapsTo (f t).f (range j.f) (range j.f)) ∧
    range (f 1).f ⊆ range j.f

structure OrientedCut (N : OrientedManifold (n+1))
    {b : OpenManifold n} (L R : OrientedBody b) extends
    CollarGluing L.manifold.collar R.manifold.collar N.X where
  smoothCut : toCollarGluing.Smooth N.atlas
  left : OrientedEmbedding (CollaredPiece.inside ⟨_, L⟩) N
  right : OrientedEmbedding (CollaredPiece.inside ⟨_, R⟩) N
  viaLeft : left.f = i ∘ L.manifold.inner.f
  viaRight : right.f = j ∘ R.manifold.inner.f

def OrientedBody.neg {b : OpenManifold n} (c : OrientedBody b) : OrientedBody b :=
  { c with orientation := c.orientation.neg }

end

end OAI.Geometry.Manifold.Collars

namespace OAI.Geometry.Manifold.Collars

noncomputable section

open Gluing Cutting
open Function Set

variable {n : ℕ}

instance CompactPiece.hausdorff_boundary (M : CompactPiece n) : T2Space M.bd.X :=
  M.region.boundary_hausdorff

local instance CompactPiece.doubleCompact (K : OpenManifold n) [CompactSpace K.X] :
    CompactSpace (Cylinder.boundary K).X :=
  inferInstanceAs (CompactSpace (K.X ⊕ K.X))

structure Prism (W : CompactPiece (n+1)) where
  page : CompactPiece n
  slit : CollarGluing (Cylinder.manifold page.bd).collar
    (page.body.sum page.body).collar W.bd.X
  smoothCut : slit.Smooth W.bd.atlas
  equiv : CollaredEquiv
    { X := page.X × ClosedBand
      manifold := slit.roundCorner Rounding.standard
        (CollaredCylinder.corner page.body) W.bd.atlas smoothCut }
    W.cell.toRegionOver
  boundary_eq : ∀ x, equiv.boundaryMap x = x
  topOrientation : Orientation.PreservesOrientation page.cell.orientation W.outward
    (slit.j ∘ Sum.inl ∘ page.body.inner.f)

namespace Prism
variable {W : CompactPiece (n+1)} (t : Prism W)

abbrev top : t.page.X → W.bd.X := t.slit.j ∘ Sum.inl

abbrev bottom : t.page.X → W.bd.X := t.slit.j ∘ Sum.inr

abbrev side : t.page.bd.X × ClosedBand → W.bd.X := t.slit.i

end Prism

end

end OAI.Geometry.Manifold.Collars

namespace OAI.Geometry.Manifold.Collars

noncomputable section

open Set Function Filter _root_.Topology Gluing

/-- Common positive lower bound. -/
theorem exists_smaller {a : ℝ} (ha : 0 < a) : ∃ d : OpenUnit, d.val < a := by
  obtain ⟨b, b0, h⟩ := exists_between (lt_min ha zero_lt_one)
  exact ⟨⟨b, b0, (lt_min_iff.mp h).2⟩, (lt_min_iff.mp h).1⟩

theorem compact_pos_bound {X : Type} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) {f : X → ℝ} (hf : Continuous f) (hp : ∀ x ∈ s, 0 < f x) :
    ∃ d : OpenUnit, ∀ x ∈ s, d.val < f x := by
  rcases s.eq_empty_or_nonempty with rfl|h
  · exact ⟨⟨1/2, by norm_num⟩, by simp⟩
  obtain ⟨x, hx, w⟩ := hs.exists_isMinOn h hf.continuousOn
  obtain ⟨d, hd⟩ := exists_smaller (hp x hx)
  exact ⟨d, fun _ hy => hd.trans_le (w hy)⟩

namespace CollaredPiece

variable {n : ℕ} (M : CollaredPiece n)

theorem interiorInclusion_embedding : IsOpenEmbedding M.interiorInclusion := M.body.inner.open_emb

theorem innerCollar_embedding : IsOpenEmbedding M.body.innerCollar := by
  apply (IsOpenEmbedding.of_comp_iff _ M.interiorInclusion_embedding).mp
  rw [show M.interiorInclusion ∘ _ = _ from funext M.body.map_innerCollar]
  exact M.body.collar.inner_emb

theorem interiorInclusion_innerCollar (x : M.bd.X) (t : OpenUnit) :
    M.interiorInclusion (M.body.innerCollar (x, t)) = M.collar x (toHalf t) :=
  M.body.map_innerCollar (x, t)

open scoped Classical in
def depth (x : M.X) : ℝ :=
  if h : x ∈ range M.body.collar.map then h.choose.2.val else 1

theorem depth_at (x : M.bd.X) (t : Half) : M.depth (M.collar x t) = t.val :=
  let h := mem_range_self (f := M.body.collar.map) (x, t)
  (dite_eq_left h).trans (congrArg (fun p => p.2.val)
    (M.body.collar.emb.injective h.choose_spec))

theorem depth_low {x : M.X} (h : M.depth x < 1) :
    ∃ y t, M.collar y t = x := by
  unfold depth at h
  split at h
  · rename_i he; exact ⟨_, _, he.choose_spec⟩
  · exact (lt_irrefl _ h).elim

theorem depth_range (x : M.X) : M.depth x ∈ Icc (0 : ℝ) 1 := by
  unfold depth
  split
  · rename_i h; exact ⟨h.choose.2.prop.1, h.choose.2.prop.2.le⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem depth_zero {x : M.X} : M.depth x = 0 ↔ x ∈ range M.body.collar.boundary := by
  constructor

  · intro h
    obtain ⟨y, t, rfl⟩ := M.depth_low (h.trans_lt zero_lt_one)
    rw [depth_at] at h
    obtain rfl := (Half.val_eq_zero t).mp h
    exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩; exact M.depth_at x 0

theorem depth_pos {x : M.X} : 0 < M.depth x ↔ x ∈ range M.interiorInclusion := by
  rw [lt_iff_le_and_ne, and_iff_right (M.depth_range x).1, ne_comm, Ne, depth_zero]
  exact (M.body.mem_inner_iff _).symm

theorem depth_continuous : Continuous M.depth := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x ∈ range M.body.collar.map
  · obtain ⟨⟨y, t⟩, rfl⟩ := h
    rw [ContinuousAt, ← M.body.collar.emb.map_nhds_eq, tendsto_map'_iff]
    exact Continuous.continuousAt
      ((continuous_subtype_val.comp continuous_snd).congr (fun p => (M.depth_at p.1 p.2).symm))
  have e : M.depth x = 1 := dite_eq_right h
  rw [ContinuousAt, e, tendsto_order]
  constructor
  · intro a ha
    let d : Half := ⟨max 0 a, le_max_left .., max_lt zero_lt_one ha⟩
    filter_upwards [(M.cell.proper d).isOpen_compl.mem_nhds
      (fun q => h (image_subset_range _ _ q))] with y hy
    by_contra! t
    obtain ⟨z, u, rfl⟩ := M.depth_low (t.trans_lt ha)
    rw [depth_at] at t
    exact hy ⟨(z, u), t.trans (le_max_right ..), rfl⟩

  · exact fun _ hb => Eventually.of_forall fun y => (M.depth_range y).2.trans_lt hb

abbrev interiorDepth (x : M.inside.X) := M.depth (M.interiorInclusion x)

theorem interiorDepth_continuous : Continuous M.interiorDepth :=
  M.depth_continuous.comp M.interiorInclusion_embedding.continuous

theorem interiorDepth_pos (x : M.inside.X) : 0 < M.interiorDepth x :=
  M.depth_pos.mpr (mem_range_self x)

theorem interiorDepth_innerCollar (x : M.bd.X) (t : OpenUnit) :
    M.interiorDepth (M.body.innerCollar (x, t)) = t.val := by
  rw [interiorDepth, interiorInclusion_innerCollar, depth_at]; rfl

theorem interiorDepth_low {x : M.inside.X} (h : M.interiorDepth x < 1) :
    ∃ y t, M.body.innerCollar (y, t) = x := by
  obtain ⟨y, u, e⟩ := M.depth_low h
  have hp : 0 < u.val := by rw [← M.depth_at y u,e]; exact M.interiorDepth_pos x
  exact ⟨y, ⟨u.val, hp, u.prop.2⟩, M.interiorInclusion_embedding.injective
      ((M.interiorInclusion_innerCollar ..).trans e)⟩

theorem avoid {s : Set M.inside.X} (hs : IsCompact s) :
    ∃ d : OpenUnit, ∀ x ∈ s, d.val < M.interiorDepth x :=
  compact_pos_bound hs M.interiorDepth_continuous (fun x _ => M.interiorDepth_pos x)

theorem compact_deep {s : Set M.X} (hs : IsCompact s) {a : ℝ} (ha : 0 < a) :
    IsCompact (M.interiorInclusion ⁻¹' s ∩ {x | a ≤ M.interiorDepth x}) := by
  apply M.interiorInclusion_embedding.isInducing.isCompact_iff.mpr
  change IsCompact (M.interiorInclusion '' (M.interiorInclusion ⁻¹' (s ∩ {x | a ≤ M.depth x})))

  rw [image_preimage_eq_of_subset]
  · exact hs.inter_right (isClosed_le continuous_const M.depth_continuous)
  · exact fun x hx => M.depth_pos.mp (ha.trans_le hx.2)

open scoped Classical in
def pushIn (t : Half) (x : M.inside.X) : M.inside.X :=
  if h : x ∈ range M.body.innerCollar then
    M.body.innerCollar (h.choose.1,
      ⟨max t.val h.choose.2.val, lt_max_of_lt_right h.choose.2.prop.1,
        max_lt t.prop.2 h.choose.2.prop.2⟩)
  else x

def pushInTime (t : Half) (u : OpenUnit) : OpenUnit :=
  ⟨max t.val u.val, lt_max_of_lt_right u.prop.1, max_lt t.prop.2 u.prop.2⟩

theorem pushIn_innerCollar (t : Half) (y : M.bd.X) (u : OpenUnit) :
    M.pushIn t (M.body.innerCollar (y, u)) = M.body.innerCollar (y, pushInTime t u) :=
  let h := mem_range_self (f := M.body.innerCollar) (y, u)
  (dite_eq_left h).trans (congrArg (fun p => M.body.innerCollar (p.1, pushInTime t p.2))
    (M.innerCollar_embedding.injective h.choose_spec))

theorem pushIn_fix {t : Half} {x : M.inside.X} (h : t.val ≤ M.interiorDepth x) :
    M.pushIn t x = x := by
  by_cases hr : x ∈ range M.body.innerCollar
  · obtain ⟨⟨y, u⟩, rfl⟩ := hr
    rw [interiorDepth_innerCollar] at h
    rw [pushIn_innerCollar, show pushInTime t u = u from Subtype.ext (max_eq_right h)]
  exact dite_eq_right hr

theorem pushIn_interiorDepth (t : Half) (x : M.inside.X) :
    t.val ≤ M.interiorDepth (M.pushIn t x) := by
  rcases le_or_gt t.val (M.interiorDepth x) with h|h
  · rwa [M.pushIn_fix h]
  obtain ⟨y, u, rfl⟩ := M.interiorDepth_low (h.trans t.prop.2)
  rw [pushIn_innerCollar, interiorDepth_innerCollar]
  exact le_max_left ..

theorem pushIn_continuous : Continuous (uncurry M.pushIn) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  rcases lt_or_ge t.val (M.interiorDepth x) with h|h
  · refine continuous_snd.continuousAt.congr ?_
    filter_upwards [(isOpen_lt (continuous_subtype_val.comp continuous_fst)
      (M.interiorDepth_continuous.comp continuous_snd)).mem_nhds h] with p hp
    exact (M.pushIn_fix (le_of_lt hp)).symm
  obtain ⟨y, u, rfl⟩ := M.interiorDepth_low (h.trans_lt t.prop.2)
  change ContinuousAt _ (Prod.map id M.body.innerCollar (t, y, u))
  rw [ContinuousAt, ← (IsOpenEmbedding.id.prodMap M.innerCollar_embedding).map_nhds_eq,
      tendsto_map'_iff]
  apply Continuous.continuousAt
  have c : Continuous (fun p : Half × M.bd.X × OpenUnit => pushInTime p.1 p.2.2) := by
    unfold pushInTime; fun_prop
  exact (M.innerCollar_embedding.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        c)).congr
    (fun p => (M.pushIn_innerCollar ..).symm)

end CollaredPiece

end

end OAI.Geometry.Manifold.Collars

namespace OAI.Geometry.Manifold.Collars.CornerCut

noncomputable section

open Gluing Cutting
open Function Set

variable {n : ℕ} {W : CompactPiece (n+1)} (s : CornerCut W)

abbrev leftExteriorPiece : CompactPiece n where
  bd := s.seam.bd
  cell := s.leftExterior

abbrev rightExteriorPiece : CompactPiece n where
  bd := s.seam.bd
  cell := s.rightExterior

abbrev leftSeamMap : s.seam.X → s.L.bd.X :=
  s.cut.left.roundedEquiv.boundaryMap ∘ s.cut.left.gluing.i

abbrev rightSeamMap : s.seam.X → s.R.bd.X :=
  s.cut.right.roundedEquiv.boundaryMap ∘ s.cut.right.gluing.i

abbrev leftExteriorMap : s.leftExteriorPiece.X → s.L.bd.X :=
  s.cut.left.roundedEquiv.boundaryMap ∘ s.cut.left.gluing.j

abbrev rightExteriorMap : s.rightExteriorPiece.X → s.R.bd.X :=
  s.cut.right.roundedEquiv.boundaryMap ∘ s.cut.right.gluing.j

end

end OAI.Geometry.Manifold.Collars.CornerCut

namespace OAI.Geometry.Manifold.Collars

noncomputable section

open Gluing TangentOrientation Cutting
open Filter Set Function TopologicalSpace _root_.Topology _root_.Manifold Module LinearMap

variable {n : ℕ}

namespace OrientationTransport

local instance : ChartedSpace ℝ Band := bandAtlas.charts

lemma pos_mem (s t : Band) : t ∈ chartDomain bandAtlas.I s := by
 rw [chartDomain, extChartAt_source]
 change t ∈ (chartAt ℝ s).source
 convert (And.intro True.intro True.intro)
 rfl

lemma pos_invariant (s t : Band) : toChart (pos_mem s t) = ContinuousLinearEquiv.refl ℝ ℝ := by
 ext x
 have g : toChart (pos_mem s t) = toChart (pos_mem t t) := by
   apply DFunLike.ext
   intro x
   have h :
       ((toChart (pos_mem s t)).toContinuousLinearMap) =
         (toChart (pos_mem t t)).toContinuousLinearMap := by
     rw [toChart_eq_mfderiv, toChart_eq_mfderiv]
     rfl
   exact DFunLike.congr_fun h x
 rw [g]
 change transition (mem_extChartAt_source _) _ _ = _
 rw [transition_self]
 rfl

lemma studio_prod {S : OpenManifold n} (s : S.X) (y : Band) ⦃p : S.X × Band⦄
    (hp : p.1 ∈ chartDomain S.atlas.I s) :
    p ∈ chartDomain (S.atlas.prod bandAtlas).I (s, y) := by
  rw [chartDomain, extChartAt_source] at *
  exact ⟨hp, by trivial⟩

lemma through_at {S : OpenManifold n} (s : S.X) (y : Band) ⦃p : S.X × Band⦄
    (hp : p.1 ∈ chartDomain S.atlas.I s) :
 toChart (studio_prod s y hp) = (toChart hp).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) := by
   rw [← pos_invariant y p.2]
   apply DFunLike.ext
   intro v
   suffices (toChart (studio_prod s y hp)).toContinuousLinearMap =
       (toChart hp).toContinuousLinearMap.prodMap (toChart (pos_mem y p.2)).toContinuousLinearMap from DFunLike.congr_fun this v
   rw [toChart_eq_mfderiv, toChart_eq_mfderiv, toChart_eq_mfderiv]
   have this :=
     mfderiv_prodMap (I := S.atlas.I) (I' := bandAtlas.I) (J := S.atlas.I) (J' := bandAtlas.I)
       (p := p)
     ((mdifferentiable_chart s).mdifferentiableAt (show p.1 ∈ (chartAt S.atlas.H s).source by rwa [chartDomain, extChartAt_source] at hp))
     ((mdifferentiable_chart y).mdifferentiableAt (show p.2 ∈ (chartAt bandAtlas.H y).source from by trivial))
   rw [chartedSpaceSelf_prod] at this
   exact this

def cylinderOrientation (M : OrientedManifold n) :
    Orientation.Field (M.toOpenManifold.prod openBand) :=
  (show Orientation.Field (M.toOpenManifold.prod openBand) from
   AtlasOrientation.ofLocal (M.atlas.prod bandAtlas).dim (fun p => Orientation.extend M.atlas.dim
       (M.orientation.field p.1))
    (by
     intro p
     let h := mem_extChartAt_source (I := M.atlas.I) p.1
     refine ⟨p, studio_prod _ _ h, ?_⟩
     have cont : Tendsto Prod.fst (𝓝 (p : M.X × Band)) (𝓝 p.1) := continuous_fst.continuousAt
     filter_upwards [cont.eventually (M.orientation.locally_constant _ _ h),
       cont.eventually (extChartAt_source_mem_nhds (I := M.atlas.I) p.1)]
       with q e j _
     erw [through_at (S := M.toOpenManifold) _ p.2 (p := p) h,
         through_at (S := M.toOpenManifold) _ p.2 (p := q) j,
       ← Orientation.extend_natural M.atlas.dim _ M.atlas.dim, ← Orientation.extend_natural M.atlas.dim _ M.atlas.dim, e j])).neg

lemma proper (M : OrientedManifold n) : ClosedSubcollars (Cylinder.collarMap M.toOpenManifold) := by
  intro d
  have c : IsCompact (Icc 0 d) := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    have e : Subtype.val '' Icc 0 d = Icc (0 : ℝ) d.val := by
      ext y
      exact ⟨fun ⟨x, h, j⟩ => j ▸ (show x.val ∈ _ from h),
        fun h => ⟨⟨y, h.1, lt_of_le_of_lt h.2 d.2.2⟩, h, rfl⟩⟩
    rw [e]; exact isCompact_Icc
  have h : Cylinder.collarMap M.toOpenManifold '' {q | q.2.val ≤ d.val} =
      Prod.snd ⁻¹' (ClosedBand.left '' Icc 0 d ∪ ClosedBand.right '' Icc 0 d) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨(x|x),y⟩,h,rfl⟩
      · exact Or.inl ⟨y, ⟨y.2.1, h⟩, rfl⟩
      · exact Or.inr ⟨y, ⟨y.2.1, h⟩, rfl⟩
    · rintro ⟨x,u⟩ (⟨y,h,e⟩|⟨y,h,e⟩)
      · exact ⟨(.inl x, y), h.2, congrArg (Prod.mk x) e⟩
      · exact ⟨(.inr x, y), h.2, congrArg (Prod.mk x) e⟩
  rw [h]
  exact ((c.image ClosedBand.isOpenEmbedding_left.continuous).union
    (c.image ClosedBand.isOpenEmbedding_right.continuous)).isClosed.preimage continuous_snd

end OrientationTransport

/-- Closed band over a hall. Increasing band coordinate (-1 to 1) first for orientation. -/
def OrientedManifold.cylinder (M : OrientedManifold n) : CollaredPiece n where
  bd := Cylinder.boundary M.toOpenManifold
  cell := {
    X := M.X × ClosedBand
    manifold := Cylinder.manifold M.toOpenManifold
    proper := OrientationTransport.proper M
    orientation := OrientationTransport.cylinderOrientation M }

end

end OAI.Geometry.Manifold.Collars
