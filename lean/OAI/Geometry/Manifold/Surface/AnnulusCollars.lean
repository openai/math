import OAI.Geometry.Manifold.Collars.CollarCoordinate
import OAI.Geometry.Manifold.Surface.AnnulusParametrization

/-!
A planar annulus parametrization lifts to a homeomorphism from the closed cylinder that respects
both boundary collars.
-/

/-! ## Casting a planar cylinder in a region -/

namespace OAI.Geometry.Manifold.Surface.AnnulusParametrization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing
open Set Function Filter _root_.Topology
open Skein.FramedFamily PlanarIsotopy
open Cutting
open Surface (smoothCircle)
open Sum (inl inr)

/-- Plane map and outer label. -/
structure PlanarModel (T : Region 1) where
  coords : T.X → ℂ
  emb : IsClosedEmbedding coords
  loc : ∀ z, Skein.FramedFamily.LocalDiffeoAt T.manifold.inner.domain ComplexPlane (coords ∘ T.manifold.inner.f) z
  outerBoundary : Circle → T.boundary.X
  inj : Injective outerBoundary
  outer_localDiffeo : ∀ x, Skein.FramedFamily.LocalDiffeoAt smoothCircle T.boundary outerBoundary x

variable {T : Region 1}

/-- Convert terminal coordinate r to collar depth (arbitrary off cap). -/
def outerDepth (r : ℝ) : Half :=
  if h : r ∈ Ioc 0 1 then ⟨1-r, sub_nonneg.mpr h.2, sub_lt_self _ h.1⟩ else 0

lemma outerDepth_val {r} (h : r ∈ Ioc 0 1) : (outerDepth r).val = 1-r := by
  rw [outerDepth, dite_eq_left h]

lemma outerDepth_one : outerDepth 1 = 0 :=
  Subtype.ext ((outerDepth_val ⟨zero_lt_one, le_rfl⟩).trans (sub_self _))

abbrev outerHeight (h : Half) : ℝ := 1 - h.val

lemma outerHeight_mem (h : Half) : outerHeight h ∈ Ioc 0 1 :=
  ⟨sub_pos.mpr h.prop.2, sub_le_self _ h.prop.1⟩

lemma outerHeight_outerDepth {r} (h : r ∈ Ioc 0 1) : outerHeight (outerDepth r) = r := by
  rw [outerHeight, outerDepth_val h, sub_sub_cancel]

lemma outerDepth_outerHeight (h) : outerDepth (outerHeight h) = h :=
  Subtype.ext ((outerDepth_val (outerHeight_mem h)).trans (sub_sub_cancel ..))

namespace PlanarModel
variable (p : PlanarModel T)

def lower : Circle × Half → T.X :=
  T.manifold.collar.map ∘ Prod.map p.outerBoundary id

lemma lower_emb : IsOpenEmbedding p.lower :=
  T.manifold.collar.emb.comp ((SmoothStructure.LocalDiffeo.isOpenEmbedding
        (LocalDiffeoAt.global p.outer_localDiffeo) p.inj).prodMap .id)

def upperChart := p.coords ∘ p.lower ∘ Prod.map id outerDepth

lemma upperStrip_inj : InjOn p.upperChart upperStrip := by
  rintro ⟨_, _⟩ h ⟨_, _⟩ g e
  obtain ⟨rfl, u⟩ := Prod.mk.inj (p.lower_emb.injective (p.emb.injective e))
  exact Prod.ext rfl ((outerHeight_outerDepth h).symm.trans ((congrArg outerHeight u).trans
        (outerHeight_outerDepth g)))

lemma upperStrip_cont : ContinuousOn p.upperChart upperStrip := by
  have s : ContinuousOn (outerDepth ∘ Prod.snd) upperStrip := by
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    exact ((continuous_const.sub continuous_snd).continuousOn).congr
      (fun _ hx => outerDepth_val hx)
  exact p.emb.continuous.comp_continuousOn
    (p.lower_emb.continuous.comp_continuousOn (continuous_fst.continuousOn.prodMk s))

def belowTopArc := Prod.map (id : Circle → Circle) (outerHeight ∘ toHalf)

lemma arc_loc :
    (smoothCircle.prod openUnitInterval).atlas.LocalDiffeo openCylinder.atlas belowTopArc := by
  have hs : unitIntervalAtlas.LocalDiffeo R.atlas (outerHeight ∘ toHalf) := by
    rw [show outerHeight ∘ toHalf = (fun x : ℝ => -1*x+1) ∘ Subtype.val from
      funext fun x => show 1-x.val = -1*x.val+1 from by ring]
    exact SmoothStructure.LocalDiffeo.comp (localDiffeo_val 0 1) (localDiffeo_affine (-1) 1
        (by norm_num))
  exact SmoothStructure.LocalDiffeo.prod smoothCircle.atlas.id_local hs

lemma upperChart_loc (z : CylinderPoint) (hz : z.2 ∈ Ioo 0 1) :
    Skein.FramedFamily.LocalDiffeoAt openCylinder ComplexPlane p.upperChart z := by
  have h :
      (smoothCircle.prod openUnitInterval).atlas.LocalDiffeo ComplexPlane.atlas
        (p.upperChart ∘ belowTopArc) := by
    have e : p.upperChart ∘ belowTopArc =
        (p.coords ∘ T.manifold.inner.f) ∘ T.manifold.innerCollar ∘ Prod.map p.outerBoundary id := by
      funext w
      rw [comp_apply, comp_apply, comp_apply, comp_apply, T.manifold.map_innerCollar]
      exact congrArg (fun h => p.coords (p.lower (w.1, h))) (outerDepth_outerHeight (toHalf w.2))
    rw [e]
    exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.comp
      (SmoothStructure.LocalDiffeo.prod (LocalDiffeoAt.global p.outer_localDiffeo) unitIntervalAtlas.id_local)
      T.manifold.innerCollar_local) (LocalDiffeoAt.global p.loc)
  let t : OpenUnit := ⟨1-z.2, sub_pos.mpr hz.2, sub_lt_self _ hz.1⟩
  rw [← show belowTopArc (z.1, t) = z from Prod.ext rfl (sub_sub_cancel ..)]
  exact SmoothStructure.LocalDiffeoAt.cancel_right (arc_loc _) (h _)

lemma short (r) (hr : 0 < r) :
    IsClosed (range p.coords \ p.upperChart '' (Prod.snd ⁻¹' Ioc r 1)) := by
  let u : Set (Circle × Half) := (outerHeight ∘ Prod.snd) ⁻¹' Ioi r
  have o : IsOpen u :=
    isOpen_Ioi.preimage (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
  have e : p.upperChart '' layer r = p.coords '' (p.lower '' u) := by
    rw [upperChart, image_comp, image_comp]
    apply congrArg (p.coords '' ·)
    apply congrArg (p.lower '' ·)
    apply Subset.antisymm
    · rintro _ ⟨⟨x, t⟩, ⟨lo, hi⟩, rfl⟩
      change r < outerHeight (outerDepth t)
      rwa [outerHeight_outerDepth ⟨hr.trans lo, hi⟩]
    rintro ⟨x, t⟩ h
    exact ⟨(x, outerHeight t), ⟨h, (outerHeight_mem t).2⟩, Prod.ext rfl (outerDepth_outerHeight _)⟩
  change IsClosed (range p.coords \ p.upperChart '' layer r)
  rw [e, ← image_compl_eq_range_sdiff_image p.emb.injective]
  exact p.emb.isClosedMap _ (p.lower_emb.isOpenMap _ o).isClosed_compl

lemma upperChart_outerHeight (x h) : p.upperChart (x, outerHeight h) =
    p.coords (T.manifold.collar.map (p.outerBoundary x, h)) :=
  congrArg (fun h => p.coords (p.lower (x, h))) (outerDepth_outerHeight h)

lemma tip (x) : p.upperChart (x, 1) =
    p.coords (T.manifold.collar.boundary (p.outerBoundary x)) :=
  congrArg (fun h => p.coords (p.lower (x, h))) outerDepth_one

end PlanarModel

abbrev innerHeight (h : Half) : ℝ := h.val - 1

lemma innerHeight_zero : innerHeight 0 = -1 := zero_sub _

structure AnnulusModel (T : Region 1) extends PlanarModel T where
  innerBoundary : Circle → T.boundary.X
  cover : range innerBoundary ∪ range outerBoundary = univ
  lowerChart : CylinderPoint → ℂ
  lowerChart_loc (z : CylinderPoint) : Skein.FramedFamily.LocalDiffeoAt openCylinder ComplexPlane lowerChart z
  lowerChart_inj : Injective lowerChart
  closed : IsClosed (lowerChart '' lowerRegion)
  large : lowerChart '' lowerRegion ∈ cocompact ℂ
  mem_iff (z) (w : z.2 ≤ lowerHeight) : lowerChart z ∈ range coords ↔ -1 ≤ z.2
  collar_germ (x) : ∀ᶠ z in 𝓝 (x, (0 : Half)),
    lowerChart (z.1, innerHeight z.2) = coords (T.manifold.collar.map (innerBoundary z.1, z.2))
  clear (x) : coords (T.manifold.collar.boundary (outerBoundary x)) ∉ lowerChart '' lowerRegion
  radialChart : CylinderPoint → ℂ
  ray : Circle
  radialSegment_loc (t : ℝ) : t ∈ Ico lowerHeight 1 → Skein.FramedFamily.LocalDiffeoAt openCylinder ComplexPlane radialChart (ray, t)
  radialSegment_start : radialChart =ᶠ[𝓝 (ray, lowerHeight)] lowerChart
  radialSegment_finish : radialChart =ᶠ[𝓝[belowTop] (ray, 1)] toPlanarModel.upperChart
  ray_inj : InjOn (fun t => radialChart (ray, t)) (Icc lowerHeight 1)
  ray_lowerRegion (t) : t ∈ Ioc lowerHeight 1 → radialChart (ray, t) ∉ lowerChart '' lowerRegion
  ray_tip (t) : t ∈ Ico lowerHeight 1 → ∀ x, coords (T.manifold.collar.boundary (outerBoundary x)) ≠ radialChart (ray, t)

namespace AnnulusModel
variable (p : AnnulusModel T)

lemma parametrization_innerBoundary (x) :
    p.lowerChart (x, -1) = p.coords (T.manifold.collar.boundary (p.innerBoundary x)) := by
  rw [← innerHeight_zero]; exact (p.collar_germ x).self_of_nhds

def boundaryCharts : BoundaryCharts where
  region := range p.coords
  closed := p.emb.isClosed_range
  lowerChart := p.lowerChart
  lowerChart_loc := p.lowerChart_loc
  lowerChart_inj := p.lowerChart_inj
  outerBoundary_closed := p.closed
  large := p.large
  mem_iff := p.mem_iff
  upperChart := p.upperChart
  upperChart_maps := fun _ _ => mem_range_self _
  upperChart_inj := p.upperStrip_inj
  upperChart_cont := p.upperStrip_cont
  short := p.short
  upperChart_loc := p.upperChart_loc
  terminal x := by rw [p.tip]; exact p.clear _
  inside := by
    rintro _ ⟨y, rfl⟩ h k
    rcases T.manifold.inner_or_boundary y with ⟨z,rfl⟩|⟨z,rfl⟩
    · change range p.coords ∈ 𝓝 ((p.coords ∘ T.manifold.inner.f) z)
      rw [← (p.loc z).map]
      exact mem_map.mpr (Eventually.of_forall fun _ => mem_range_self _)
    rcases p.cover.ge (mem_univ z) with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact (h ⟨_, rfl, p.parametrization_innerBoundary x⟩).elim
    exact (k ⟨_, rfl, p.tip x⟩).elim
  radialChart := p.radialChart
  ray := p.ray
  radialSegment_loc := p.radialSegment_loc
  radialSegment_start := p.radialSegment_start
  radialSegment_finish := p.radialSegment_finish
  ray_inj := p.ray_inj
  ray_lowerRegion := p.ray_lowerRegion
  ray_terminal := by
    rintro t ht ⟨⟨x, _⟩, rfl, e⟩
    exact p.ray_tip t ht x ((p.tip x).symm.trans e)

end AnnulusModel

end

end OAI.Geometry.Manifold.Surface.AnnulusParametrization

namespace OAI.Geometry.Manifold.Surface.AnnulusParametrization

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing
open Set Function Filter _root_.Topology
open Skein.FramedFamily PlanarIsotopy
open Cutting
open Surface (smoothCircle)
open Sum (inl inr)

abbrev ClosedCylinder := Circle × ClosedBand

def includeClosed : ClosedCylinder → CylinderPoint := Prod.map id Subtype.val

lemma includeClosed_mem (z) : includeClosed z ∈ closedStrip := z.2.prop

lemma includeClosed_inj : Injective includeClosed :=
  injective_id.prodMap Subtype.val_injective

lemma includeClosed_cont : Continuous includeClosed :=
  continuous_id.prodMap continuous_subtype_val

namespace AnnulusModel
variable {T : Region 1} (p : AnnulusModel T)

def chart := (exists_parametrization p.boundaryCharts).choose

lemma parametrizes : Parametrizes p.boundaryCharts p.chart :=
  (exists_parametrization p.boundaryCharts).choose_spec

lemma lands (z) : p.chart (includeClosed z) ∈ range p.coords :=
  p.parametrizes.image.le ⟨_, includeClosed_mem z, rfl⟩

def parametrization (z) := (p.lands z).choose

lemma wrapped (z) : p.coords (p.parametrization z) = p.chart (includeClosed z) :=
  (p.lands z).choose_spec

lemma onto : Surjective p.parametrization := by
  intro y
  obtain ⟨⟨x, t⟩, h, e⟩ := p.parametrizes.image.ge (mem_range_self y)
  exact ⟨(x, ⟨t, h⟩), p.emb.injective ((p.wrapped _).trans e)⟩

lemma parametrization_inj : Injective p.parametrization :=
  fun z w e => includeClosed_inj (p.parametrizes.inj (includeClosed_mem z) (includeClosed_mem w)
    (by rw [← p.wrapped, ← p.wrapped, e]))

lemma parametrization_cont : Continuous p.parametrization :=
  p.emb.isEmbedding.continuous_iff.mpr (by
    rw [show p.coords ∘ p.parametrization = p.chart ∘ includeClosed from funext p.wrapped]
    exact p.parametrizes.cont.comp_continuous includeClosed_cont includeClosed_mem)

def homeo : ClosedCylinder ≃ₜ T.X :=
  p.parametrization_cont.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective p.parametrization ⟨p.parametrization_inj, p.onto⟩)

lemma homeo_read (z) : p.coords (p.homeo z) = p.chart (includeClosed z) := p.wrapped z

lemma lowerRegion_read (z : ClosedCylinder) (h : z.2.val ≤ lowerHeight) :
    p.coords (p.homeo z) = p.lowerChart (includeClosed z) :=
  (p.homeo_read _).trans (p.parametrizes.lowerRegion _ h).eq_of_nhds

lemma left_germ (x : Circle) :
    ∀ᶠ z in 𝓝 (x, (0 : Half)), p.homeo (z.1, ClosedBand.left z.2) =
      T.manifold.collar.map (p.innerBoundary z.1, z.2) := by
  filter_upwards [p.collar_germ x, (continuous_snd.subtype_val.sub
      (continuous_const (y := (1 : ℝ)))).continuousAt
        (Iic_mem_nhds (show innerHeight 0 < lowerHeight by rw [innerHeight_zero]; norm_num [lowerHeight]))]
    with z hz h
  exact p.emb.injective ((p.lowerRegion_read (z.1, ClosedBand.left z.2) h).trans hz)

lemma right_germ (x : Circle) :
    ∀ᶠ z in 𝓝 (x, (0 : Half)), p.homeo (z.1, ClosedBand.right z.2) =
      T.manifold.collar.map (p.outerBoundary z.1, z.2) := by
  have l : Tendsto (Prod.map id outerHeight) (𝓝 (x, 0)) (𝓝 (x, 1)) := by
    rw [← show outerHeight 0 = 1 from sub_zero _]
    exact (continuous_id.prodMap (continuous_const.sub continuous_subtype_val)).continuousAt
  filter_upwards [l.eventually (p.parametrizes.upper_germ x)] with z e
  apply p.emb.injective
  rw [homeo_read, show includeClosed (z.1, ClosedBand.right z.2) = (z.1, outerHeight z.2) from
    Prod.ext rfl (ClosedBand.right_apply _)]
  exact e.trans (p.upperChart_outerHeight ..)

lemma left (x) :
    p.homeo (x, ClosedBand.left 0) = T.manifold.collar.boundary (p.innerBoundary x) :=
  (p.left_germ x).self_of_nhds

lemma right (x) :
    p.homeo (x, ClosedBand.right 0) = T.manifold.collar.boundary (p.outerBoundary x) :=
  (p.right_germ x).self_of_nhds

lemma end_iff (x t) :
    p.homeo (x, t) ∈ range T.manifold.collar.boundary ↔ t = ClosedBand.left 0 ∨ t =
      ClosedBand.right 0 := by
  constructor
  · rintro ⟨z, e⟩
    rcases p.cover.ge (mem_univ z) with ⟨y,rfl⟩|⟨y,rfl⟩
    · exact Or.inl (congrArg Prod.snd (p.homeo.injective ((p.left y).trans e)).symm)
    exact Or.inr (congrArg Prod.snd (p.homeo.injective ((p.right y).trans e)).symm)
  rintro (rfl|rfl)
  · exact ⟨_, (p.left x).symm⟩
  exact ⟨_, (p.right x).symm⟩

lemma homeo_lock {all : Prop} (z) :
    Collars.CollarCoordinate.PreservesCollar all (Collars.Rounding.collarCoord
        (Cylinder.collar smoothCircle)) (Collars.Rounding.collarCoord T.manifold.collar) p.homeo
      z := by
  by_cases h : (Collars.Rounding.collarCoord (Cylinder.collar smoothCircle)).IsZero z
  · obtain ⟨y, rfl⟩ := (Collars.Rounding.collarCoord_hit ..).mp h
    apply Collars.Rounding.collarCoord_preservesCollar _ _ p.homeo.continuous.continuousAt
    rcases y with x|x
    · apply (IsOpenEmbedding.inl.prodMap IsOpenEmbedding.id).isOpenMap.nhds_le
        (x, (0 : Half))
      rw [mem_map]
      filter_upwards [p.left_germ x] with z e using ⟨_, p.left _, e⟩
    apply (IsOpenEmbedding.inr.prodMap IsOpenEmbedding.id).isOpenMap.nhds_le
      (x, (0 : Half))
    rw [mem_map]
    filter_upwards [p.right_germ x] with z e using ⟨_, p.right _, e⟩
  refine .away p.homeo.continuous.continuousAt h ?_
  obtain ⟨x, t⟩ := z
  rw [Collars.Rounding.collarCoord_hit, p.end_iff, ← Cylinder.mem_boundary_iff smoothCircle,
      ← Collars.Rounding.collarCoord_hit]
  exact h

def interiorMap := T.manifold.inner.pull (p.homeo ∘ Prod.map id ClosedBand.into) fun z => by
  rw [T.manifold.mem_inner_iff, comp_apply, Prod.map_apply, p.end_iff]
  exact not_or.mpr ((ClosedBand.mem_range_into _).mp (mem_range_self z.2))

lemma interiorMap_read (x t) :
    T.manifold.inner.f (p.interiorMap (x, t)) = p.homeo (x, ClosedBand.into t) :=
  T.manifold.inner.map_pull ..

lemma interiorMap_loc :
    (smoothCircle.prod openBand).atlas.LocalDiffeo T.manifold.inner.domain.atlas p.interiorMap := by
  intro z
  apply SmoothStructure.cancel_left (p.loc _)
    (p.emb.injective.comp T.manifold.inner.open_emb.injective)
  rw [show (p.coords ∘ T.manifold.inner.f) ∘ p.interiorMap = p.chart ∘ Prod.map id Subtype.val
    from funext fun u => (congrArg p.coords (p.interiorMap_read ..)).trans (p.homeo_read _)]
  exact (p.parametrizes.loc _ z.2.prop).comp (LocalDiffeoAt.prod (A := smoothCircle)
      localDiffeoAt_id
    (C := openBand) (D := R) (localDiffeo_val (-1) 1 _))

lemma ray_read (r : ClosedBand) (h : lowerHeight ≤ r.val) :
    ∀ᶠ z in 𝓝 (p.ray, r), p.coords (p.homeo z) = p.radialChart (includeClosed z) := by
  have l : Tendsto includeClosed (𝓝 (p.ray, r)) (𝓝[belowTop] (p.ray, r.val)) :=
    tendsto_nhdsWithin_iff.mpr ⟨includeClosed_cont.continuousAt, Eventually.of_forall fun z => z.2.prop.2⟩
  filter_upwards [l.eventually (p.parametrizes.radialSegment r ⟨h, r.prop.2⟩)] with z e using
    (p.homeo_read z).trans e

end AnnulusModel

end

end OAI.Geometry.Manifold.Surface.AnnulusParametrization
