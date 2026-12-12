import OAI.Geometry.Skein.WeightedTangle.ArcSubdivision.Refinement
import OAI.Geometry.Skein.WeightedTangle.PortAction.Boundaries

/-!
Local compression places disk charts inside chosen neighborhoods. Admissible seams and ends then
yield a family of arc cuts.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace Subdivision
open PortAction PortAction.ThroughStrand Crossing Manifold.Cutting

abbrev NonzeroWeight := {c : ℝ // c ≠ 0}

def side : Fin 2 ≃ Bool := finTwoEquiv

lemma spots_w : spots.w centralFrame.pt = standardFrame := by
  rw [TangleCategory.FramedPoints.w, dite_eq_left (show centralFrame.pt ∈
        spots.sites from Finset.mem_singleton_self _)]
  rfl

lemma spots_support {x} : spots.w x ≠ 0 ↔ x = centralFrame.pt := by
  refine (Set.ext_iff.mp (spot_support spots) x).trans ?_
  exact Finset.mem_singleton

lemma pullFrame_unitBoundary_end (b : Bool) :
    pullFrame DiskManifold (cylinderEnd b) (BoundaryFrame unitBoundary.signature) = spots.w := by
  cases b
  · exact Cylinder.point_plus_inl _ spots
  · exact Cylinder.point_plus_inr spots _

lemma seed_support {b x} :
    BoundaryFrame unitBoundary.signature (cylinderEnd b x) ≠ 0 ↔ x = centralFrame.pt :=
  ((localDiffeoAt_cylinderEnd _ _).same (congrFun (pullFrame_unitBoundary_end b) x)).symm.trans spots_support

lemma seed_chart (b : Bool) :
    pullFrame (Manifold.Collars.euclidean 2).toOpenManifold (cylinderEnd b ∘ centralFrame.chart)
      (BoundaryFrame unitBoundary.signature) 0 =
      .id ℝ Plane := by
  erw [← (LocalDiffeoAt.smoothAt centralFrame.chart_positive.regular).pullFrame_comp
      (localDiffeoAt_cylinderEnd _ _).smoothAt,
    pullFrame_unitBoundary_end, pullFrame_eq, FramedPoint.chart_zero, spots_w]
  exact centralFrame.chart_frame

def arcSite (c : NonzeroWeight) : WeightedTangle.Site Manifold.Collars.planeCylinder where
  boundary := unitBoundary.signature
  fiber := boundarySlice c.val unitBoundary.signature
  mergesWeights := (single_law _ _).mergesWeights
  count := 2
  port i := centralFrame.port (side i) c.val c.property
  injective_center := by
    intro i j e; dsimp only [comp_apply] at e
    rw [FramedPoint.port_center, FramedPoint.port_center, cylinderEnd_eq_iff] at e
    exact side.injective e.1
  marked i := by
    rw [FramedPoint.wt_port, FramedPoint.port_chart,(single_law _ _).focus]
    exact seed_chart (side i)
  covers := by
    intro d _
    by_cases e : d = c.val
    · subst d; rw [(single_law _ _).focus]
      apply cylinderBoundary_induction; intro b x hx
      obtain rfl := seed_support.mp hx
      exact ⟨side.symm b, rfl, by rw [FramedPoint.port_center, side.apply_symm_apply]⟩
    intro _ h; exact (h (congrFun ((single_law _ _).more d e) _)).elim
  realizable :=
    let k := (single_law c.val _).supportedAt verticalArc
    ⟨_, k.disjointWeights, k.finiteWeights⟩

lemma arcSite_one (c : NonzeroWeight) : SingleWeight c.val (arcSite c) :=
  (single_law _ _).more

def arc (c : NonzeroWeight) : RegularTangle (arcSite c) :=
  .withWeight (arcSite_one c) verticalArc

lemma arc_all (c : NonzeroWeight) : (arc c).all = verticalArc :=
  RegularTangle.all_withWeight (arcSite_one c) _

def arcModels : LocalModels where
  Key := NonzeroWeight
  chamber _ := Manifold.Collars.planeCylinder
  nonempty_interior _ := ⟨(centralFrame.pt, ⟨0, by constructor <;> norm_num⟩)⟩
  site := arcSite
  wire := arc

lemma arcSite_out (c : NonzeroWeight) (i : Fin 2) : ((arcSite c).port i).out = side i := rfl

lemma arcSite_wt (c : NonzeroWeight) (i : Fin 2) : ((arcSite c).port i).weight = c.val := rfl

lemma arcSite_chart (c : NonzeroWeight) (i : Fin 2) :
    ((arcSite c).port i).chart = cylinderEnd (side i) ∘ centralFrame.chart := rfl

lemma arc_center (c : NonzeroWeight) :
    (arc c).profile c.val = pullFrame (Inner Manifold.Collars.planeCylinder) Prod.fst spots.w := by
  rw [arc, RegularTangle.withWeight_w]
  exact congrArg Field.frame (Cylinder.ExtendedDecoration.act_through
      (Y := Manifold.Collars.planeDisk) (unphasedBoundary spots))

lemma arc_off (c : NonzeroWeight) : SupportedAt c.val (arc c).profile :=
  RegularTangle.withWeight_supportedAt (arcSite_one c) _

lemma arc_support (c : NonzeroWeight) (d : ℝ) (x : Manifold.Collars.DiskPoint × Band) :
    (arc c).profile d x ≠ 0 ↔ d = c.val ∧ x.1 = centralFrame.pt := by
  by_cases e : d = c.val
  · subst d; rw [arc_center, and_iff_right rfl, ← spots_support]
    erw [pullFrame_fst]
    constructor
    · exact fun h j => h (by rw [j]; rfl)
    · intro h j
      exact h (ContinuousLinearMap.ext fun v => DFunLike.congr_fun j (v, 0))
  rw [arc_off c d e, Pi.zero_apply]
  exact iff_of_false (fun h => h rfl) (fun h => e h.1)

lemma arc_weight (c : NonzeroWeight) (y : Band) :
    (arc c).profile c.val (centralFrame.pt, y) = standardFrame.comp (.fst ..) := by
  erw [arc_center, pullFrame_fst, spots_w]
  rfl

end Subdivision

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)

namespace ArcSubdivision
open Subdivision
open Cylinder (PlacementPiecewiseSmooth)
open PortAction _root_.CategoryTheory

variable {M : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {p : P}
  {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
  {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
  {A : ∀ q, RegularOp (t q) (s q)}
  {k g : SeamChart P M}

variable {R : LocalModels}

open Crossing Manifold.Cutting

private lemma exists_axial_compression {K : Set ℝ} (ck : IsCompact K) {U : Set ℝ} (u : U ∈ 𝓝 0) :
    ∃ f : Manifold.Collars.IncreasingDiffeo, f =ᶠ[𝓝 (0 : ℝ)] id ∧ MapsTo f K U := by
  obtain ⟨a, b, -, v, h⟩ := exists_Icc_mem_subset_of_mem_nhds u
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at v
  obtain ⟨la, lb⟩ := v
  obtain ⟨c, hc⟩ := (ck.insert a).bddBelow
  obtain ⟨d, hd⟩ := (ck.insert b).bddAbove
  obtain ⟨ac, ma, na⟩ := exists_between la
  obtain ⟨bd, mb, nb⟩ := exists_between lb
  have l : c < ac := (hc (mem_insert _ _)).trans_lt ma
  have r : bd < d := nb.trans_le (hd (mem_insert _ _))
  obtain ⟨f, fa, fb⟩ :=
    Manifold.Collars.IncreasingDiffeo.through (l.trans ((na.trans mb).trans r)) (la.trans lb)
  obtain ⟨g, ga, ge⟩ := f.splice' .refl l (fa.trans_lt ma)
  obtain ⟨k, ka, kb⟩ := g.splice' f r (by rw [ge _ (na.trans mb).le, fb]; exact nb)
  refine ⟨k, (eventually_mem_set.mpr (Icc_mem_nhds na mb)).mono (fun x hx =>
    (ka _ hx.2).trans (ge _ hx.1)), ?_⟩
  rw [← kb _ le_rfl] at fb
  rw [← ga _ le_rfl, ← ka _ (l.trans (na.trans mb)).le] at fa
  exact fun x hx => h ⟨fa.symm.trans_le (k.mono (hc (mem_insert_of_mem _ hx))),
    (k.mono (hd (mem_insert_of_mem _ hx))).trans_eq fb⟩

private lemma exists_local_compression {K : Set Plane} (ck : IsCompact K) {U : Set Plane}
    (u : U ∈ 𝓝 0) :
    ∃ f : Manifold.Collars.OrientedEmbedding (Manifold.Collars.euclidean 2)
      (Manifold.Collars.euclidean 2), f.f =ᶠ[𝓝 (0 : Plane)] id ∧ MapsTo f.f K U := by
  let e : Plane ≃L[ℝ] ℝ × ℝ := .ofFinrankEq
    (by erw [ArcSubdivision.disk.atlas.dim]; simp [Module.finrank_prod])
  have tend := e.continuous.tendsto 0
  rw [map_zero, nhds_prod_eq] at tend
  obtain ⟨i, ni, j, nj, sub⟩ := mem_nhds_prod_iff.mp
    (show e.symm ⁻¹' U ∈ 𝓝 (0, 0) from (e.symm.continuous.tendsto 0)
      (by rwa [map_zero]))
  obtain ⟨g, hg, mg⟩ := exists_axial_compression (ck.image e.continuous.fst) ni
  obtain ⟨k, hk, mk⟩ := exists_axial_compression (ck.image e.continuous.snd) nj
  let f (l r : Manifold.Collars.IncreasingDiffeo) := e.symm ∘ Prod.map l r ∘ e
  have near : f g k =ᶠ[𝓝 0] id := by
    filter_upwards [tend.fst.eventually hg, tend.snd.eventually hk] with x hx tx
    exact (congrArg e.symm (show _ = e x from Prod.ext hx tx)).trans (e.symm_apply_apply x)
  have hsmooth (l r : Manifold.Collars.IncreasingDiffeo) (x : Plane) :
      SmoothAt ArcSubdivision.disk ArcSubdivision.disk (f l r) x :=
    (smoothAt_self_iff ..).mpr (.of_forall fun _ =>
      (e.symm.contDiff.comp ((l.smooth.prodMap r.smooth).comp e.contDiff)).contDiffAt)

  have left : LeftInverse (f g.symm k.symm) (f g k) := by
    intro x
    simp only [f, Function.comp_apply, e.apply_symm_apply]
    exact (congrArg e.symm (show _ = e x from Prod.ext (g.left _) (k.left _))).trans
      (e.symm_apply_apply x)
  have pos :
      Manifold.Orientation.PreservesOrientation transverseOrientation transverseOrientation
        (f g k) := by
    refine (((Manifold.Orientation.PreservesOrientation.identity transverseOrientation).pointwise
          (0 : Plane)).germ near.symm).everywhere ?_
      (inferInstanceAs (PreconnectedSpace Plane))
    intro x
    refine (hsmooth g k x).localDiffeoAt_inj ?_ rfl
    have d := (hsmooth g.symm k.symm _).d_comp (hsmooth g k x)
    rw [show f g.symm k.symm ∘ f g k = id from funext left, d_id] at d
    exact LeftInverse.injective (fun v => DFunLike.congr_fun d.symm v)
  exact ⟨⟨_, pos, left.injective⟩, near,
    fun x hx => sub ⟨mg (mem_image_of_mem _ hx), mk (mem_image_of_mem _ hx)⟩⟩

open PortAction.ThroughStrand

structure DiskChart where
  loc : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk (Manifold.Collars.euclidean 2)
  patch : loc.f ∘ centralFrame.chart =ᶠ[𝓝 (0 : Plane)] id
  derivative_eq : derivAt DiskManifold ArcSubdivision.disk loc.f centralFrame.pt = Crossing.standardFrame

lemma diskChart {U : Set Plane} (u : U ∈ 𝓝 0) :
    ∃ g : DiskChart, range g.loc.f ⊆ U := by
  have ct := continuous_iff_continuousAt.mpr
    (fun x => (LocalDiffeoAt.smoothAt (centralFrame.value_positive.regular x)).continuous)
  obtain ⟨f, eq, sub⟩ := exists_local_compression ((isCompact_closedBall (0 : Plane) 1).image ct) u
  let h :
      Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk
        (Manifold.Collars.euclidean 2) := {
    f := centralFrame.value ∘ Subtype.val
    preservesOrientation := oval_positive.comp centralFrame.value_positive
    inj := fun _ _ e => Subtype.ext ((sub_left_inj (G := Plane)).mp (centralFrame.bijective.1 e)) }
  have zero : h.f centralFrame.pt = 0 := by
    change centralFrame.frame (centralFrame.y - _) = 0; simp
  refine ⟨⟨h.comp f, ?_, ?_⟩, range_subset_iff.mpr fun x =>
    sub (mem_image_of_mem _ (Metric.ball_subset_closedBall x.prop))⟩
  · filter_upwards [centralFrame.chart_germ, eq] with x e g
    change f.f (centralFrame.value ((centralFrame.chart x).val)) = x
    dsimp only [Function.comp_apply] at e
    rw [e, centralFrame.value_affineChart]; exact g
  · have j :=
      (LocalDiffeoAt.smoothAt (f.preservesOrientation.regular _)).d_comp
        (LocalDiffeoAt.smoothAt (h.preservesOrientation.regular centralFrame.pt))
    erw [zero, d_congr (A := ArcSubdivision.disk) (B := ArcSubdivision.disk) eq, d_id,
        (LocalDiffeoAt.smoothAt (centralFrame.value_positive.regular _)).d_comp
      (oval_here _).smoothAt, d_oval, FramedPoint.d_value] at j
    exact j

namespace DiskChart

variable (g : DiskChart)

def ambientEmbedding (y : Manifold.Collars.DiskPoint × Band) : PortCoordinates :=
  (g.loc.f y.1, y.2.val)

lemma center : g.loc.f centralFrame.pt = 0 := by
  rw [← centralFrame.chart_zero]
  exact g.patch.eq_of_nhds

lemma center_ambientEmbedding (t : Band) :
    g.ambientEmbedding (centralFrame.pt, t) = axisPoint t.val :=
  Prod.ext g.center rfl

lemma pos :
    Manifold.Orientation.PreservesOrientation Manifold.Collars.planeCylinder.inside.orientation
      ambientOrientation g.ambientEmbedding := by
  change Manifold.Orientation.PreservesOrientation (Manifold.Orientation.withBand _) _ _
  rw [Manifold.Orientation.withBand_eq]
  exact g.loc.preservesOrientation.prod Manifold.Orientation.positive_band_val

lemma localDiffeoAt (y) :
    LocalDiffeoAt (Inner Manifold.Collars.planeCylinder) PortSpace g.ambientEmbedding y :=
  g.pos.regular y

lemma inj : Injective g.ambientEmbedding := g.loc.inj.prodMap Subtype.val_injective

lemma ambientEmbedding_arc (c : NonzeroWeight) (d : ℝ) :
    pullFrame (B := PortSpace) (Inner Manifold.Collars.planeCylinder) g.ambientEmbedding
      (weightedAxis c.val d) = (arc c).profile d := by
  by_cases e : d = c.val
  · subst d
    funext y
    rw [weightedAxis, ite_eq_left rfl, pullFrame_eq]
    by_cases e : y.1 = centralFrame.pt
    · obtain ⟨x, t⟩ := y; change x = _ at e; subst x
      have h :=
        (smoothAt_fst (A := ArcSubdivision.disk) (B := LineM)).d_comp
          (g.localDiffeoAt (centralFrame.pt, t)).smoothAt
      have j := (LocalDiffeoAt.smoothAt (g.loc.preservesOrientation.regular _)).d_comp
        (smoothAt_fst (A := DiskManifold) (B := openBand) (z := ((centralFrame.pt, t) : (Inner Manifold.Collars.planeCylinder).X)))
      erw [d_fst] at h
      erw [show ((centralFrame.pt, t).1) = centralFrame.pt from rfl, g.derivative_eq, d_fst] at j
      rw [arc_weight, span_axis g.center]
      exact h.symm.trans j
    have nz : (g.ambientEmbedding y).1 ≠ 0 := fun k => e (g.loc.inj (k.trans g.center.symm))
    rw [not_not.mp (mt axis_support.mp nz), not_not.mp (mt (arc_support c _ y).mp (fun h => e h.2))]
    rfl
  rw [arc_off c d e, weightedAxis, ite_eq_right (Ne.symm e)]
  rfl

lemma endcap (c : NonzeroWeight) (i : Fin 2) (p : P) :
    ∀ᶠ z in halfGerm p,
      g.ambientEmbedding (((arcSite c).port i).half z.2) =
        translateHeight (ArcLocus.endpoint (Subdivision.side i))
          (inc (Subdivision.side i) z.2) := by
  have t : Tendsto (fun z => z.2.1) (halfGerm p) (𝓝 0) := tendsto_fst.comp tendsto_snd
  filter_upwards [t.eventually g.patch] with z h
  rw [Port.half, arcSite_chart, Function.comp_apply]
  cases Subdivision.side i
  · erw [Cylinder.cylinder_rise_inl]
    exact Prod.ext h (sub_eq_add_neg _ _)
  · erw [Cylinder.cylinder_rise_inr]
    exact Prod.ext h (by change -(z.2.2.val - 1) = -z.2.2.val + 1; ring)

end DiskChart

lemma plot_placement {X : Manifold.Collars.OrientedManifold 3}
    (b : P → Manifold.Collars.OrientedEmbedding Manifold.Collars.planeCylinder.inside X)
    (f : ChartFamily P X) (g : DiskChart) {K : Set PortCoordinates} (ck : IsCompact K)
    (sub : range g.ambientEmbedding ⊆ K)
    (pp : ∀ p y, y ∈ K → PlotAt PortSpace X.toOpenManifold f p y)
    (eq : ∀ p, (b p).f = f p ∘ g.ambientEmbedding) : PlacementPiecewiseSmooth b := by
  apply Cylinder.plotFilter_iff.mpr
  let := isCompact_iff_compactSpace.mp P.cell.compact
  filter_upwards [PlotAt.assembled (isCompact_univ.prod ck) (fun _ m => pp _ _ m.2)]
    with s h e ht
  obtain ⟨ρ, hρ, r, hr, ee⟩ := ht.factor
  rw [ee]
  suffices w : Cylinder.PlacementFamily (vec P.E) s.v (b ∘ s.i ∘ ρ) from w.reparam hr
  rintro ⟨x, y⟩ hx
  have j :=
    (h (s.i ⟨x, hx⟩, g.ambientEmbedding y) ⟨trivial, sub (mem_range_self y)⟩).smoothGermOn hx ρ hρ
  simp only [Function.comp_apply, eq]
  exact SmoothGermWithin.comp (A := (vec P.E).prod (Inner Manifold.Collars.planeCylinder))
    (B := (vec P.E).prod PortSpace)
    (f := fun z => (z.1, g.ambientEmbedding z.2)) (g := fun z => f (s.i (ρ z.1)) z.2)
    j (by
      exact (smoothAt_fst.pair ((g.localDiffeoAt y).smoothAt.comp (C := PortSpace)
            (g := g.ambientEmbedding)
        (smoothAt_snd (A := vec P.E) (B := Inner Manifold.Collars.planeCylinder) (z := (x, y))))).smoothGermWithin)
    hx self_mem_nhdsWithin

variable {X : Manifold.Collars.OrientedManifold 3}
namespace ArcLocus

variable {D : ArcLocus P X} {T : Set (ArcGerm P X)}

structure RealizedArcs (D : ArcLocus P X) (T : Set (ArcGerm P X)) (r : Q ⟶ P) where
  idx : Index arcModels
  place : idx.J → Q → Manifold.Collars.OrientedEmbedding Manifold.Collars.planeCylinder.inside X
  plot : ∀ j, PlacementPiecewiseSmooth (place j)
  disjoint_ranges : ∀ q, Pairwise fun i j => Disjoint (range (place i q).f) (range (place j q).f)
  isAdapted : ∀ j q x, (r q, (place j q).f x) ∈ D.admissibleRegion
  read : ∀ j q d,
    pullFrame (Inner Manifold.Collars.planeCylinder) (place j q).f (D.profile (r q) d) = (arc (idx.key j)).profile d
  tag : idx.J → Bool → ArcGerm P X
  mem : ∀ j b, tag j b ∈ T
  color : ∀ j b, (tag j b).weight = (idx.key j).val
  side : ∀ j b, b ∈ (tag j b).sides
  catches : ∀ j q (i : Fin 2), ∀ᶠ z in halfGerm q,
    (place j z.1).f (((arcSite (idx.key j)).port i).half z.2) =
      (tag j (Subdivision.side i)).chart (r z.1) (inc (Subdivision.side i) z.2)
  incident : ∀ k ∈ T, ∀ b ∈ k.sides, ∃ j, tag j b = k
  cover : ∀ q x, (r q, x) ∈ D.support → x ∈ mark T (r q) ∨ ∃ j, x ∈ range (place j q).f

namespace ArcPartition

variable (N : D.ArcPartition T p)

def index : Index arcModels where
  J := N.net
  fin := N.finite
  key j := ⟨j.val.weight, by
    rw [← j.val.color false]
    exact (N.admissible.good _ (j.val.mem false)).nz⟩

include N in
theorem realizedArcs : ∃ U ∈ 𝓝 p, ∀ {Q : Topology.Prism} (r : Q ⟶ P),
    (∀ q, r q ∈ U) → Nonempty (RealizedArcs D T r) := by
  have cusp : ∀ᶠ q in 𝓝 p, ∀ s ∈ N.net, ∀ b,
      ∀ᶠ z in 𝓝 (q, axisPoint (endpoint b)),
        s.chart z.1 z.2 = (s.tag b).chart z.1 (translateHeight (-endpoint b) z.2) :=
    (eventually_all_finite N.finite).mpr fun s _ =>
      eventually_all.mpr fun b =>
        (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
          (eventually_eventually_nhds.mpr (s.cusp b))
  have pp : ∀ᶠ z in 𝓝 (p, (0 : Plane)), ∀ s ∈ N.net, ∀ t ∈ ClosedBand,
      PlotAt PortSpace X.toOpenManifold s.chart z.1 (z.2, t) :=
    (eventually_all_finite N.finite).mpr fun s m => uniform isCompact_Icc fun t ht =>
      ((continuous_fst.fst.prodMk (continuous_fst.snd.prodMk
        continuous_snd)).continuousAt (x := ((p, (0 : Plane)), t))).eventually
        ((N.eventually_oriented m ht).mono fun _ h => h.1.plot)
  obtain ⟨v, nv, L, nL, hpp⟩ := mem_nhds_prod_iff.mp pp
  obtain ⟨W, nW, sl⟩ := N.sleeves
  obtain ⟨a, na, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem nL nW)
  obtain ⟨g, hg⟩ := diskChart (Metric.closedBall_mem_nhds (0 : Plane) na)

  refine ⟨_, inter_mem cusp (inter_mem nv sl), ?_⟩
  intro Q r hr
  have ok (q) : N.Sleeves W (r q) := (hr q).2.2
  have small (x) : g.ambientEmbedding x ∈ W ×ˢ Band :=
    ⟨(sub (hg (mem_range_self x.1))).2, x.2.prop⟩
  let site (j : N.net) (q : Q) :
      Manifold.Collars.OrientedEmbedding Manifold.Collars.planeCylinder.inside X := {
    f := j.val.chart (r q) ∘ g.ambientEmbedding
    preservesOrientation := Manifold.Orientation.positive_of fun x => (g.pos.pointwise x).comp
      ((ok q).isAdapted _ j.prop _ (small x)).1.pos
    inj := fun x y e => g.inj
      ((ok q).pair _ j.prop _ j.prop _ (small x) _ (small y) e).2 }
  refine ⟨{
    idx := N.index
    place := site
    plot := ?_
    disjoint_ranges := ?_
    isAdapted := fun j q x => ((ok q).isAdapted _ j.prop _ (small x)).2.1
    read := ?_
    tag := fun j => j.val.tag
    mem := fun j => j.val.mem
    color := fun j => j.val.color
    side := fun j => j.val.side_mem
    catches := ?_
    incident := ?_
    cover := ?_
  }⟩
  · intro j
    exact plot_placement _ (fun q => j.val.chart (r q)) g
      ((isCompact_closedBall (0 : Plane) a).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
      (range_subset_iff.mpr fun x =>
        ⟨hg (mem_range_self x.1), Ioo_subset_Icc_self x.2.prop⟩)
      (fun q y m => PlotAt.reindex r
        (hpp (a := (r q, y.1)) ⟨(hr q).2.1, (sub m.1).1⟩ _ j.prop _ m.2)) (fun _ => rfl)
  · intro q i j ne
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact ne (Subtype.ext ((ok q).pair _ i.prop _ j.prop _ (small x) _ (small y) e.symm).1)
  · intro j q d
    rw [← g.ambientEmbedding_arc]
    funext x
    obtain ⟨b, w⟩ := (ok q).isAdapted _ j.prop _ (small x)
    exact ((g.localDiffeoAt x).smoothAt.pullFrame_comp b.localDiffeoAt.smoothAt _).symm.trans
      (pullFrame_mono (w.2.1 d))

  · intro j q i
    let b := Subdivision.side i
    have l :=
      (regularTransition_translateHeight (p := r q) (t := 0) (endpoint b)).plot.tendsto_graph
    rw [translateHeight_axisPoint, zero_add] at l
    filter_upwards [((halfGerm_reindex r).eventually ((halfGerm_inc (r q) b).eventually
      (l.eventually ((hr q).1 _ j.prop b)))), g.endcap (N.index.key j) i q] with z h e
    exact (congrArg (j.val.chart (r z.1)) e).trans
      (h.trans (congrArg _ (translateHeight_back _ _)))
  · intro k m b h
    obtain ⟨s, n, e⟩ := N.incident m h
    exact ⟨⟨s, n⟩, e⟩
  · intro q x hx
    rcases (ok q).cover x hx with m | ⟨s,n,t,h,e⟩
    · exact Or.inl m
    right
    exact ⟨⟨s, n⟩, (centralFrame.pt, ⟨t, h⟩),
      (congrArg (s.chart (r q)) (g.center_ambientEmbedding _)).trans e⟩

end ArcPartition
end ArcLocus

variable {V : Neighborhood P M} {r : Q ⟶ P} {q : Q} {T : Set (ArcGerm P X)}
  {τ : ArcGerm P X} {B : DoubledChamber M X}

variable (B A) in
structure MeetsSeam (p : P) (τ : ArcGerm P X) (k : SeamChart P M) : Prop where
  admissibleSeam : AdmissibleSeam (down A) p k
  color : τ.weight = k.weight
  spur : uncurry τ.chart =ᶠ[𝓝 (p, (0 : PortCoordinates))] Function.uncurry fun q => B.e.f ∘ k.chart q
  sides (b) : b ∈ τ.sides ↔ InExterior (down A) p k.chart b

lemma MeetsSeam.center (h : MeetsSeam A B p τ k) : τ.center p = B.e.f (k.center p) :=
  h.spur.eq_of_nhds

variable (B A) in
def AdmissibleEnd (p : P) (τ : ArcGerm P X) :=
  (∃ k, MeetsSeam A B p τ k) ∨
  ∃ u, IsPortSection s u ∧ τ = portSlot B (down A) p u

variable (B A) in
structure AdmissibleEnds (p : P) (T : Set (ArcGerm P X)) : Prop where
  admissible : ∀ τ ∈ T, AdmissibleEnd A B p τ
  ports : ∀ u, IsPortSection s u → portSlot B (down A) p u ∈ T

namespace ArcLocus.RealizedArcs

variable (S : RealizedArcs (arcLocus B (down A) V) T r)

lemma sub (j q) : range (S.place j q).f ⊆ range B.e.f := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, -, e⟩ := S.isAdapted j q x
  exact ⟨z.2, congrArg Prod.snd e⟩

lemma nonempty (j : S.idx.J) : Nonempty M.inside.X := by
  obtain ⟨x⟩ := arcModels.nonempty_interior (S.idx.key j)
  obtain ⟨y, -⟩ := S.sub j ⟨_, Q.cell.nonempty.choose_spec⟩ (mem_range_self x)
  exact ⟨y⟩

def placements : ArcPlacements arcModels Q M where
  idx := S.idx
  site j q := haveI := S.nonempty j; factorPlacement _ _ (S.sub j q)

lemma jet (j q x) : B.e.f ((S.placements.site j q).f x) = (S.place j q).f x :=
  haveI := S.nonempty j; factorPlacement_f (S.sub j q) x

lemma region (q) (x) (h : x ∈ S.placements.region q) :
    (r q, x) ∈ V ∧ x ∈ Exterior (down A (r q)).placements := by
  obtain ⟨j, y, rfl⟩ := mem_iUnion.mp h
  obtain ⟨z, m, e⟩ := S.isAdapted j q y
  obtain rfl := ((injective_id.prodMap B.e.inj) (a₂ := (r q, (S.placements.site j q).f y))
    (e.trans (Prod.ext rfl (S.jet j q y).symm)))
  exact m

lemma disjointPlacement : S.placements.DisjointPlacement (fun q => down A (r q)) where
  exterior q x h := (S.region q x h).2
  disjoint_ranges q i j n := disjoint_left.mpr (by
    rintro x ⟨y, rfl⟩ ⟨z, e⟩
    exact disjoint_left.mp (S.disjoint_ranges q n) (mem_range_self y)
      ⟨z,by rw [← S.jet,← S.jet,e]⟩)
  plot j := haveI := S.nonempty j; factorPlacement_plot (S.plot j) (.const B.e) (S.sub j)
  read j q d := by
    rw [← pushFrame_back B.e ((down A (r q)).profile d)]
    funext x
    erw [(place_here _ x).smoothAt.pullFrame_comp (place_here B.e _).smoothAt,
      show B.e.f ∘ (S.placements.site j q).f = _ from funext (S.jet j q)]
    exact congrFun (S.read j q d) x

lemma meetsSeam (j) (i : Fin 2) (h : MeetsSeam A B (r q) (S.tag j (Subdivision.side i)) k) :
    S.placements.MeetsSeam q (k.res r) (Subdivision.side i) j i := by
  refine ⟨(S.color _ _).symm.trans h.color, rfl, ?_⟩
  filter_upwards [S.catches j q i, (halfGerm_reindex r).eventually
    ((halfGerm_inc (r q) (Subdivision.side i)).eventually h.spur)] with z e t
  exact B.e.inj ((S.jet _ _ _).trans (e.trans t))

lemma locked (m : τ ∈ T) (h : MeetsSeam A B (r q) τ k) :
    S.placements.Matched (fun q => down A (r q)) q (k.res r) := by
  refine ⟨h.admissibleSeam.res r, ?_⟩
  intro b u
  obtain ⟨i, rfl⟩ := Subdivision.side.surjective b
  obtain ⟨j, rfl⟩ := S.incident _ m _ ((h.sides _).mpr ((h.admissibleSeam.inExterior_res r _).mp u))
  exact ⟨j, i, S.meetsSeam j i h⟩

lemma matchesPort (a : RegularOpPlot A) (j) (i : Fin 2) {u} (t : IsPortSection s u)
    (h : S.tag j (Subdivision.side i) = portSlot B (down A) (r q) u) :
    S.placements.MatchesPort q (fun q => u (r q)) j i := by
  have d : Subdivision.side i = (u (r q)).out := ((h ▸ S.side j _) :
    Subdivision.side i ∈ (portSlot B (down A) (r q) u).sides).1
  refine ⟨(S.color _ _).symm.trans (congrArg ArcGerm.weight h), d, ?_⟩
  filter_upwards [S.catches j q i] with z e
  rw [h, d, ((t.plot a.cod).1 _ (r z.1)).2] at e
  exact B.e.inj ((S.jet _ _ _).trans (e.trans (B.collarChart_inc _ _)))

lemma finds {x} (l : WeightedSupport (down A (r q)) x) (n : x ∉ S.placements.region q) :
    B.e.f x ∈ mark T (r q) := by
  refine (S.cover q _ ((weightedSupport_in B _).mpr l)).resolve_right ?_
  rintro ⟨j, y, e⟩
  exact n (B.e.inj ((S.jet _ _ _).trans e) ▸ S.placements.region_mem j q y)

lemma perfect (a : RegularOpPlot A) (h : ∀ q, AdmissibleEnds A B (r q) T) :
    S.placements.Complete (fun q => down A (r q)) where
  toDisjointPlacement := S.disjointPlacement
  weightedSupport q x l n := by
    obtain ⟨τ, m, e⟩ := S.finds l n
    rcases (h q).admissible τ m with ⟨k,u⟩|⟨v,-,rfl⟩
    · exact ⟨_, S.locked m u, B.e.inj (u.center.symm.trans e)⟩
    exact (B.edge_away _ ⟨x, e.symm.trans (portSlot_center ..)⟩).elim

  fill q v w z := by
    obtain ⟨u, t, rfl⟩ := w.source a.cod r
    obtain ⟨i, e⟩ := Subdivision.side.surjective (u (r q)).out
    obtain ⟨j, f⟩ := S.incident _ ((h q).ports u t) (Subdivision.side i)
      ⟨e, (outsideInputs_res a r t q).mp z⟩
    exact ⟨j, i, S.matchesPort a j i t f⟩
  ends q j i := by
    have m := S.mem j (Subdivision.side i)
    rcases (h q).admissible _ m with ⟨k,u⟩|⟨v,t,e⟩
    · exact Or.inr ⟨_, _, S.locked m u, S.meetsSeam j i u⟩
    exact Or.inl ⟨_, t.reindex r, S.matchesPort a j i t e⟩

include S in
theorem exists_arcCuts [Finite I] (a : RegularOpPlot A) (h : ∀ q, AdmissibleEnds A B (r q) T) :
    ∃ D : Subdivision.CutFamily arcModels (fun q => A (r q)),
      (∀ q x, x ∈ (arcPlacements D).region q → (r q, x) ∈ V) ∧
      (∀ q τ k, τ ∈ T → MeetsSeam A B (r q) τ k → CutSeam D q (k.res r)) ∧
      (∀ q x, x ∈ marks D q → B.e.f x ∈ mark T (r q)) := by
  obtain ⟨D, e⟩ := present (a.reindex r) (S.perfect a h)
  refine ⟨D, by rw [e]; exact fun q x m => (S.region q x m).1, ?_, ?_⟩
  · simp only [cutSeam_lock, e]; exact fun _ _ _ => S.locked
  intro q x m
  rw [marks_iff, e] at m
  exact S.finds m.1 m.2

end ArcLocus.RealizedArcs
end ArcSubdivision

end

end OAI.Geometry.Skein.WeightedTangle
