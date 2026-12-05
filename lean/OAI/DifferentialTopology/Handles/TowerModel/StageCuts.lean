module

public import OAI.DifferentialTopology.Handles.TowerModel.NormalCoordinates

/-! Construction of the torus cut corresponding to a single framed stage. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.TowerModel
open GeometricTopology (CircleHomeomorphism SquareBoundary CompactGraph Plane)
open GeometricTopology.TorusSubdivision
open GeometricTopology.TorusEmbedding (circleEquiv squareHomeomorph radialPoint TorusParametrization UnitCircle circleCoord polarPoint)
open GeometricTopology.TorusCompression (AdmitsAngularControl HasPlugs Cut attachingImage)
open GeometricTopology.TorusInsertion
open scoped ContDiff

variable {δ ρ : ℝ}
variable (t : FramedSurface)
abbrev outletFraming : angleMaps t.sites := fun p r => t.outletRotation (p, r)
abbrev scaledOutlet (δ : ℝ) (i : t.Outlet) : complexTwoSpace → complexTwoSpace := fun z => (t.outgoingBoundary i).chart ((1-δ) • z.1, z.2)
variable (s : ValidScales δ ρ)

lemma scaledOutlet_attachingRegion (d : δ<1) (i : t.Outlet) (x : SquareBoundary) (z : ℂ)
    (u :‖z‖ ≤ 1) :
  boundaryChart t δ (childChart s (outletFraming t) i x z) =
     scaledOutlet t δ i ((circleEquiv x).val, ρ • z) := by
 let g := childChart s (outletFraming t) i x z
 let V := planeRotation (t.outletRotation i (circleEquiv x)) z
 obtain ⟨q, f⟩ := leaves_out s i.2 x ((wheel_norm (t.outletRotation i (circleEquiv x)) z).trans_le u)
 have w : g.1 = t.sites.torusInclusion i.1 (i.2.permute (circleEquiv x, circleParam (ρ*V.re))) :=
   congrArg (t.sites.torusInclusion _) q
 have e : δ • interpolateSquare (interpolationCoefficient t.sites g.1) (circlePoint g.2) = Handles.toComplex (i.2.signedDistance δ) (ρ*V.im) := by
   rw[coefficient_eq_one _ (candle_in s (outletFraming t) u i x), interpolateSquare_one_boundary]
   exact f

 apply congrArg t.chart
 change (_, _) = _
 have m : 0<1-δ := sub_pos.mpr d

 change (g.1, δ • interpolateSquare (interpolationCoefficient t.sites g.1) (circlePoint g.2)) = t.sites.outletChart _ _ (t.outletRotation i) ((1-δ) • ((circleEquiv x : unitCircle) : ℂ), ρ • z)
 rw[e, w]
 simp only [V, HandleSites.outletChart, comp_apply, rotateNormal, radialDirection_smul m, map_smul, TorusFactor.outletCoordinates,
     Complex.smul_re, Complex.smul_im, smul_eq_mul, Prod.map_apply, id_eq,
     norm_smul_of_nonneg m.le (circleEquiv x : unitCircle).val]
 erw [radialDirection_at]
 simp

structure StageChart (t : FramedSurface) (p : TorusParametrization) (s : ValidScales δ ρ)
    (f : t.Outlet → TorusParametrization) where
  regularChart : RegularChart t δ
  agreesAtBase : CollarAgreement p t.attachingBoundary.chart δ
  second i : CollarAgreement (f i) (scaledOutlet t δ i) ρ

variable {t} {p : TorusParametrization} {s} {f : t.Outlet → TorusParametrization}
abbrev stageModel (t : FramedSurface) (s : ValidScales δ ρ) :=
    attachingMaps s (outletFraming t) angularReparametrization

namespace StageChart
variable (c : StageChart t p s f)

lemma outlet_mem_normalDomain (x i z) (d :‖z‖ ≤ 1) :
    childChart s (outletFraming t) i x z ∈ normalDomain t.sites := ⟨Or.inr (candle_in _ _ d _ _), trivial⟩

include c in
lemma retract (i x z) (d :‖z‖ ≤ 1) :
   f i (circleCoord (circleEquiv x), z) = boundaryChart t δ (childChart s (outletFraming t) i x z) := by
  rw[fits (c.second i) (circleEquiv x).prop d, scaledOutlet_attachingRegion _ s c.regularChart.lt_one i x z d]

lemma exists_outlet_coordinates {i : t.Outlet} {v} (d : v ∈ attachingImage (f i)) :
    ∃ x z,‖z‖ ≤ 1 ∧ v = f i (circleCoord (circleEquiv x), z) := by
   obtain ⟨⟨w, z⟩, ⟨b, g⟩, rfl⟩ := d
   exact ⟨circleEquiv.symm ⟨_, b⟩, z, mem_closedBall_zero_iff.mp g, by rw[circleEquiv.apply_symm_apply]⟩
include c
lemma retract_base (i) : attachingImage (f i) ⊆ lateralSurface t δ := by
   intro y d
   obtain ⟨x, z, g, rfl⟩ := exists_outlet_coordinates d
   exact ⟨_, outlet_mem_normalDomain x i _ g, (c.retract i x z g).symm⟩

lemma inlet_outlet_disjoint (i) : Disjoint (attachingImage p) (attachingImage (f i)) := by
 rw [←image_inlet c.agreesAtBase, disjoint_left]
 rintro _ ⟨y, d, rfl⟩ m
 obtain ⟨x, z, g, e⟩ := exists_outlet_coordinates m
 obtain v := c.regularChart.injOn_normalChart
    (show y ∈ _ from ⟨t.sites.boundary_subset_surface d.1, d.2⟩)
    (normalCircle_sub _ (outlet_mem_normalDomain _ _ _ g)) (e.trans (c.retract i x z g))
 exact child_notMem_boundary s _ g ⟨image_mono t.sites.unitCircle_subset_puncturedDisk (congrArg Prod.fst v ▸ d.1), trivial⟩

lemma pairwise_disjoint_outlets : Pairwise (Disjoint on attachingImage ∘ f) := by
  intro i j n
  rw[onFun, disjoint_left]
  intro _ d e
  obtain ⟨x, z, g, rfl⟩ := exists_outlet_coordinates d
  obtain ⟨u, y, b, h⟩ := exists_outlet_coordinates e
  rw[c.retract _ _ _ g, c.retract _ _ _ b] at h
  exact n (candle_thin s _ g b (c.regularChart.injOn_boundaryChart (outlet_mem_normalDomain _ _ _ g) (outlet_mem_normalDomain _ _ _ b) h)).1

omit c

lemma inlet_mem_boundary (x y) :
   (stageModel t s).outerMap x y ∈ (stageModel t s).boundarySet :=
   base_lip s (outletFraming t) angularReparametrization ⟨⟨_, t.sites.unitCircle_subset_puncturedDisk (circleEquiv x).prop, rfl⟩, trivial⟩

lemma outlet_mem_boundary (x y i) :
   (stageModel t s).innerMaps i x y ∈ (stageModel t s).boundarySet := by
   have j : ‖circleCoord (circleEquiv y)‖= 1 := GeometricTopology.TorusEmbedding.circleCoord_norm _
   refine ⟨outlet_mem_normalDomain _ _ _ j.le, fun g =>?_⟩
   obtain ⟨k, w, z, d, e⟩ := mem_iUnion.mp g

   exact d.ne ((candle_thin s _ d.le j.le e).2.2 ▸ j)

lemma stageModel_sub : (stageModel t s).boundarySet ⊆ normalDomain t.sites := sdiff_subset

end StageChart

abbrev boundaryImage (t : FramedSurface) (s : ValidScales δ ρ) :=
    boundaryChart t δ '' (stageModel t s).boundarySet

def UntwistedOutlets (t : FramedSurface) (u : Prop) : Prop :=∀ i : t.Outlet,
    (i.2 = TorusFactor.second ∨ u) → t.outletRotation i = 1

theorem model_has_extensions {u : Prop} (d : UntwistedOutlets t u) :
   GeometricTopology.TiltData (stageModel t s) u := exists_filling s (outletFraming t)
    (fun _ => d (_, TorusFactor.second) (Or.inl rfl))
    (fun p => continuous_iff_continuousAt.mpr fun x =>
       (t.smoothTwists _ p.prop TorusFactor.first x).continuousAt)
     u (fun w p => d (p, TorusFactor.first) (Or.inr w)) _

def realizedCut {u : Prop} (c : StageChart t p s f) (d : UntwistedOutlets t u) : Cut p t.Outlet where
   K := thickenedImage t δ
   childEmbeddings := f
   compact := c.regularChart.compact_neighborhood
   boundary := boundaryImage t s
   boundary_subset := (image_mono StageChart.stageModel_sub).trans (lateral_subset_neighborhood t δ)
   compact_boundary := by
     obtain ⟨C, l,-⟩ := (model_has_extensions (s := s) d).exists_exactReplacement
     exact l.exists_marked_correspondence.choose.ran_compact.image_of_continuousOn (c.regularChart.continuousOn_boundaryChart.mono StageChart.stageModel_sub)
   attachment_subset := roots_subset_neighborhood c.agreesAtBase
   final_le i := (c.retract_base i).trans (lateral_subset_neighborhood ..)
   flavor := c.inlet_outlet_disjoint
   disjoint_roots := c.pairwise_disjoint_outlets

/-- Radial extension of the boundary coordinates. -/
def radialExpansion (C : HandleSites) (v : boundaryProduct C×ℝ) : C.ambientSurface×Plane :=
    (v.1.1, v.2 • circlePoint v.1.2)

lemma radialExpansion_cont (C : HandleSites) : Continuous
    (radialExpansion C) := by unfold radialExpansion; fun_prop
lemma radialExpansion_mem (C : HandleSites) : MapsTo (radialExpansion C) (normalDomain C ×ˢ GeometricTopology.upperHalfInterval) (unitNeighborhood C) := fun _ u =>
    ⟨u.1.1, mem_closedBall_zero_iff.mpr (by
     dsimp[radialExpansion]; rw[norm_smul_of_nonneg (GeometricTopology.ExitCollar.noon_us u.2).1.le, norm_ring, mul_one]
     exact u.2.2)⟩

lemma radialExpansion_inj (C : HandleSites) : InjOn (radialExpansion C)
    (normalDomain C ×ˢ GeometricTopology.upperHalfInterval) := by
 rintro ⟨⟨x, y⟩, m⟩ a ⟨⟨_, v⟩, r⟩ d h
 obtain ⟨rfl, e⟩ : x = _ ∧ m • circlePoint y = r • circlePoint v := Prod.ext_iff.mp h
 have j := (GeometricTopology.ExitCollar.noon_us a.2).1
 have L := congrArg Norm.norm e
 rw[norm_smul_of_nonneg j.le, norm_smul_of_nonneg (GeometricTopology.ExitCollar.noon_us d.2).1.le, norm_ring, norm_ring, mul_one, mul_one] at L
 obtain rfl:m=r:=L
 obtain rfl := GeometricTopology.injective_circlePoint (smul_right_injective _ j.ne' e)
 rfl

@[simp] lemma radialExpansion_one (C : HandleSites) (x : boundaryProduct C) : radialExpansion C (x, 1) = normalCircle C x := by simp[radialExpansion, normalCircle]

namespace RegularChart
variable (w : RegularChart t δ)

def surfaceParametrization : CompactGraph (lateralSurface t δ) (normalDomain t.sites) :=
  (CompactGraph.ofInjection (isCompact_normalDomain _) (boundaryChart t δ) w.continuousOn_boundaryChart rfl w.injOn_boundaryChart).symm

lemma boundaryChart_inverse {v} (h : v ∈ lateralSurface t δ) : boundaryChart t δ
    (w.surfaceParametrization.extension v) = v :=
by obtain ⟨_, u, eq, y⟩ := w.surfaceParametrization.graph_extension h
   cases eq; exact y
lemma inverse_boundaryChart {x} (h : x ∈ normalDomain t.sites) :
    w.surfaceParametrization.extension (boundaryChart t δ x) = x :=
 w.surfaceParametrization.extension_eq ⟨_, h, rfl, rfl⟩

abbrev surfaceCylinder (_ : RegularChart t δ) :=
    lateralSurface t δ ×ˢ GeometricTopology.upperHalfInterval
def collarMap := normalChart t δ ∘ radialExpansion t.sites ∘ Prod.map w.surfaceParametrization.extension id

lemma expansion_mapsTo : MapsTo
    (radialExpansion t.sites ∘ Prod.map w.surfaceParametrization.extension id)
    w.surfaceCylinder (unitNeighborhood t.sites) :=
     (radialExpansion_mem _).comp (w.surfaceParametrization.mapsTo_extension.prodMap (mapsTo_id _))

lemma continuousOn_sweep : ContinuousOn w.collarMap w.surfaceCylinder :=
 w.continuousOn_normalChart.comp ((radialExpansion_cont _).comp_continuousOn
   (w.surfaceParametrization.run_cont.prodMap continuous_id.continuousOn)) w.expansion_mapsTo

lemma injOn_sweep : InjOn w.collarMap w.surfaceCylinder :=
   w.injOn_normalChart.comp ((radialExpansion_inj _).comp (w.surfaceParametrization.run_inj.prodMap (injOn_id _))
       (w.surfaceParametrization.mapsTo_extension.prodMap (mapsTo_id _))) w.expansion_mapsTo

lemma sweep_mapsTo : MapsTo w.collarMap w.surfaceCylinder (thickenedImage t δ) :=
    (mapsTo_image ..).comp w.expansion_mapsTo

lemma sweep_one v (g : v ∈ lateralSurface t δ) : w.collarMap (v, 1) = v := by
 change normalChart t δ (radialExpansion t.sites (_, 1)) = v
 rw[radialExpansion_one]
 exact w.boundaryChart_inverse g

lemma sweep_on_surface (v) (g : v ∈ w.surfaceCylinder)
    (d : w.collarMap v ∈ lateralSurface t δ) : v.2 = 1 := by
  obtain ⟨x, u, e⟩ := d
  have h := w.injOn_normalChart (radialExpansion_mem _ ⟨u, GeometricTopology.ExitCollar.noon_one⟩)
      (w.expansion_mapsTo g)
      (show normalChart t δ (radialExpansion _ (x, 1)) = _ from by rw[radialExpansion_one]; exact e)
  exact (congrArg Prod.snd
     (radialExpansion_inj _ ⟨u, GeometricTopology.ExitCollar.noon_one⟩ ⟨w.surfaceParametrization.mapsTo_extension g.1, g.2⟩ h)).symm

lemma sweep_inlet (h : CollarAgreement p t.attachingBoundary.chart δ) (x y r)
    (u : r ∈ GeometricTopology.upperHalfInterval) :
  w.collarMap (designatedDirection p x y 1, r) = designatedDirection p x y r := by
 rw [←boundaryChart_inlet h]
 have a : (t.sites.planeInclusion (circleCoord (circleEquiv x)), angularReparametrization y) ∈ normalDomain t.sites :=
    ⟨t.sites.boundary_subset_surface (mem_image_of_mem _ (circleEquiv x).prop), mem_univ _⟩
 unfold collarMap; rw[comp_apply, comp_apply, Prod.map_apply, w.inverse_boundaryChart a]
 exact normalChart_inlet h _ _ u

lemma sweep_mem_inlet (h : CollarAgreement p t.attachingBoundary.chart δ) (v)
    (g : v ∈ w.surfaceCylinder) (d : w.collarMap v ∈ attachingImage p) :
     ∃ x y : SquareBoundary, v.1 = designatedDirection p x y 1 := by
 rw[←image_inlet h] at d
 obtain ⟨z, t', e⟩ := d
 have l : z = radialExpansion _ _ := w.injOn_normalChart
    (prod_mono_left t.sites.boundary_subset_surface t') (w.expansion_mapsTo g) e
 obtain ⟨a, r, u⟩ := (congrArg Prod.fst l ▸ t'.1 :
      (w.surfaceParametrization.extension v.1).1 ∈ t.sites.boundary)

 refine ⟨circleEquiv.symm ⟨a, r⟩, angularReparametrization.symm (w.surfaceParametrization.extension v.1).2, ?_⟩
 rw[← boundaryChart_inlet h, circleEquiv.apply_symm_apply, angularReparametrization.apply_symm_apply]
 refine (Eq.trans (congrArg _ ?_) (w.boundaryChart_inverse g.1)).symm
 exact Prod.ext u rfl
end RegularChart

namespace StageChart

variable (c : StageChart t p s f)
include c

lemma cap_disjoint_edge (i) : Disjoint
    ((f i) '' GeometricTopology.TorusEmbedding.openFiberTorus) (boundaryImage t s) := by
 rw [disjoint_left]
 rintro _ ⟨⟨u, v⟩, ⟨r, d⟩, rfl⟩ ⟨w, b, e⟩
 let x := circleEquiv.symm ⟨_, r⟩
 have v' :‖v‖<1 := mem_ball_zero_iff.mp d
 have j : f i (u, v) = boundaryChart t δ (childChart s (outletFraming t) i x v) :=
    by simpa [x] using c.retract i x v v'.le
 exact b.2 (mem_iUnion.mpr ⟨i, x, v, v',
    (c.regularChart.injOn_boundaryChart b.1 (outlet_mem_normalDomain _ _ _ v'.le) (e.trans j)).symm⟩)

/-- The torus cut at a single framed stage. -/
lemma exists_stageCut {u} (d : UntwistedOutlets t u) :
   (∃ C, (realizedCut c d).Realizable C ∧ (u → HasPlugs C)) ∧ (u → AdmitsAngularControl (realizedCut c d)) := by
 let a := realizedCut c d
 let r : GeometricTopology.ExitCollar a :=
  ⟨lateralSurface t δ, image_mono stageModel_sub, c.retract_base, c.cap_disjoint_edge,
    c.regularChart.collarMap, c.regularChart.continuousOn_sweep, c.regularChart.injOn_sweep, c.regularChart.sweep_mapsTo, c.regularChart.sweep_one,
    fun i x h k => c.regularChart.sweep_on_surface x h (c.retract_base _ k),
    c.regularChart.sweep_inlet c.agreesAtBase, c.regularChart.sweep_mem_inlet c.agreesAtBase⟩
 refine r.realize_and_control ?_
 let D := (model_has_extensions (s := s) d)
 obtain ⟨_, q,-⟩ := D.exists_exactReplacement
 let b : CompactGraph (stageModel t s).boundarySet a.boundary := CompactGraph.ofInjection q.exists_marked_correspondence.choose.ran_compact _
     (c.regularChart.continuousOn_boundaryChart.mono stageModel_sub) rfl (c.regularChart.injOn_boundaryChart.mono stageModel_sub)
 refine GeometricTopology.TiltData.transfer b ?_ ?_ D
 · exact fun x y => ⟨_, inlet_mem_boundary .., rfl, boundaryChart_inlet c.agreesAtBase x y⟩
 intro i x y
 refine ⟨_, outlet_mem_boundary .., rfl,?_⟩
 have j :‖(circleEquiv y).val‖ ≤ 1 := (GeometricTopology.TorusEmbedding.circleCoord_norm _).le
 change _ = f i (circleCoord .., (1 : ℝ) • circleCoord (circleEquiv y))
 rw[one_smul]
 exact (c.retract i x _ j).symm

abbrev attachingCircle (t : FramedSurface) (δ i) := scaledOutlet t δ i '' Handles.attachingCircle
lemma retract_middle (i) : attachingCircle t δ i ⊆
    (f i) '' GeometricTopology.TorusEmbedding.openFiberTorus := by
 rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
 exact ⟨(v.val, 0), ⟨v.prop, mem_ball_zero_iff.mpr (by simp)⟩,
    (fits (c.second i) v.prop (by simp : ‖(0 : ℂ)‖ ≤ 1)).trans (congrArg _ (Prod.ext rfl
      (smul_zero ..)))⟩
lemma attachingCircle_subset_roots (i) : attachingCircle t δ i ⊆ attachingImage (f i) :=
   (c.retract_middle i).trans (image_mono GeometricTopology.TorusEmbedding.cap_in)

lemma attachingCircle_of_root_intersection {i j} {x} (b : x ∈ attachingImage (f i))
    (t': x ∈ attachingCircle t δ j) : x ∈ attachingCircle t δ i := by
 obtain rfl : i = j := Classical.byContradiction fun n => disjoint_left.mp (c.pairwise_disjoint_outlets n) b (c.attachingCircle_subset_roots _ t')
 exact t'

end StageChart

end DifferentialTopology.Handles.TowerModel

end

end

end OAI
