module

public import OAI.DifferentialTopology.Handles.TowerModel.StageCuts
public import OAI.DifferentialTopology.Handles.DiskFillingCriterion

/-! The normal neighborhood near the incoming and outgoing circles of a surface. -/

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

variable (t : FramedSurface) {δ : ℝ}
variable {U : Set complexTwoSpace}
/--
Every open neighborhood of the surface contains the thickened image for sufficiently small
thickness.
-/
lemma eventually_neighborhood_subset (o:IsOpen U)(h:t.image⊆U):∀ᶠδ in 𝓝 0, thickenedImage t δ ⊆ U:=by
 simp only [thickenedImage, image_subset_iff]
 change ∀ᶠδ in 𝓝 0,∀⦃x⦄, x∈unitNeighborhood t.sites → normalChart t δ x ∈ U

 apply (isCompact_unitNeighborhood t.sites).eventually_uniform_on_compact
 intro x d
 simp only [normalChart, comp_apply]
 apply ((t.diffeoOn.smoothAt (x.1, 0) ⟨d.1, rfl⟩).continuousAt.tendsto.comp
    (((cont_scaledNormalMap _).tendsto (_, x)).mono_right (by rw[uncurry_apply_pair, zero_scaledNormalMap]))).eventually
 exact o.eventually_mem (h (mem_image_of_mem _ d.1))

lemma eventually_mem_ambient (e : InwardBoundary t.attachingBoundary U)
    (x:ℂ)(r:x∈unitCircleSet):∀ᶠv in 𝓝 (t.sites.planeInclusion x,(0:ℂ)), v.1∈t.sites.interior → t.chart v∈ U:=by
 have h : (x, 0) ∈ attachingCircle := attachingCircle_iff.mpr ⟨mem_unitCircleSet.mp r, rfl⟩
 have j := t.sites.puncturedDisk_subset_chart (t.sites.unitCircle_subset_puncturedDisk r)
 have u := t.sites.diffeoOn_thickenedBase_attachingCircle.localDiffeoAt _ h
 have m:∀ᶠv in 𝓝 (t.sites.thickenedBase (x,0)), v∈ t.sites.thickenedBase ''
       {w : complexTwoSpace | w.1 ∈ t.sites.planeChartSource ∧ (t.attachingBoundary.chart w ∈ U ↔ ‖w.1‖<1)} :=
    u.image_mem_nhds (Eventually.and ((continuous_fst.tendsto _).eventually (t.sites.open_planeChartSource.eventually_mem j)) (e _ h))
 exact m.mono (by
   rintro _ ⟨v, b, rfl⟩ g; exact b.2.mpr ((t.sites.planeInclusion_mem_interior_iff b.1).mp g))

def FitsIn (t : FramedSurface) (δ : ℝ) (U : Set complexTwoSpace) : Prop :=
  ∀ p : TorusParametrization, CollarAgreement p t.attachingBoundary.chart δ → thickenedImage t δ \ U ⊆ attachingImage p

lemma eventually_fitsIn (o : IsOpen U) (e : InwardBoundary t.attachingBoundary U)
    (h : t.interiorImage ⊆ U) :
   ∀ᶠδ in 𝓝 0, FitsIn t δ U:=by
 have q:∀ᶠδ in 𝓝 0,∀x∈unitNeighborhood t.sites, x.1∈t.sites.interior→ normalChart t δ x∈U:=by
   apply (isCompact_unitNeighborhood t.sites).eventually_uniform_on_compact
   intro x d

   have a:∀ᶠv in 𝓝 (x.1,(0:ℂ)), v.1∈t.sites.interior → t.chart v∈U:=by
     by_cases b : x.1 ∈ t.sites.boundary
     · obtain ⟨w, r, l⟩ := b
       rw[←l]; exact eventually_mem_ambient t e w r
     have k : t.parametrization x.1 ∈ U := h ((t.interiorImage_eq_image).symm ▸
           (show t.parametrization _ ∈ _ from mem_image_of_mem t.parametrization (show x.1 ∈ t.sites.interior from ⟨d.1, b⟩)))
     exact ((t.diffeoOn.smoothAt _ (show (x.1, 0) ∈ _ from ⟨d.1, rfl⟩)).continuousAt.eventually
         (o.eventually_mem k)).mono fun _ m _ => m
   exact (((cont_scaledNormalMap _).tendsto (_, x)).mono_right (by rw[uncurry_apply_pair, zero_scaledNormalMap])).eventually a

 filter_upwards [q] with δ j
 rintro p v _ ⟨⟨x, r, rfl⟩, a⟩
 exact (image_inlet v).le (mem_image_of_mem _ (show x ∈ _ from ⟨Classical.byContradiction fun n =>
              a (j _ r ⟨r.1, n⟩), r.2⟩))

lemma squareNorm_eq (z) :‖toComplex.symm z‖= max |Complex.re z| |Complex.im z| := rfl

lemma mem_square_iff {a v} (w : RegularChart t δ) (u : a ∈ t.sites.handles)
    (h : (a, v) ∈ chosenNeighborhood t) :
   t.chart (a, v) ∈ thickenedImage t δ ↔ |Complex.re v| ≤ δ ∧ |Complex.im v| ≤ δ := by

 rw[←max_le_iff,←squareNorm_eq v]
 constructor
 · rintro ⟨⟨c, z⟩, m, e⟩
   obtain ⟨l, r⟩ := Prod.ext_iff.mp ((chartOn_domain t).injOn (w.mapsTo m) h e)
   obtain rfl : c = a := l
   change δ • interpolateSquare (interpolationCoefficient _ c) z = v at r
   rw[coefficient_eq_one _ u, interpolateSquare_end] at r
   rw [←r, map_smul, toComplex.symm_apply_apply, norm_smul_of_nonneg w.pos.le, nullFrameLoop_norm]
   exact (mul_le_of_le_one_right w.pos.le (mem_closedBall_zero_iff.mp m.2))

 intro d; refine ⟨(a, quarterTurn.symm (δ⁻¹ • toComplex.symm v)),
   ⟨Or.inr u, mem_closedBall_zero_iff.mpr ?_⟩, congrArg t.chart (Prod.ext rfl ?_)⟩
 · simp only [norm_inverse_rotation, norm_smul_of_nonneg (inv_pos.mpr w.pos).le]
   exact inv_mul_le_one₀ w.pos |>.mpr d
 change δ • interpolateSquare (interpolationCoefficient t.sites a) _ = v
 rw [coefficient_eq_one _ u, interpolateSquare_end, quarterTurn.apply_symm_apply, map_smul, toComplex.apply_symm_apply, smul_inv_smul₀ w.pos.ne']

lemma sites_neighborhood (C : HandleSites) {x} (u : x ∈ C.axisCircles) : C.handles ∈ 𝓝 x := by
 have d := C.isCompact_puncturedDisk.image_of_continuousOn (C.diffeoOn_planeInclusion.cont.mono C.puncturedDisk_subset_chart)
 exact mem_of_superset
   ((C.isOpen_interior.sdiff d.isClosed).mem_nhds (show x ∈ C.interior \ _ from
     ⟨C.axisCircles_subset_interior u, by rintro ⟨w, m, rfl⟩; exact C.planeInclusion_not_mem_axisCircles (C.puncturedDisk_subset_chart m) u⟩)) fun _ h =>
          h.1.1.resolve_left h.2

lemma squareBoundary_norm {a v} (w : RegularChart t δ) (u : a ∈ t.sites.handles)
    (h : (a, v) ∈ chosenNeighborhood t)
  (g : t.chart (a, v) ∈ lateralSurface t δ) :
   max |Complex.re v| |Complex.im v| = δ := by
  obtain ⟨⟨b, z⟩, k, e⟩ := g
  have r := (chartOn_domain t).injOn (w.mapsTo (normalCircle_sub _ k)) h e
  obtain ⟨rfl, d⟩ : b = a ∧ δ • interpolateSquare (interpolationCoefficient _ b) (circlePoint z) = v := Prod.ext_iff.mp r
  rw [←squareNorm_eq,←d, coefficient_eq_one _ u, interpolateSquare_end, map_smul, toComplex.symm_apply_apply,
     norm_smul_of_nonneg w.pos.le, nullFrameLoop_norm, norm_ring, mul_one]

variable (i : t.Outlet)

lemma normalThickness_eq (x : complexTwoSpace) :
 let y := t.sites.outletChart i.1 i.2 (t.outletRotation i) x
 |y.2.re|= |1-‖x.1‖| ∧ |y.2.im| ≤‖x.2‖ := by
 intro y
 change |(Handles.toComplex _ _).re|= _ ∧ |(Handles.toComplex _ _).im| ≤ _

 rw[toComplex_re, toComplex_im]
 constructor
 · cases i.2<;> simp[TorusFactor.signedDistance, rotateNormal]
   rw [abs_sub_comm]
 exact (Complex.abs_im_le_norm ..).trans_eq (wheel_norm ..)

structure RegularOutlet (t : FramedSurface) (i : t.Outlet) (x : complexTwoSpace) : Prop where
  test {δ : ℝ} (w : RegularChart t δ) (b :‖x.2‖<δ) :
    (t.outgoingBoundary i).chart x ∈ thickenedImage t δ ↔ |1-‖x.1‖| ≤ δ
  cap {δ : ℝ} (w : RegularChart t δ) (b :‖x.2‖<δ) :
    (t.outgoingBoundary i).chart x ∈ lateralSurface t δ → |1-‖x.1‖| = δ

lemma regularOutlet_near_collar :
  ∀ᶠx in 𝓝ˢ attachingCircle,RegularOutlet t i x:=by
 apply eventually_nhdsSet_iff_forall.mpr
 rintro _ ⟨q, rfl⟩
 let f := t.sites.outletChart i.1 i.2 (t.outletRotation i)
 have k := circleInPlane_attachingCircle q
 have c : ContinuousAt f (circleInPlane q) :=
    ((t.sites.outletChart_diffeoOn i.2 i.1.prop (t.smoothTwists _ i.1.prop i.2)).smoothAt _ k).continuousAt
 have v : (f (circleInPlane q)).1 ∈ t.sites.axisCircles := by
    dsimp only[f]; rw[HandleSites.outletChart_on_circle]; exact t.sites.generatingCircle_axisCircles i.1.prop _ _
 have u := surface_subset_domain t (t.sites.outletChart_maps (a := t.outletRotation i) i.2 i.1.prop k)
 filter_upwards [c.fst (sites_neighborhood _ v), c ((isOpen_domain _).mem_nhds u)] with x g r
 obtain ⟨d, e⟩ := normalThickness_eq t i x

 constructor
 · intro δ w l
   change t.chart _ ∈ _ ↔ _
   exact (mem_square_iff _ w (v := (f x).2) g r).trans ((and_iff_left (e.trans l.le)).trans (by rw[d]))
 intro δ w l z
 have h := squareBoundary_norm _ w g r z
 rcases max_eq_iff.mp h with a|a
 · exact d.symm.trans a.1
 exact (l.not_ge (a.1.symm.le.trans e)).elim

lemma _root_.OAI.DifferentialTopology.Handles.tendsto_one_sub :
   Tendsto (fun d : ℝ => 1-d) (𝓝[>] 0) (𝓝[<] 1) := by
 refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
 · simpa using (show Continuous (fun d : ℝ => 1-d) by fun_prop).tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s := Ioi _))
 filter_upwards[self_mem_nhdsWithin] with d (h : 0<d) using sub_lt_self _ h

lemma regularOutlet_near_annulus:∀ᶠδ in 𝓝[>] 0,∀x∈zeroSlice
    (closedUnitAnnulus (1-δ)), ∀ᶠy in 𝓝 x, RegularOutlet t i y:=
 tendsto_one_sub.eventually ((eventually_zeroSlice_subset (eventually_nhdsSet_iff_forall.mpr
    (fun _ m => eventually_eventually_nhds.mpr ((regularOutlet_near_collar t i).filter_mono
     (nhds_le_nhdsSet m))))).filter_mono nhdsWithin_le_nhds) |>.mono
    fun _ q _ m => q m

abbrev outletAnnulus (t : FramedSurface) (δ i) := boundaryAnnulus (t.outgoingBoundary i).chart (1-δ)
abbrev scaledBoundary := StageChart.attachingCircle

structure OutletCompatibility (t : FramedSurface) (δ : ℝ) (i : t.Outlet) : Prop where
  annulusSubset : outletAnnulus t δ i ⊆ thickenedImage t δ
  sideCondition : ∀x∈attachingCircle, ∀ᶠu in 𝓝 x, scaledOutlet t δ i u ∈ (thickenedImage t δ)ᶜ ↔ ‖u.1‖<1
  boundaryCondition : lateralSurface t δ ∩ outletAnnulus t δ i ⊆ scaledBoundary t δ i

lemma eventually_outletCompatibility :∀ᶠδ in 𝓝[>] 0, OutletCompatibility t δ i:=by
 filter_upwards [eventually_regularChart t, regularOutlet_near_annulus t i] with δ w h
 set s := 1-δ
 have p : 0<s := sub_pos.mpr w.lt_one
 have n {x : complexTwoSpace} (u : x ∈ zeroSlice (closedUnitAnnulus s)) :‖x.2‖<δ := by rw[show x.2 = 0 from u.2, norm_zero]; exact w.pos
 constructor
 · rintro _ ⟨x, u, rfl⟩
   exact (((h _ u).self_of_nhds).test w (n u)).mpr (abs_le.mpr ⟨by linarith[w.pos, u.1.2], by linarith[u.1.1]⟩)

 · intro x m
   have g := mem_trimmedDisk p (sub_le_self _ w.pos.le) m
   filter_upwards [
     (radialScaling s).continuous.continuousAt.eventually (h _ g),
     (continuous_snd.norm.comp (radialScaling s).continuous).continuousAt.eventually (eventually_lt_nhds (n g)),
     (continuous_fst.norm.comp (radialScaling s).continuous).continuousAt.eventually
        (eventually_lt_nhds (show ‖(radialScaling s x).1‖ < 1 by
           rw[radialScaling_eq, norm_smul_of_nonneg p.le, (attachingCircle_iff.mp m).1, mul_one]
           exact sub_lt_self _ w.pos))]
     with y v l b
   change (t.outgoingBoundary i).chart (radialScaling s y) ∉ _ ↔ _
   change ‖(radialScaling s y).1‖ < 1 at b
   rw[v.test w l, abs_of_pos (sub_pos.mpr b), radialScaling_eq, norm_smul_of_nonneg p.le, not_le]
   calc
    δ<1-s*‖y.1‖ ↔ s*‖y.1‖ < s*1 := by unfold s; constructor <;>intro d<;>linarith
    _ ↔ ‖y.1‖<1 := mul_lt_mul_iff_of_pos_left p

 rintro _ ⟨g, x, u, rfl⟩
 have e := ((h _ u).self_of_nhds).cap w (n u) g
 rw [abs_of_nonneg (sub_nonneg.mpr u.1.2)] at e
 obtain ⟨y, m, rfl⟩ := small_line p u (by dsimp[s]; linarith)
 exact ⟨y, m, rfl⟩

theorem separate_successor
    {x : Tower} (d : x.Admissible) (u :¬x.IsTerminal)
    (q : SameBoundaryGerm x.attachingBoundary.chart (t.outgoingBoundary i).chart)
    (k : Disjoint x.interiorSupport t.image) :
  ∀ᶠδ in 𝓝[>] 0, ∃y:Tower,x.BoundaryRestriction y (t.outgoingBoundary i).chart (1-δ) ∧ y.Admissible ∧ x.PreservesLevels y ∧
        Disjoint (thickenedImage t δ) y.interiorSupport := by
 have l := tendsto_one_sub.eventually (d.trim u q)
 obtain ⟨e,pos,q',z,p,v,r⟩:=((show ∀ᶠe:ℝ in 𝓝[>] 0, 0<e from self_mem_nhdsWithin).and
       ((regularOutlet_near_annulus t i).and l)).exists
 have w : t.image ⊆ z.supportᶜ := disjoint_right.mp ((k.mono_left (v.enters (sub_lt_self _ pos))))

 filter_upwards [eventually_regularChart t, l, (eventually_neighborhood_subset t z.compact_support.isClosed.isOpen_compl w).filter_mono nhdsWithin_le_nhds]
     with δ m d j
 obtain ⟨y, t', f, u⟩ := d
 refine ⟨_, f, t', u, disjoint_left.mpr fun a b n =>?_⟩
 have h := v.union_eq.le (f.support_subset n.1)
 obtain ⟨g, g', rfl⟩ := h.resolve_left (j b)
 have g₂ := ((q' _ g').self_of_nhds.test m (by
   rw [show g.2 = 0 from g'.2, norm_zero]; exact m.pos)).mp b
 exact disjoint_left.mp f.disjoint n ⟨_, ⟨⟨by linarith[(abs_le.mp g₂).2], g'.1.2⟩, g'.2⟩, rfl⟩

abbrev surfaceWithCollars (t : FramedSurface) (δ) := t.image ∪ ⋃i, outletAnnulus t δ i

lemma core_subset_neighborhood (r :∀ i, OutletCompatibility t δ i) :
    surfaceWithCollars t δ ⊆ thickenedImage t δ :=
   union_subset (surface_subset_neighborhood ..) (iUnion_subset fun i => (r i).annulusSubset)

variable {t} {p : TorusParametrization} {ρ : ℝ} {f : t.Outlet → TorusParametrization} {s : ValidScales δ ρ}

namespace StageChart
variable (c : StageChart t p s f) (r :∀ i, OutletCompatibility t δ i)
include c
lemma edge_disjoint_surface : Disjoint (boundaryImage t s) t.image :=
 (no_image _ c.regularChart).mono_left (image_mono stageModel_sub)
include r
lemma edge_disjoint_core : Disjoint (boundaryImage t s) (surfaceWithCollars t δ) := by
 refine disjoint_union_right.mpr ⟨c.edge_disjoint_surface, disjoint_iUnion_right.mpr fun i => ?_⟩
 exact disjoint_left.mpr fun _ d h => disjoint_left.mp (c.cap_disjoint_edge _) (c.retract_middle _
    ((r i).boundaryCondition ⟨image_mono stageModel_sub d, h⟩)) d
omit r in
lemma outletAnnulus_scaledBoundary (i) : scaledBoundary t δ i ⊆ outletAnnulus t δ i := by
   rintro _ ⟨x, u, rfl⟩
   exact ⟨_, mem_trimmedDisk (sub_pos.mpr c.regularChart.lt_one) (sub_le_self _ c.regularChart.pos.le) u, rfl⟩
lemma surfaceWithCollars_scaledBoundary (i) : attachingImage
    (f i) ∩ surfaceWithCollars t δ ⊆ scaledBoundary t δ i := by
   rintro _ ⟨h, k⟩
   have z := c.retract_base _ h
   obtain ⟨j, l⟩ := mem_iUnion.mp (k.resolve_left (disjoint_left.mp (no_image _ c.regularChart) z))
   exact c.attachingCircle_of_root_intersection h ((r j).boundaryCondition ⟨z, l⟩)

end StageChart

end DifferentialTopology.Handles.TowerModel

end

end

end OAI
