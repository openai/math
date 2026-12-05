module

public import OAI.DifferentialTopology.Handles.AttachingPoints

namespace OAI

@[expose] public section

/-! Leaf junction models. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

def offAxisSheet : Set complexTwoSpace := {z|z.2 = 0 ∧ z.1.im ≠ 0}
def transverseHalfPlane : Set complexTwoSpace := {z|z.1.im = 0 ∧ z.2.im = 0 ∧ 0< z.2.re}
def junctionModel : Set complexTwoSpace := {z|z.2 = 0} ∪ transverseHalfPlane

structure HasJunctionModel (W : Set complexTwoSpace) (χ : ambientSelfMap) : Prop where
  chart : LocalDiffeoAt χ 0
  modelsJunction: ∀ᶠz in 𝓝 0, χ z∈W ↔ z∈junctionModel

/-- The selected point on the attaching circles is not the node. -/
def halfTurn : unitCircle := circleParam (1/2)
lemma halfTurn_ok : halfTurn ≠ 1 := fun x => by
  have := (circleParam_eq_of_close (show |1/2-0|<1 by norm_num)).mp (x.trans circleParam_zero.symm)
  norm_num at this

/-- Centering the rectangular model of a framed circle. -/
def outletCorner (z : complexTwoSpace) : complexTwoSpace :=
    ((1-z.2.re) • (circleParam (1/2+z.1.re)).val, toComplex z.1.im z.2.im)

@[simp] lemma outletCorner_z : outletCorner 0 = circleInPlane halfTurn := by simp [outletCorner, circleInPlane, halfTurn]

lemma outletCorner_norm {z : complexTwoSpace} (h : 0<1-z.2.re) :
 ‖(outletCorner z).1‖= 1-z.2.re := by unfold outletCorner; rw[ norm_smul, unitSphere.unit, mul_one, Real.norm_of_nonneg h.le]

lemma outletCorner_dir {z : complexTwoSpace} (h : 0<1-z.2.re) :
 radialDirection (outletCorner z).1 = circleParam (1/2+z.1.re) := by
  have e := scale_radialDirection (outletCorner z).1
  rw[outletCorner_norm h] at e
  exact Subtype.ext (smul_right_injective ℂ h.ne' e)

lemma outletCorner_localDiffeoAt : LocalDiffeoAt outletCorner 0 := by
 let f (u : complexTwoSpace) : complexTwoSpace := (toComplex (argumentLift 0 (radialDirection u.1) - 1/2) u.2.re, toComplex (1-‖u.1‖) u.2.im)
 refine LeftInverseGerm.immersionAt (f := outletCorner) (g := f) (x := 0) ⟨?_,?_,?_⟩ |>.localDiffeoAt_of_dim_eq (by simp)
 · unfold outletCorner
   apply SmoothAt.mk
   · apply SmoothAt.smul
     · fun_prop
     apply SmoothAt.thenComp (g := fun t : unitCircle => t.val) (f := fun z : complexTwoSpace => circleParam (1/2+z.1.re))
     · fun_prop
     exact .smooth_embed _
   fun_prop
 · have h : (outletCorner 0).1 ≠ 0 := outletCorner_z.symm ▸ unitSphere.ne _
   have v : SmoothAt (argumentLift 0) (radialDirection (outletCorner 0).1) := smoothAt_argumentLift (by
      rw[outletCorner_dir (by simp)]
      simpa[halfTurn] using halfTurn_ok)
   unfold f
   fun_prop (disch := assumption)
 have e : ContinuousAt (fun z : complexTwoSpace => 1/2+z.1.re) 0 := by fun_prop

 have j : ContinuousAt (fun z : complexTwoSpace => 1-z.2.re) 0 := by fun_prop
 filter_upwards[e.tendsto (Ico_mem_nhds (b := 0) (a := 0+1) (by norm_num) (by norm_num)), j.tendsto (Ioi_mem_nhds (a := 0) (by norm_num))]
     with z v h
 simp only [comp_apply, id, toComplex_re, toComplex_im, f, outletCorner_norm h, outletCorner_dir h, argumentLift_circleParam v,
     show (outletCorner z).2 = toComplex z.1.im z.2.im from rfl]
 rw[show (1 : ℝ)/2+ z.1.re -1/2 = z.1.re by ring, sub_sub_cancel, toComplex_pair, toComplex_pair]

namespace FramedSurface

def markedPoint (t : FramedSurface) (i : t.Outlet) : complexTwoSpace :=
    (t.outgoingBoundary i).circle halfTurn
def outletPatch (t : FramedSurface) (i : t.Outlet) := t.sites.outletChart i.1 i.2 1 ∘ outletCorner
def junctionChart (t : FramedSurface) (i : t.Outlet) : ambientSelfMap := t.chart ∘ t.outletPatch i

variable (t : FramedSurface) (i : t.Outlet)

lemma markedPoint_edge : t.markedPoint i ∈ (t.outgoingBoundary i).support :=
    FramedCircle.circle_mem_image _ _
lemma markedPoint_only {j : t.Outlet} (n : i ≠ j) : t.markedPoint i ∉
    (t.outgoingBoundary j).support := by
 rw [FramedCircle.image_eq_range_circle]
 rintro ⟨x, h⟩
 obtain ⟨e, a⟩ := t.outlet_overlap h.symm
 exact halfTurn_ok (TorusFactor.coordinateCircle_intersection (fun u => n (Prod.ext e u)) a).1

lemma start : t.outletPatch i 0 = (t.sites.generatingCircle i.1 i.2 halfTurn, 0) := by
 rw[outletPatch, comp_apply, outletCorner_z, HandleSites.outletChart_on_circle]
lemma outletCenter_mem : t.outletPatch i 0 ∈ t.sites.zeroSection :=
    t.start i ▸ ⟨(t.sites.axisCircles_subset_interior (t.sites.generatingCircle_axisCircles i.1.prop i.2 halfTurn)).1, rfl⟩
lemma at_markedPoint : t.junctionChart i 0 = t.markedPoint i := by rw[junctionChart, comp_apply, t.start i, markedPoint, t.circle_outgoingBoundary]; rfl

lemma outletPatch_app : LocalDiffeoAt (t.outletPatch i) 0 := by
 unfold outletPatch
 apply outletCorner_localDiffeoAt.join
 rw[outletCorner_z]; exact (t.sites.outletChart_diffeoOn i.2 i.1.prop (a := 1) (by intro; exact SmoothAt.const ..)).localDiffeoAt
    _ (circleInPlane_attachingCircle _)

lemma junctionChart_app : LocalDiffeoAt (t.junctionChart i) 0 :=
    (t.outletPatch_app _).join (t.diffeoOn.localDiffeoAt _ (t.outletCenter_mem _))

def junctionCoordinates (r : TorusFactor) (z : complexTwoSpace) : twoTorus :=
    r.permute (circleParam (1/2+z.1.re), circleParam z.1.im)

lemma stepEq {z : complexTwoSpace} (h : 0<1-z.2.re) :
   t.outletPatch i z = (t.sites.torusInclusion i.1 (junctionCoordinates i.2 z), toComplex (i.2.signedDistance z.2.re) z.2.im) := by
 simp only [outletPatch, comp_apply, HandleSites.outletChart, rotateNormal_one, id,
   TorusFactor.outletCoordinates, Prod.map_apply, outletCorner_norm h, outletCorner_dir h,
   show (outletCorner z).2 = toComplex z.1.im z.2.im from rfl,
   toComplex_re, toComplex_im, sub_sub_cancel, junctionCoordinates]

lemma junctionCoordinates_ev :
    ∀ᶠz in 𝓝 0, junctionCoordinates i.2 z∈torusChartSource ∧ (z.1.im≠0→junctionCoordinates i.2 z∉axes):=by
 have h : SmoothAt (junctionCoordinates i.2) 0 := by unfold junctionCoordinates; fun_prop
 have v : SmoothAt (fun z : complexTwoSpace => circleParam (1/2+z.1.re)) 0 := by fun_prop
 have w : ContinuousAt (fun z : complexTwoSpace =>|z.1.im-0|) 0 := by fun_prop
 filter_upwards [h.continuousAt.tendsto
    (open_torusChartSource.mem_nhds
     (by simpa[junctionCoordinates, TorusFactor.coordinateCircle, halfTurn] using puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes i.2 halfTurn)))),
    v.continuousAt.eventually_ne (y := 1) (by simpa[halfTurn] using halfTurn_ok),
    w.tendsto (Iio_mem_nhds (a := 1) (by norm_num))]
      with z m n a

 refine ⟨m, fun d =>?_⟩
 have y : circleParam z.1.im ≠ 1 := by rwa [←circleParam_zero, ne_eq, circleParam_eq_of_close a]
 cases i.2<;>simpa [axes, junctionCoordinates, and_comm] using And.intro n y

def regularImage := t.parametrization '' t.sites.regularInterior

lemma firstSheet_model : ∀ᶠz in 𝓝 0,
      (t.junctionChart i z ∈ t.image ↔ z.2 = 0) ∧
      (z ∈ offAxisSheet → t.junctionChart i z ∈ t.regularImage) := by
 have j : ContinuousAt (fun z : complexTwoSpace => 1-z.2.re) 0 := by fun_prop
 have s := (t.outletPatch_app i).smoothAt.continuousAt.eventually
     (t.diffeoOn.embeddingOn.frame t.sites.isCompact_zeroSection (t.outletCenter_mem i))
 filter_upwards[j.tendsto (Ioi_mem_nhds (a := 0) (by norm_num)), s, junctionCoordinates_ev t i]
   with z h w r
 rw[junctionChart, comp_apply, t.image_eq, w, t.stepEq i h]
 constructor
 · refine ⟨fun m =>?_, fun u =>?_⟩
   · exact Complex.ext
        (i.2.injective_signedDistance ((congr_arg Complex.re (show toComplex (i.2.signedDistance z.2.re) z.2.im = 0 from m.2)).trans
            i.2.signedDistance_zero.symm)) ((congr_arg Complex.im (show toComplex (i.2.signedDistance z.2.re) z.2.im = 0 from m.2) : z.2.im = 0))
   rw[u]; exact ⟨(t.sites.torusInclusion_mem_interior i.1.prop r.1).1, by simp⟩
 rintro ⟨e, a⟩
 refine ⟨_, (t.sites.torusInclusion_regularInterior i.1.prop r.1).mpr (r.2 a),?_⟩
 simp[parametrization, e]

lemma secondSheet_model
   {C : Set complexTwoSpace}
   (c : BoundaryModel (t.outgoingBoundary i) C closedUnitDisk) :
    ∀ᶠz in 𝓝 0, t.junctionChart i z∈C ↔ z.1.im=0 ∧ z.2.im=0 ∧ 0≤z.2.re:=by
 -- Transport the local equivalence through the coordinate rotation.
 obtain ⟨q, d⟩ := (localDiffeoAt_rotateNormal (a := t.outletRotation i) (t.smoothTwists _ i.1.prop i.2)
     (z := circleInPlane halfTurn) (unitSphere.ne _)).inverseGerms
 let R := circleInPlane halfTurn
 have e : rotateNormal (t.outletRotation i) R = R := rotateNormal_base ..
 have d0 := d.leftInverse_apply; rw[e] at d0
 have q0 := d.inverseSmoothAt; rw[e] at q0

 have m: ∀ᶠu in 𝓝 (circleInPlane halfTurn), t.chart (t.sites.outletChart i.1 i.2 1 u)∈C ↔ u∈zeroSlice closedUnitDisk:=by
   have l := d.rightInverseNear; rw[e] at l
   filter_upwards [l, q0.continuousAt.eventually (d0.symm ▸ c _ (circleInPlane_attachingCircle _))]
      with u h k

   rw[comp_apply, id] at h
   simp only[t.outgoingBoundary_eq, HandleSites.outletChart, comp_apply, h] at k
   rw[HandleSites.outletChart, rotateNormal_one, comp_id, comp_apply, k]
   nth_rw 2 [←h]
   simp only[zeroSlice, rotateNormal, mem_prod, mem_singleton_iff]
   exact and_congr Iff.rfl ((planeRotation_invertible _).injective.eq_iff' (map_zero _)).symm
 have j : ContinuousAt (fun z : complexTwoSpace => 1-z.2.re) 0 := by fun_prop
 filter_upwards [outletCorner_localDiffeoAt.smoothAt.continuousAt.eventually (outletCorner_z.symm ▸ m),
     j.tendsto (Ioi_mem_nhds (a := 0) (by norm_num))]
     with z t h
 refine t.trans ?_
 have a : toComplex z.1.im z.2.im = 0 ↔ z.1.im = 0 ∧ z.2.im = 0 := Complex.ext_iff
 simp [zeroSlice, outletCorner_norm h, show (outletCorner z).2 = toComplex z.1.im z.2.im from rfl, a, and_comm, and_assoc]

end FramedSurface

lemma FramedSurface.hasJunctionModel (t : FramedSurface) (i : t.Outlet)
   {C W : Set complexTwoSpace}
   (c : BoundaryModel (t.outgoingBoundary i) C closedUnitDisk)
   (a:∀ᶠx in 𝓝 (t.markedPoint i),x∈W ↔ x∈t.image∪C):
   HasJunctionModel W (t.junctionChart i) := by
 refine ⟨t.junctionChart_app i,?_⟩
 rw[←t.at_markedPoint i] at a
 filter_upwards [t.firstSheet_model i, t.secondSheet_model i c, (t.junctionChart_app i).smoothAt.continuousAt.eventually a] with z p u w
 rw [w, mem_union, u, p.1]
 constructor
 · rintro (m|⟨h, e, b⟩)
   · left; exact m
   rcases b.eq_or_lt with b|b
   · left; exact Complex.ext b.symm e
   right; exact ⟨h, e, b⟩
 rintro (m|⟨h, e, b⟩)
 · left; exact m
 exact Or.inr ⟨h, e, b.le⟩

end DifferentialTopology.Handles

end

end

end OAI
