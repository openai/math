module

public import OAI.DifferentialTopology.Handles.AxisRetraction
public import OAI.DifferentialTopology.Handles.FramedCaps

/-! Framed attaching circles and their normal coordinates. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

structure FramedCircle where
  chart : ambientSelfMap
  diffeoOn : DiffeoOn chart attachingCircle
  nullFrameLoop : HasNullFrameLoop chart

def SameBoundaryGerm (p q:ambientSelfMap): Prop:=p=ᶠ[𝓝ˢ attachingCircle]q
variable {f g h : ambientSelfMap}

@[refl] lemma SameBoundaryGerm.refl : SameBoundaryGerm f f := EventuallyEq.rfl
@[symm] lemma SameBoundaryGerm.symm (a : SameBoundaryGerm f g) : SameBoundaryGerm g f := EventuallyEq.symm a
@[trans] lemma SameBoundaryGerm.trans (a : SameBoundaryGerm f g) (b : SameBoundaryGerm g h) : SameBoundaryGerm f h := EventuallyEq.trans a b
lemma SameBoundaryGerm.compactOpenNhds (a:SameBoundaryGerm f g) {x}
    (w:x∈attachingCircle):f =ᶠ[𝓝 x] g:=
 EventuallyEq.filter_mono a (nhds_le_nhdsSet w)

lemma SameBoundaryGerm.eqOn_attachingCircle (a : SameBoundaryGerm f g) : EqOn f g attachingCircle :=
 fun _ x => (a.compactOpenNhds x).eq_of_nhds

lemma SameBoundaryGerm.circleParam_eq (a : SameBoundaryGerm f g) : f ∘ circleInPlane = g ∘ circleInPlane := funext fun x => a.eqOn_attachingCircle <| circleInPlane_attachingCircle x

lemma SameBoundaryGerm.image_attachingCircle_eq (a : SameBoundaryGerm f g) :
    f '' attachingCircle = g '' attachingCircle := a.eqOn_attachingCircle.image_eq

namespace FramedCircle
variable {g p : FramedCircle}

def circle (g : FramedCircle) : unitCircle → complexTwoSpace := g.chart ∘ circleInPlane
def support (g : FramedCircle) : Set complexTwoSpace := g.chart '' attachingCircle

lemma image_eq_range_circle (g : FramedCircle) : support g = range g.circle := (range_comp ..).symm
lemma circle_mem_image (g : FramedCircle) (x) : g.circle x ∈ g.support :=
    mem_image_of_mem _ (circleInPlane_attachingCircle x)
lemma isCompact_image (g : FramedCircle) : IsCompact g.support :=
    isCompact_attachingCircle.image_of_continuousOn g.diffeoOn.cont

lemma injective_circle (g : FramedCircle) : Injective g.circle := fun _ _ e => inj_circleInPlane (g.diffeoOn.injOn
 (circleInPlane_attachingCircle _) (circleInPlane_attachingCircle _) e)

@[fun_prop] lemma continuous_circle (g : FramedCircle) : Continuous g.circle := g.diffeoOn.cont.comp_continuous continuous_circleInPlane circleInPlane_attachingCircle
@[fun_prop] lemma smoothAt (g : FramedCircle) (x) : SmoothAt g.circle x := (smoothAt_circleInPlane x).thenComp
 (g.diffeoOn.localDiffeoAt _ (circleInPlane_attachingCircle x)).smoothAt
lemma isPreconnected_image (g : FramedCircle) : IsPreconnected g.support :=
    g.image_eq_range_circle.symm ▸ isPreconnected_range g.continuous_circle

end FramedCircle

variable {u v : FramedCircle}
lemma SameBoundaryGerm.framedCircle_image_eq (a : SameBoundaryGerm u.chart v.chart) :
    u.support = v.support := a.image_attachingCircle_eq
lemma SameBoundaryGerm.circle_eq (a : SameBoundaryGerm u.chart v.chart) : u.circle = v.circle :=
    a.circleParam_eq
lemma SameBoundaryGerm.left_nullFrameLoop (a : SameBoundaryGerm f u.chart) :
    HasNullFrameLoop f := u.nullFrameLoop.congrNear a.symm

/-- Rotation of normal disk coordinates along an attaching circle. -/
def rotateNormal (a : unitCircle → unitCircle) (z : complexTwoSpace) : complexTwoSpace :=
    (z.1, planeRotation (a (radialDirection z.1)) z.2)
lemma localDiffeoAt_rotateNormal {a : unitCircle → unitCircle} (h :∀ x, SmoothAt a x)
    {z : complexTwoSpace} (m : z.1 ≠ 0) :
   LocalDiffeoAt (rotateNormal a) z := by
 let b (x) := (planeRotation (a x)).inverse
 have s (x) : SmoothAt b x := ((h _).thenComp (planeRotation_smoothAt _)).thenComp (smoothAt_inv_iso (planeRotation_invertible _))
 have t : (rotateNormal a z).1 ≠ 0 := m
 refine LeftInverseGerm.immersionAt (f := rotateNormal a) (x := z) (g := fun y => (y.1, b (radialDirection y.1) y.2))
     ⟨by unfold rotateNormal; fun_prop (disch := assumption), by fun_prop (disch := assumption),
     Eventually.of_forall fun y => Prod.ext rfl ((planeRotation_invertible _).inverse_apply_self _)⟩ |>.localDiffeoAt_of_dim_eq (by simp)

@[simp] lemma rotateNormal_one : rotateNormal 1 = id := funext fun _ => by simp [rotateNormal]
@[simp] lemma rotateNormal_base (a) (z : ℂ) : rotateNormal a (z, 0) = (z, 0) := by simp [rotateNormal]

def toComplex (a b : ℝ) : ℂ := Complex.equivRealProdCLM.symm (a, b)
@[simp] lemma toComplex_re (a b) : (toComplex a b).re = a := rfl
@[simp] lemma toComplex_im (a b) : (toComplex a b).im = b := rfl
@[simp] lemma toComplex_pair (v : ℂ) : toComplex v.re v.im = v := by apply Complex.ext<;>rfl
@[simp] lemma toComplex_zero (a) : toComplex a 0 = a := by apply Complex.ext<;>simp

@[fun_prop] lemma smoothAt_toComplex {X : Type}[TopologicalSpace X][SmoothRetract X]
    {a b : X → ℝ} {x}
    (c : SmoothAt a x) (d : SmoothAt b x) : SmoothAt (fun t => toComplex (a t) (b t)) x := by unfold toComplex; fun_prop

namespace TorusFactor

def signedDistance : TorusFactor → ℝ → ℝ
 | first => id
 | second => Neg.neg
variable (r : TorusFactor)
@[fun_prop] lemma smoothAt_signedDistance (s) : SmoothAt r.signedDistance s := by cases r<;>unfold signedDistance<;>fun_prop
@[simp] lemma signedDistance_involutive (s) : r.signedDistance (r.signedDistance s) = s := by cases r<;>simp[signedDistance]
lemma injective_signedDistance : Injective r.signedDistance :=
    (show LeftInverse r.signedDistance r.signedDistance from signedDistance_involutive r).injective
@[simp] lemma signedDistance_zero : r.signedDistance 0 = 0 := by cases r<;>simp[signedDistance]
lemma signedDistance_eq {q : TorusFactor} {u v : ℝ} (n : r ≠ q) :
    r.signedDistance u = q.signedDistance v ↔ u = -v := by
 cases r<;>cases q<;>simp_all [signedDistance]; exact neg_eq_iff_eq_neg

def outletCoordinates (z : complexTwoSpace) : twoTorus × ℂ :=
  (r.permute (radialDirection z.1, circleParam z.2.re), toComplex (r.signedDistance (1-‖z.1‖)) z.2.im)

lemma outletCoordinates_coordinateCircle (x) : r.outletCoordinates (circleInPlane x) =
    (r.coordinateCircle x, 0) := by
 simp [circleInPlane, outletCoordinates, coordinateCircle, radialDirection_at]

def inverseOutletCoordinates (p : twoTorus × ℂ) : complexTwoSpace :=
    ((1-r.signedDistance p.2.re) • (r.permute p.1).1.val, toComplex (argumentLift (-1/2) (r.permute p.1).2) p.2.im)
lemma inverseOutletCoordinates_left {x : complexTwoSpace} (h : x.2.re ∈ Ico (-1/2 : ℝ) (-1/2+1)) :
    r.inverseOutletCoordinates (r.outletCoordinates x) = x := by
 simp only [inverseOutletCoordinates, outletCoordinates, permute_permute, toComplex_re, toComplex_im, signedDistance_involutive, sub_sub_cancel, scale_radialDirection, argumentLift_circleParam h, toComplex_pair]

lemma localDiffeoAt_outletCoordinates (x) : LocalDiffeoAt r.outletCoordinates (circleInPlane x) := by
 refine LeftInverseGerm.immersionAt (g := r.inverseOutletCoordinates) (f := r.outletCoordinates) (x := circleInPlane x)
   ⟨?_,?_,?_⟩ |>.localDiffeoAt_of_dim_eq (by simp[localDim_split, localDim_eq_finrank, size_unitCircle, Complex.finrank_real_complex])
 · have : (circleInPlane x).1 ≠ 0 := unitSphere.ne _
   unfold outletCoordinates
   fun_prop (disch := assumption)

 · rw [outletCoordinates_coordinateCircle]
   have w : (r.permute (r.coordinateCircle x)).2 ≠ circleParam (-1/2) := by
      rw[coordinateCircle, permute_permute]
      exact fun v => by have := (circleParam_eq_of_close
        (show |0-(-1/2)|<1 by norm_num)).mp (circleParam_zero.trans v); norm_num at this
   have := smoothAt_argumentLift w
   unfold inverseOutletCoordinates; fun_prop
 filter_upwards[(Complex.continuous_re.comp continuous_snd).tendsto (circleInPlane x)
    (Ico_mem_nhds (b := (-1 : ℝ)/2) (a := (-1 : ℝ)/2+1)
       (by norm_num [circleInPlane]) (by norm_num [circleInPlane]))] using fun _ => inverseOutletCoordinates_left r
end TorusFactor

end DifferentialTopology.Handles

end

end

end OAI
