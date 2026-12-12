import OAI.Geometry.Skein.BallContraction
import OAI.Geometry.Skein.TorusFilling

/-!
The conormal of the scaled level surface determines its rim collar and the torus fillings of its
disk pairs.
-/

namespace OAI.Geometry.Skein.BallPattern

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open Skein SeparatingCut SeparatingCut.Straightening EulerShift
noncomputable section

open NormalFraming Real Complex Metric OAI.Topology.AlexanderSpanier TubePlacement TubeSlices
  TubeSlices.DiskCenters RimStraightening SectorModel SectorModel.DiskPairs
open RadialCoordinates SeparatingCut.Straightening.TimeSpace SeparatingCut.FrameField CoreLoop
  SectorModel.TorusFilling

structure RimCollar (s : Surface) (L : FramedLink) where
    diffeo : AmbientSpace≃ₘ[ℝ]AmbientSpace
    orientationPreserving : OrientationPreserving diffeo
    preserves_norm x : ‖diffeo x‖ = ‖x‖
    frame_agreement x : x ∈ unitSphere 4→ (L.cone.pushforward diffeo.toPartialDiffeomorph).frame =ᶠ[𝓝 x] s.frame

namespace RimCollar

variable {s : Surface} {B : TubeSlices.DefiningMap} {P : NormalRotation} {ε r : ℝ}
  {J : PairedLayout ε P B r} {L : FramedLink}

private lemma transfer_collar (p : AnnuliAndDisks J s)
    (f : Straightening.TimeSpace ThreeSphere→ ThreeSphere) (a : ∀ z : ThreeSphere,
      Straightening.StraightensFrame (RadialTransversality.radialPullback s).frame
      (prod p.transverse_sphere.strand.frame) f 0 z) (d : AmbientSpace≃ₘ[ℝ]AmbientSpace)
    (v : ∀ z : ThreeSphere, d ∘ radial=ᶠ[𝓝 (0, z)] radial ∘ tag f) (x : ThreeSphere) :
 FrameField.pull CylinderModel (d ∘ radial) s.frame =ᶠ[𝓝 (0, x)] prod
   p.transverse_sphere.strand.frame := by
 let m := (0, x)
 calc
   _=ᶠ[𝓝 (0, x)] FrameField.pull CylinderModel (radial∘ tag f) s.frame := FrameField.pull_congr _ _ (v x)
   _=ᶠ[𝓝 (0, x)] FrameField.pull CylinderModel (tag f) (RadialTransversality.radialPullback s).frame := EventuallyEq.trans (through _ (chartSM radial (mem_univ m)) (smooth_tag (a x).smoothNear) (a x).tag_id).symm (SeparatingCut.FrameField.pull_eventuallyEq _ (a x).tendsto (Eventually.of_forall fun y => (s.pushforward_frame radial.symm (mem_univ y)).symm))
   _=ᶠ[𝓝 (0, x)] prod _ := (a x).pull

lemma nonempty_of_pattern (p : AnnuliAndDisks J s) : Nonempty (RimCollar s p.boundaryLink) := by
 obtain ⟨f, L, a, x, j, g⟩ :=
   p.transverse_sphere.exists_straightening p.transverse_sphere.closed.isCompact isOpen_univ
     (subset_univ _)
 obtain ⟨z, K, c, u⟩ :=
   Straightening.SmoothIdentityGerm.inverse (fun y => (a y).toSmoothIdentityGerm) j g
 let I := Icc (-1 : ℝ) 1; obtain ⟨σ, e⟩ := schedule (A := I) (Icc_mem_nhds (by norm_num) (by norm_num)) u
 let V := I ×ˢ L; let w := j; let k : IsCompact V := isCompact_Icc.prod j; let v := Straightening.shift_inverse e; let a' := outerSupport (σ := σ) g (fun y => (a y).toSmoothIdentityGerm)
 let E(b : ℝ) := onChart.transfer RadialCoordinates.radial k (subset_univ _) a' v b
 let X := radial '' V; let h : IsClosed X := (k.image_of_continuousOn (radial.continuousOn.mono (subset_univ _))).isClosed
 let n : 0 ∈ Xᶜ := by
    rintro ⟨a, c, e⟩; exact (show radial a ≠ 0 from radial.mem_target trivial) (show _ from e)
 let d : AmbientSpace≃ₘ[ℝ] AmbientSpace := (E 1).diffeo
 let i : (d : AmbientSpace→AmbientSpace)=ᶠ[𝓝 0] id :=
   eventuallyEq_of_mem (h.isOpen_compl.mem_nhds n) (fun _ z => onChart.fixed_off_image radial a' _ z
       _)
 let l (x : ThreeSphere) : d ∘ radial=ᶠ[𝓝 (0, x)] radial ∘ tag f := by
    filter_upwards [continuousAt_fst.eventually σ.finish] with y t; exact (onChart.apply (f := Straightening.shift σ f) radial (mem_univ y) 1).trans (congrArg radial (Prod.ext rfl (congrArg f (Prod.ext t rfl))))
 refine ⟨d, TubeSlices.OrientationPreserving.of_eventually_id 0 i, fun x => ?_, fun x t => ?_⟩
 · by_cases h : x = 0; subst x; rw [i.self_of_nhds]; rfl
   obtain ⟨x, _, rfl⟩ := radial.toPartialEquiv.surjOn (a := x) h
   let a:= shift σ f (1,x); have u(x:SphereCylinder) : ‖radial x‖= Real.exp x.1:= by change ‖Real.exp x.1 • (x.2:AmbientSpace)‖=_; rw [norm_smul_of_nonneg (Real.exp_pos _).le,show ‖(x.2:AmbientSpace)‖=1 from mem_sphere_zero_iff_norm.mp x.2.prop,mul_one]
   change ‖onChart radial (Straightening.shift σ f) (1, radial x)‖ = _; rw [onChart.apply radial (mem_univ x) _, u, u]; rfl
 let m : ThreeSphere := ⟨x, t⟩; let y : SphereCylinder := (0, m); let D := radial.trans d.toPartialDiffeomorph
 have w (x : SphereCylinder) : x ∈ D.source := ⟨trivial, trivial⟩
 have k : D y = x :=
   (l m).self_of_nhds.trans ((congrArg radial (a m).tag_id).trans
       (RadialTransversality.radial_zero m))
 change (p.boundaryLink.cone.pushforward _).frame=ᶠ[𝓝 _]_; rw [← k, show p.boundaryLink.cone.pushforward _ = p.boundaryLink.cylinder.pushforward D from FramedSubmanifold.pushforward_pushforward ..]
 apply (D.eventually_iff_comp (x := y) (w y)).mpr; filter_upwards [transfer_collar p f a d l m] with h t
 apply ContinuousLinearMap.ext; intro x; obtain ⟨x, rfl⟩ := (D.tangentIso (w h)).surjective x; rw [prod_formula] at t; exact (p.boundaryLink.cylinder.pushforward_frame_apply D (w h) x).trans (DFunLike.congr_fun t x).symm

end RimCollar

end

end OAI.Geometry.Skein.BallPattern

namespace OAI.Geometry.Skein.BallPattern

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open Skein SeparatingCut SeparatingCut.Straightening EulerShift
noncomputable section

open NormalFraming Real Complex Metric OAI.Topology.AlexanderSpanier TubePlacement TubeSlices
  TubeSlices.DiskCenters RimStraightening SectorModel SectorModel.DiskPairs
open RadialCoordinates SeparatingCut.Straightening.TimeSpace SeparatingCut.FrameField CoreLoop
  SectorModel.TorusFilling BallIsotopy Manifold.IsotopyExtension

abbrev AmbientChart :=
  Manifold.SmoothPartialEquiv AmbientSpace AmbientSpace AmbientSpace AmbientSpace

end

end OAI.Geometry.Skein.BallPattern

namespace OAI.Geometry.Skein.BallPattern

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix DirectSum
open Skein SeparatingCut SeparatingCut.Straightening EulerShift
noncomputable section

open NormalFraming Real Complex Metric OAI.Topology.AlexanderSpanier TubePlacement TubeSlices
  TubeSlices.DiskCenters RimStraightening SectorModel SectorModel.DiskPairs
open RadialCoordinates SeparatingCut.Straightening.TimeSpace SeparatingCut.FrameField CoreLoop
  SectorModel.TorusFilling DiskReading BallSplitting
open DiskLabels NormalFraming.CircleSmoothness DiskLabels.Substitution DiskLabels.Restriction
  BallContraction
open SectorModel.SectorChart
open scoped NormalFraming.PolarTube

structure BallChart where
 chart : AmbientChart
 source_univ : chart.source = univ
 target_subset_disk : chart.target ⊆ disk 4
 orientationPreserving : ℬ.PreservesOrientation ℬ chart

variable {H : BallOperations} {K L : FramedLink}
namespace BallChart
variable (V : BallChart)

lemma mem_source (x : AmbientSpace) : x ∈ V.chart.source := V.source_univ.symm ▸ mem_univ _

end BallChart

end

end OAI.Geometry.Skein.BallPattern

namespace OAI.Geometry.Skein.BallPattern

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix DirectSum
open Skein SeparatingCut SeparatingCut.Straightening EulerShift
noncomputable section

open NormalFraming Real Complex Metric OAI.Topology.AlexanderSpanier TubePlacement TubeSlices
  TubeSlices.DiskCenters RimStraightening SectorModel SectorModel.DiskPairs
open RadialCoordinates SeparatingCut.Straightening.TimeSpace SeparatingCut.FrameField CoreLoop
  SectorModel.TorusFilling DiskReading
open DiskLabels NormalFraming.CircleSmoothness DiskLabels.Substitution DiskLabels.Restriction
  BallContraction
open scoped NormalFraming.PolarTube
open SectorModel SectorModel.SectorChart SectorModel.ProductSurface
open BallChart
variable {H : BallOperations} {K : FramedLink}

namespace BallChart
variable {B : TubeSlices.DefiningMap} {P : NormalRotation} {ε r : ℝ} {J : PairedLayout ε P B r}
  {s : Surface}
variable (V : BallChart) (p : AnnuliAndDisks J s)

structure FramedLayout (p : AnnuliAndDisks J s) where
    collar : RimCollar s p.boundaryLink
    pairedFrames : PairedFrames J s
    fillings : DisjointFillings pairedFrames
    radialBounds : RadialBounds ε r J.offset
    framedPattern : FramedPattern s p

end BallChart

end

end OAI.Geometry.Skein.BallPattern

namespace OAI.Geometry.Skein.BallPattern

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix DirectSum
open Skein SeparatingCut SeparatingCut.Straightening EulerShift
noncomputable section

open NormalFraming Real Complex Metric OAI.Topology.AlexanderSpanier TubePlacement TubeSlices
  TubeSlices.DiskCenters RimStraightening SectorModel SectorModel.DiskPairs
open RadialCoordinates SeparatingCut.Straightening.TimeSpace SeparatingCut.FrameField CoreLoop
  SectorModel.TorusFilling DiskReading
open DiskLabels NormalFraming.CircleSmoothness DiskLabels.Substitution DiskLabels.Restriction
  BallContraction
open scoped NormalFraming.PolarTube
open SectorModel SectorModel.SectorChart SectorModel.ProductSurface SectorModel.Tangle
open CircleCoordinates.ComplexCoordinates TubeSlices.ChartRadius BallChart
variable {B : TubeSlices.DefiningMap} {P : NormalRotation} {ε r W : ℝ} {J : PairedLayout ε P B r}
  {s : Surface}
namespace Conormal
local notation "d"=> Tangle.width
abbrev ScaledLayout (J : PairedLayout ε P B r) (W : ℝ) :=
  TubeSlices.ScaledLayout J (normalScale ε Tangle.width J.offset r) W

structure PrescribedFrame (J : PairedLayout ε P B r) (A : Conormal.ScaledLayout J W) (s : Surface) :
    Prop where
 width_bound : 2 ≤ W
 mem_support x : toFour x ∈ s.support ↔ ∃ i, x ∈ A.pulledMap.fiber (J.level i)
 frame_eq x (i : Bool) : x ∈ A.pulledMap.fiber (J.level i)→
       (s.frame (toFour x)).comp toFour.toContinuousLinearMap = r⁻¹ • (orientedNormal i).toContinuousLinearMap.comp (fderiv ℝ A.pulledMap.toFun x)

namespace PrescribedFrame
variable {A : Conormal.ScaledLayout J W} (u : PrescribedFrame J A s)
include u
theorem pattern : AnnuliAndDisks J s := by
 apply AnnuliAndDisks.of_scaledLayout (A := A) u.width_bound; intro x; rw [mem_iUnion]; exact u.mem_support x
-- Formula at disk planes.
include u
private lemma mem_level_of_center (x : ComplexPlanePair) (p : ‖toFour x‖ ≤ 1+ε)
    (i : DefiningMap.PairIndex J.numPairs) (w : x.1 = center i) :
    x ∈ A.pulledMap.fiber (J.level i.2) ∧ fderiv ℝ A.pulledMap.toFun x =
      (A.pulledMap.slice |> fun p => (fderiv ℝ p (center i))).comp
      (ContinuousLinearMap.fst ℝ ℂ ℂ) := by
 let a:= J.disk_lt_aperture (x:=x) (i:=i) w; have k: ‖x.2‖≤W:=by nlinarith only [u.width_bound,norm_toFour_sq x,sq_nonneg ‖x.1‖,J.toSmallWidth.le_bound,p,norm_nonneg (toFour x)]
 have m : (x.1, (0 : ℂ)) ∈ A.pulledMap.fiber (J.level i.2) :=
   w ▸ ((DefiningMap.mem_sliceFiber.mp (A.pairedFibers.mem_sliceFiber i)).2)
 let t := A.vertical_at_aperture i.2 x a.le k
 refine ⟨t.1.mpr m, ?_⟩; rw [(t.2 m).fderiv_eq]; exact (( (@id _ (fderiv_comp (x := x) (f := Prod.fst) (g := A.pulledMap.slice) ( A.pulledMap.contDiffAt_slice (DefiningMap.mem_sliceDomain (x := x.1) (w ▸ A.pairedFibers.mem_sliceFiber i))|>.differentiableAt (by simp)) differentiableAt_fst ))).trans (by rw [w, fderiv_fst]))

private def normalDeriv (_u : PrescribedFrame J A s) (i : DefiningMap.PairIndex J.numPairs) : ℂ≃L[ℝ]ℂ := let v := A.pairedFibers.det_ne_zero i; ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr (Reframing.bijective_of_det_ne_zero _ v).1) (LinearMap.range_eq_top.mpr (Reframing.bijective_of_det_ne_zero _ v).2)

open SectorModel.Reframing
local notation "Η" => fderiv ℝ A.pulledMap.slice
private def inverseScaling {J : PairedLayout ε P B r} : Reframing.NormalPlane≃L[ℝ]Reframing.NormalPlane :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 r⁻¹ (inv_ne_zero J.radii.radius_pos.ne'))

private def orientedFrame (i : DefiningMap.PairIndex J.numPairs) :=
  ((normalDeriv u i).trans (orientedNormal i.2)).trans (inverseScaling (J := J))

lemma nonempty_pairedFrames : Nonempty (PairedFrames J s) := by
 have v0 : 0<(inverseScaling (J:=J)).toContinuousLinearMap.det:= by change 0<LinearMap.det (r⁻¹ • (LinearMap.id : Reframing.NormalPlane→ₗ[ℝ]Reframing.NormalPlane)); rw [LinearMap.det_smul,LinearMap.det_id,mul_one]; apply pow_pos (inv_pos.mpr J.radii.radius_pos)
 refine ⟨(orientedFrame u), fun i => ?_, fun i y w e => ?_⟩
 · have q (i : DefiningMap.PairIndex J.numPairs) :
       (DiskPairs.normalMatrix (orientedFrame u i)).det =
         (inverseScaling (J := J)).toContinuousLinearMap.det*
         ((basisOn i.2).toContinuousLinearMap.det*(Η (center i)).det) := by
       have h :
           LinearMap.det ((TubePlacement.complexCoords.symm.toContinuousLinearMap.comp
                 ((Η (center i)).comp
                   TubePlacement.complexCoords.toContinuousLinearMap)).toLinearMap) =
             (Η (center i)).det :=
         LinearMap.det_conj ((Η (center i)).toLinearMap)
           TubePlacement.complexCoords.symm.toLinearEquiv
       change ((inverseScaling (J := J)).toContinuousLinearMap.comp ((basisOn i.2).toContinuousLinearMap.comp (TubePlacement.complexCoords.symm.toContinuousLinearMap.comp ((Η (center i)).comp TubePlacement.complexCoords.toContinuousLinearMap)))).det = _; rw [det_comp, det_comp, (show (ContinuousLinearMap.comp _ _).det = _ from h)]
   let s := basisOn_det; have hG : (basisOn true).toContinuousLinearMap.det = 1 := Reframing.det_identity; have h₁ := A.pairedFibers.same_sign i
   rw [q, q]; change _ * ( (basisOn true).toContinuousLinearMap.det *_) * (_ * ((basisOn false).toContinuousLinearMap.det * _)) < _
   nlinarith only [mul_neg_of_pos_of_neg (mul_pos v0 v0) (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hG.symm ▸ one_pos) basisOn_det) h₁)]
 obtain ⟨x, rfl⟩ := toFour.surjective y; apply ContinuousLinearMap.ext; intro v; obtain ⟨v, rfl⟩ := toFour.surjective v
 obtain ⟨a, t⟩ := mem_level_of_center u x e i ((z_toFour x).symm.trans w); let f := u.frame_eq x i.2 a; rw [t] at f
 exact (DFunLike.congr_fun f v).trans (congrArg (orientedFrame u i) ((z_toFour v).symm))

open SectorModel.Tangle
local notation "C"=> SectorChart.chart J
local notation "Π"=> NormalFraming.PolarTube.Tube
variable (G : SectorChart.RadialBounds ε r J.offset)

private abbrev chartPoint (x:Π) := toFour.symm (C x)
include G
omit u in
private lemma value_at_chartPoint (_u : PrescribedFrame J A s) (x:Π) (a : x.2 ∈ openBox) :
    PrescribedFrame.chartPoint (J := J) x ∈ A.pulledMap.domain ∧ A.pulledMap.toFun
      (PrescribedFrame.chartPoint (J := J) x) = ChartRadius.offsetPoint r J.offset x.2 := by
 obtain h := radius_bound J G x.2 (SectorChart.openBox_subset a)
 unfold PrescribedFrame.chartPoint; rw [chart_apply, toFour.symm_apply_apply]
 change _ ∧ B.toFun (A.chart _) = _
 let y := ChartRadius.offsetPoint r J.offset x.2; let z := P.polarFrame x.1 y.re (ChartRadius.normalPoint r J.offset x.2)
 have R : A.chart (ChartRadius.chartPoint ε d r J.offset P x.2 x.1) = z :=
   ChartRadius.chart_chartPoint J.toSmallWidth J.smallOffset width_pos x.2 h.1.1.le rfl A x.1
 have j: |Real.exp y.re-1|≤5*ε:= by apply abs_le.mpr; have l:=J.toSmallWidth.pos; constructor <;> linarith only [(show 1-2*ε< Real.exp y.re from h.1.1),(show Real.exp y.re<1+ε from h.1.2),l]
 have u := J.map_on_collar x.1 y.re (ChartRadius.normalPoint r J.offset x.2) j h.2.le; exact ⟨show A.chart (ChartRadius.chartPoint ε d r J.offset P x.2 x.1) ∈ B.domain from R.symm ▸ u.1, (congrArg B.toFun R).trans u.2⟩

private lemma mem_fiber_chartPoint (x:Π) (a : x.2 ∈ openBox) (i) :
    (PrescribedFrame.chartPoint (J := J) x) ∈ A.pulledMap.fiber (J.level i) ↔ x.2.2 =
      Tangle.corePoint i := by
 obtain ⟨s, h⟩ := value_at_chartPoint G u x a; change _ ∧ A.pulledMap.toFun _ = J.level i ↔ _; rw [and_iff_right s, h]; change J.offset+ r • _ = J.offset + r • Tangle.corePoint i ↔ _; rw [add_right_inj]; exact (smul_right_injective _ J.radii.radius_pos.ne').eq_iff

private lemma derivative_at_chartPoint (x:Π) (a : x.2 ∈ openBox)
    (v : NormalFraming.PolarTube.Model) :
 fderiv ℝ A.pulledMap.toFun (PrescribedFrame.chartPoint (J := J) x)
   (toFour.symm ((SectorChart.chart J).tangent x v)) = r • v.2.2 := by
 let S : NormalFraming.PolarTube.TubeChart := C; let D := PrescribedFrame.chartPoint (J := J)
 let f:Π→ℂ := fun y => J.offset+r • y.2.2
 have w : ContMDiffAt 𝓘(ℝ, NormalFraming.PolarTube.Model) 𝓘(ℝ, ℂ) ∞ (A.pulledMap.toFun ∘ D) x :=
   ((A.pulledMap.smoothAt _ (value_at_chartPoint G u x a).1).contMDiffAt).comp x
     ((toFour.symm.contDiff.contMDiff.contMDiffAt).comp x ((SectorChart.chart J).contMDiffAt
         ((source_univ J).symm ▸ mem_univ _)))
 have q : A.pulledMap.toFun ∘ D=ᶠ[𝓝 x] f :=
   ((continuousAt_snd (p := x)).eventually (isOpen_box.eventually_mem a)).mono
     (fun y m => (value_at_chartPoint G u y m).2)
 let Φ := ContinuousLinearMap.snd ℝ ℝ ℂ; let ψ := ContinuousLinearMap.snd ℝ (Euclidean 1) SectorModel.Ambient
 have h : mfderiv 𝓘(ℝ, NormalFraming.PolarTube.Model) 𝓘(ℝ, ℂ) f x = r • Φ.comp ψ := by
    change mfderiv _ _ ((fun z : SectorModel.Ambient => J.offset+r • z.2) ∘ Prod.snd) x = _; rw [modelWithCornersSelf_prod (E := Euclidean 1) (F := SectorModel.Ambient)]
    let a := ((hasFDerivAt_const (𝕜 := ℝ) J.offset x.2).add (r • Φ).hasFDerivAt); erw [mfderiv_comp x a.differentiableAt.mdifferentiableAt mdifferentiableAt_snd, mfderiv_eq_fderiv, a.fderiv, mfderiv_snd]; ext; simp; rfl
 have l := q.mfderiv_eq (I := 𝓘(ℝ, NormalFraming.PolarTube.Model)) (I' := 𝓘(ℝ, ℂ)); rw [h] at l
 let d' := (SectorChart.chart J).mdifferentiableAt (x := x) (by simp) ((source_univ J).symm ▸ mem_univ _); let η := toFour.symm.differentiableAt (x := C x)
 unfold D PrescribedFrame.chartPoint at l; rw [mfderiv_comp x ((A.pulledMap.smoothAt _ (value_at_chartPoint G u x a).1).contMDiffAt.mdifferentiableAt (by simp)) (η.mdifferentiableAt.comp x d')] at l; erw [mfderiv_comp x η.mdifferentiableAt d', mfderiv_eq_fderiv, mfderiv_eq_fderiv, toFour.symm.fderiv] at l; exact DFunLike.congr_fun l v

private lemma chartPoint_mem_support (x:Π) (a : x.2 ∈ openBox) :
    C x ∈ s.support ↔ ∃ i, x.2.2 = Tangle.corePoint i := by
 nth_rw 1 [← toFour.apply_symm_apply (C x), u.mem_support]; exact exists_congr fun i => mem_fiber_chartPoint u G x a i

lemma framedPattern : FramedPattern s u.pattern := by
 constructor; rintro x a
 by_cases h : x.2 ∈ Tangle.corePair.support; swap
 · rw [s.frame_zero_off_support _ (mt ((chartPoint_mem_support u G x a).mp) (mt (Tangle.mem_corePair _).2 h)), (Rotation.surface _).frame_zero_off_support _ (mt (Rotation.mem_surface Tangle.corePair x).mp h)]; rfl
 obtain ⟨i, p⟩ := (Tangle.mem_corePair _).1 h; have q := u.frame_eq (PrescribedFrame.chartPoint (J := J) x) i ((mem_fiber_chartPoint u G x a i).mpr p)
 apply ContinuousLinearMap.ext; intro v
 let R := (SectorChart.chart J).tangent x v; let m := DFunLike.congr_fun q (toFour.symm R);
 change s.frame _ R = _
 rw [Rotation.frame_surface, Tangle.frame_corePair p]
 change s.frame (toFour (toFour.symm _)) (toFour (toFour.symm R)) = r⁻¹ • orientedNormal i
   ((fderiv ℝ A.pulledMap.toFun _) (toFour.symm R)) at m
 rw [toFour.apply_symm_apply, toFour.apply_symm_apply, derivative_at_chartPoint u G x a v, map_smul, inv_smul_smul₀ J.radii.radius_pos.ne'] at m; exact m

lemma nonempty_framedLayout : Nonempty (BallChart.FramedLayout u.pattern) := by
  obtain ⟨a⟩ := RimCollar.nonempty_of_pattern u.pattern; obtain ⟨f⟩ := u.nonempty_pairedFrames; exact ⟨a, f, (SectorModel.TorusFilling.DisjointTori.nonempty_disjointFillings f).some, G, u.framedPattern G⟩

end PrescribedFrame

end Conormal

end

end OAI.Geometry.Skein.BallPattern
