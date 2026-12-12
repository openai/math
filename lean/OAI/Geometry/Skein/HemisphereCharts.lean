import Mathlib.Analysis.Complex.OperatorNorm
import OAI.Geometry.Skein.FramedIsotopy

/-!
Stereographic charts on the two hemispheres give explicit normal frames and disk charts for the
testing link.
-/

namespace OAI.Geometry.Skein.Unlink

open scoped ContDiff _root_.Manifold _root_.Topology Function Real Matrix
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut RadialCoordinates
open Sector Sector.Meridian

noncomputable section

open Sector.Meridian.Arc Sector.Meridian.Transport DiskLabels.SphereCharts
open _root_.OAI.Geometry.Skein.ProductCharts (axes)
open _root_.OAI.Geometry.Skein.Sector.Meridian.PhasedBoundaryLink (locus)
variable (A : AxisChart.OrthogonalMap)

abbrev tiltedAxis := arc.tilt A

variable (b : Bool)

abbrev logRadius : ℝ := ParallelTori.axis 0 b

def signedHeight (A : AxisChart.OrthogonalMap) : AmbientSpace→L[ℝ] ℝ :=
  height.comp A.symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma signedHeight_apply (x : ThreeSphere) :
    signedHeight A ((AxisChart.sphereIso A) x) = height x :=
  congrArg height (A.symm_apply_apply _)

def stereoChart := stereographic.trans (AxisChart.sphereIso A).toPartialDiffeomorph

lemma component_parametrization (z) (x) :
    (tiltedAxis A).corePoint z x = stereoChart A (Real.exp (logRadius z) • (x : ℂ), 0) := by
 change stereoChart A (AxisChart.radialTube (x, locus z)) = _; unfold AxisChart.radialTube; congr 1

private abbrev radius (b : Bool) := Real.exp (logRadius b)

lemma radius_pos (b : Bool) : 0 < radius b := Real.exp_pos _

lemma normSq_on_circle (z:ℝ) (x:Circle) : normSq (z • (x:ℂ),0)=z^2 := by simp [normSq]
-- Sign hemisphere arithmetic.
def denominator (b : Bool) := (side b)*(radius b^2-1)

lemma denominator_pos : 0 < denominator b := by
 have p := AxisChart.core_radii_order
 cases b
 · unfold denominator side; have p : radius false < 1 := Real.exp_lt_one_iff.mpr (by norm_num [ParallelTori.axis]); nlinarith [radius_pos false]
 unfold denominator side; have p : 1 < radius true := Real.one_lt_exp_iff.mpr (by norm_num [ParallelTori.axis]); nlinarith [radius_pos true]

lemma signedHeight_pos (u) : 0 < side b* signedHeight A ((tiltedAxis A).corePoint b u) := by
 rw [component_parametrization]; change 0 < _*signedHeight A ((AxisChart.sphereIso A) (inverseProject _)); rw [signedHeight_apply, height_inverseProject, normSq_on_circle]; rw [←mul_div_assoc]; apply div_pos (denominator_pos b); positivity

def hemisphere := (hemisphereChart b).trans (AxisChart.sphereIso A).toPartialDiffeomorph

@[simp] lemma hemisphere_source : (hemisphere A b).source = univ := by
  simp [hemisphere, hemisphereChart]

lemma stereoChart_mem (x : ThreeSphere) :
    x ∈ (hemisphere A b).target ↔ 0 < side b* signedHeight A x := by
 obtain ⟨y, h⟩ := (AxisChart.sphereIso A).surjective x; rw [←h]; change AxisChart.sphereIso A y ∈ (hemisphere _ _).target ↔ 0 < side b*signedHeight A ((AxisChart.sphereIso A) y)
 rw [signedHeight_apply]; unfold hemisphere; rw [trans_target]; simp [mem_hemisphere]; rw (transparency := .default) [show (((AxisChart.sphereIso A).toPartialDiffeomorph.symm) ((AxisChart.sphereIso A) y) : ThreeSphere) = y from (AxisChart.sphereIso A).symm_apply_apply y]

def ringRadius (b : Bool) : ℝ := 2 / denominator b*radius b

lemma ringRadius_pos : 0 < ringRadius b :=
  mul_pos (div_pos (by norm_num) (denominator_pos b)) (radius_pos b)
-- Transfer normal velocity coefficients.
lemma transition_apply (z : HorizontalSpace) :
    ((hemisphere A b).symm (stereoChart A z)) = (2/(side b * (normSq z-1))) • z := by
 let f := AxisChart.sphereIso A
 change (hemisphereChart b).symm (f.symm (f (inverseProject z))) = _; rw [f.symm_apply_apply, hemisphereChart_symm_apply, height_inverseProject, horizontal_inverseProject, smul_smul]
 have z0 : 0<normSq z+1:= by linarith [normSq_nonneg z]
 congr 1; rw [←mul_div_assoc]; by_cases i : side b*(normSq z-1) = 0
 · rw [i]; simp; rcases mul_eq_zero.mp i with l|l <;> simp [l]
 field_simp

lemma hemisphere_ring (x : Circle) :
    (hemisphere A b).symm ((tiltedAxis A).corePoint b x) = (ringRadius b • (x : ℂ), 0) := by
 rw [component_parametrization, transition_apply, normSq_on_circle]; exact Prod.ext (smul_smul ..) (smul_zero _)

lemma component_eq_ring (x : Circle) :
    (tiltedAxis A).corePoint b x = hemisphere A b (ringRadius b • (x : ℂ), 0) := by
  rw [←hemisphere_ring, (hemisphere A b).apply_symm_apply ((stereoChart_mem ..).2
        (signedHeight_pos A b x))]

lemma notMem_opposite (x : Circle) : (tiltedAxis A).corePoint b x ∉ (hemisphere A (!b)).target := by
 rw [stereoChart_mem _ _ _]; have i := signedHeight_pos A b x
 have v : side (!b)=-side b := by cases b <;> simp [side]
 rw [v, neg_mul]; linarith

variable {R : ℝ} (e : OppositeFramings.outRadius < R)

abbrev rimLink := (tiltedAxis A).rimLink (corePair e)

lemma mem_rimLink_iff (y : HorizontalSpace) :
    hemisphere A b y ∈ (rimLink A e).sheet.support ↔ ∃ x : Circle, y = (ringRadius b • (x : ℂ),
        0) := by
 have h : (hemisphere A b y) ∈ (hemisphere A b).target :=
   (hemisphere A b).mem_target (show y ∈ (hemisphere A b).source by simp)
 have V :
     (rimLink A e).sheet.support = range ((tiltedAxis A).corePoint b) ∪
       range ((tiltedAxis A).corePoint (!b)) := by
   rw [rimLink, (tiltedAxis A).support_corePair]; cases b; rw [union_comm]; rfl; rfl
 rw [V]; constructor
 · rintro (⟨x,q⟩|⟨x,q⟩)
   · refine ⟨x, (hemisphere A b).injOn_source ?_ ?_ ((q.symm.trans (component_eq_ring A b x)))⟩ <;> simp
   have v := notMem_opposite A (!b) x; rw [Bool.not_not] at v; exact (v (q.symm ▸ h)).elim
 rintro ⟨x, rfl⟩; exact Or.inl ⟨x, component_eq_ring ..⟩

def stereographicFactor : ℝ := 2/denominator b

def radialDerivative : ℝ := -2 * side b * radius b * (radius b ^ 2+1)/denominator b ^2

lemma stereographicFactor_pos : 0 < stereographicFactor b := div_pos (by norm_num) (denominator_pos b)

lemma radialDerivative_ne_zero : radialDerivative b ≠ 0 := by
 have v := denominator_pos b
 have i : side b ≠ 0 := left_ne_zero_of_mul (by rw [side_mul_self b]; exact one_ne_zero)
 unfold radialDerivative; exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) i) (radius_pos b).ne') (ne_of_gt (by positivity))) (pow_ne_zero _ v.ne')

private lemma locus_a : axes (locus b) = (logRadius b, 0) := by
  simp [locus, parallelPoint, ParallelTori.coord, logRadius]

private lemma derivative_transition (z : Circle) (u w : ℝ) :
    (hemisphere A b).symm ((tiltedAxis A).embedding (z, axes.symm (u, w))) =
      (2/(side b*(Real.exp u ^2+w^2-1))) • ((Real.exp u • (z : ℂ) : ℂ), w) := by
 rw [show ((tiltedAxis A).embedding _) = _ from (show _ = stereoChart A (AxisChart.radialTube (z, axes.symm (u, w))) from rfl), transition_apply, AxisChart.radialTube]; simp [normSq]

lemma tangent_inverse (z : Circle) (p w : ℝ) :
 (( (hemisphere A b).symm.tangent ((tiltedAxis A).corePoint b z))
     (((tiltedAxis A).embedding.tangent (z, locus b)) (0, axes.symm (p, w)))) =
   (((radialDerivative b*p) • (z : ℂ)), stereographicFactor b*w) := by
 let Y : ℝ → DiskLabels.NormalPlane := fun t => (locus b)+ t • axes.symm (p, w)
 let X : ℝ → OpenSolidTorus := fun a => (z, Y a)
 have Y₀ : Y 0=locus b:=by simp [Y]
 have α : ContDiff ℝ ∞ Y := contDiff_const.add (contDiff_id.smul contDiff_const)
 have k : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,SolidTorusModel) ∞ X := by rw [modelWithCornersSelf_prod]; exact contMDiff_const.prodMk α.contMDiff
 have j : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, SolidTorusModel) X 0 (1 : ℝ) = (0, axes.symm (p, w)) := by
   have d :=
     mfderiv_prodMk (f := fun (_ : ℝ) => z) (I' := 𝓡 1) mdifferentiableAt_const
       (α.contMDiff.mdifferentiable (by simp) 0)
   rw [← modelWithCornersSelf_prod, mfderiv_const, mfderiv_eq_fderiv] at d
   have p' : deriv Y 0 = axes.symm (p, w) := by
      have w' := (hasDerivAt_id' (0 : ℝ)).smul_const (axes.symm (p, w)); unfold Y; simpa using ((hasDerivAt_const (0 : ℝ) (locus b)).add w').deriv
   refine (DFunLike.congr_fun d (1 : ℝ)).trans (Prod.ext ?_ ?_); exacts [rfl, p']
 let B := (tiltedAxis A).embedding; let G := (hemisphere A b).symm
 let q : ℝ→HorizontalSpace := G ∘ B ∘ X
 let U : ℝ→ℝ := fun t => logRadius b+t*p; let V : ℝ→ℝ := fun t => t*w
 have t :
     ∀ x, q x = (2 / (side b*((Real.exp (U x))^2+(V x)^2-1))) • ((Real.exp (U x) • (z : ℂ) : ℂ),
         V x) := by
   intro x
   have v : axes (Y x)=(U x,V x) := by unfold Y; rw [map_add, map_smul, axes.apply_symm_apply, locus_a]; refine Prod.ext rfl ?_; change 0+_= _; rw [zero_add]; rfl
   exact Eq.trans (congrArg (fun y : DiskLabels.NormalPlane => G (B (z, y)))
       (show Y x = _ from (axes.eq_symm_apply ..).mpr v)) (derivative_transition ..)
 have z0 : B (X 0) = (tiltedAxis A).corePoint b z :=
   congrArg (fun y : DiskLabels.NormalPlane => B (z, y)) Y₀
 have d0 :=
   B.mdifferentiableAt (by simp) (show X 0 ∈ B.source from (tiltedAxis A).total.symm ▸ Set.mem_univ _)
 have g0 : (B ∘ X) 0 ∈ G.source :=
   show B (X 0) ∈ _ from z0.symm ▸ (stereoChart_mem A b _).2 (signedHeight_pos A b z)
 have eM : deriv q 0 = (((radialDerivative b*p) • (z : ℂ)), stereographicFactor b*w) := by
   have v₀: HasDerivAt U p 0:= by unfold U; simpa using ((hasDerivAt_id' (0:ℝ)).mul_const p).const_add (logRadius b)
   have v₁: HasDerivAt V w 0:= by unfold V; simpa using ((hasDerivAt_id' (0:ℝ)).mul_const w)
   have d :=
     ( ((hasDerivAt_const (x := 0) (2 : ℝ)).div
           ((((v₀.exp.pow 2).add (v₁.pow 2)).sub_const 1).const_mul (side b)) (show side b *
             (Real.exp (U 0)^2+ V 0^2-1) ≠
             0 from (by simpa [U, V, denominator, radius] using (denominator_pos b).ne'))).smul
         ((v₀.exp.smul_const (z : ℂ)).prodMk v₁)).deriv

   rw [funext t]; refine Eq.trans d ?_; simp [U, V, stereographicFactor, radialDerivative, denominator, radius]
   have P : (↑(side b) * (Complex.exp ↑(logRadius b)^2-1) : ℂ) ≠ 0 := by
     have j : (↑(denominator b):ℂ)≠0:= by exact_mod_cast (denominator_pos b).ne'
     simpa [denominator, radius] using j
   field_simp [P]; ring
 let t' := k.mdifferentiable (by simp) 0
 have h := mfderiv_comp 0 (G.mdifferentiableAt (by simp) g0) (d0.comp 0 t')
 rw [mfderiv_comp 0 d0 t'] at h
 have i := DFunLike.congr_fun h (1 : ℝ)
 rw [mfderiv_eq_fderiv] at i
 change deriv q 0 = G.tangent _ (B.tangent (X 0) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, SolidTorusModel) X 0
       (1 : ℝ))) at i
 rw [j, Function.comp_apply, z0, show X 0 = (z, locus b) from Prod.ext rfl Y₀] at i; exact i.symm.trans eM

lemma tangent_hemisphere (z : Circle) (p w : ℝ) :
    (hemisphere A b).tangent (ringRadius b • (z : ℂ), 0) (p • (z : ℂ), w) =
      ((tiltedAxis A).embedding.tangent (z, locus b)) (0, axes.symm (p/radialDerivative b,
          w/stereographicFactor b)) := by
 rw [← hemisphere_ring A]
 have i := tangent_inverse A b z (p/radialDerivative b) (w/stereographicFactor b)
 rw [mul_comm (radialDerivative b), mul_comm (stereographicFactor b), div_mul_cancel₀ _
     (radialDerivative_ne_zero b), div_mul_cancel₀ _ (stereographicFactor_pos b).ne'] at i
 rw [←i]; let c := (hemisphere A b).symm
 exact ((c.tangentIso (x := (tiltedAxis A).corePoint b z) (stereoChart_mem A b _|>.2
         (signedHeight_pos A b z))).symm_apply_apply _)

lemma frame_ring (z : Circle) (p w : ℝ) :
    (rimLink A e).sheet.frame (hemisphere A b (ringRadius b • (z : ℂ), 0))
      ((hemisphere A b).tangent (ringRadius b • (z : ℂ), 0) (p • (z : ℂ), w)) =
      basisOn b (axes.symm (p/radialDerivative b, w/stereographicFactor b)) := by
 rw [← component_eq_ring, tangent_hemisphere]; exact (tiltedAxis A).corePoint_frame e z b (0, axes.symm (p/radialDerivative b, w/stereographicFactor b))

end

end OAI.Geometry.Skein.Unlink

namespace OAI.Geometry.Skein.Unlink

open scoped ContDiff _root_.Manifold _root_.Topology Function Real
open Function Set Filter _root_.Topology Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut RadialCoordinates
open Sector Sector.Meridian

noncomputable section

open DiskLabels.SphereCharts Sector.Meridian.Arc Sector.Meridian.Transport
open _root_.OAI.Geometry.Skein.ProductCharts (axes)
namespace HalfBall

abbrev E4 := ℝ × HorizontalSpace

abbrev RadialChart := Manifold.SmoothPartialEquiv E4 AmbientSpace E4 AmbientSpace

variable (A : AxisChart.OrthogonalMap) (b : Bool)

private def productChart : Manifold.SmoothPartialEquiv E4 CylinderModel E4 SphereCylinder := {
 __ := (refl ℝ ℝ).toPartialEquiv.prod (hemisphere A b).toPartialEquiv
 open_source := isOpen_univ.prod (hemisphere A b).open_source
 open_target := isOpen_univ.prod (hemisphere A b).open_target
 contMDiffOn_toFun := by
  rw [←chartedSpaceSelf_prod]; let : ChartedSpace E4 E4 := prodChartedSpace ℝ ℝ HorizontalSpace HorizontalSpace
  exact (ProductCharts.prod (refl ℝ ℝ) (hemisphere A b)).contMDiffOn
 contMDiffOn_invFun := by
  rw [←chartedSpaceSelf_prod]; let : ChartedSpace E4 E4 := prodChartedSpace ℝ ℝ HorizontalSpace HorizontalSpace
  exact (ProductCharts.prod (refl ℝ ℝ) (hemisphere A b)).symm.contMDiffOn }

private def logRadius (x : ℝ) := -Real.exp (-x)

private lemma strictMono_logRadius : StrictMono logRadius :=
  fun _ _ v => neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg v))

private lemma logRadius_neg (x) : HalfBall.logRadius x < 0 := neg_lt_zero.mpr (Real.exp_pos _)

@[fun_prop] private lemma smooth_logRadius : ContDiff ℝ ∞ logRadius := by
  unfold HalfBall.logRadius; fun_prop

private def radialRescaling : Manifold.SmoothPartialEquiv E4 E4 E4 E4 := {
 toFun x := (HalfBall.logRadius x.1, x.2)
 invFun x := (-Real.log (-x.1), x.2)
 source := univ
 target := Prod.fst ⁻¹' Iio 0
 open_source := isOpen_univ
 open_target := isOpen_Iio.preimage continuous_fst
 map_source' := fun x _ => logRadius_neg x.1
 map_target' := fun x _ => trivial
 left_inv':=by intro x p; simp [HalfBall.logRadius]
 right_inv':=by intro x p; exact Prod.ext (by dsimp [HalfBall.logRadius]; rw [neg_neg,Real.exp_log (neg_pos.mpr (show x.1<0 from p)),neg_neg]) rfl
 contMDiffOn_toFun := (((smooth_logRadius).comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
 contMDiffOn_invFun := fun x i => ((show ContDiffAt ℝ ∞ (fun x : E4 => (-Real.log (-x.1), x.2)) x from ((contDiffAt_fst.neg.log (neg_pos.mpr (show x.1 < 0 from i)).ne').neg).prodMk contDiffAt_snd).contMDiffAt).contMDiffWithinAt }

private def radialProduct : Manifold.SmoothPartialEquiv E4 CylinderModel E4 SphereCylinder :=
  radialRescaling.trans (productChart A b)

private lemma source_radialProduct : (radialProduct A b).source = univ :=
  eq_univ_of_forall (fun x => ⟨trivial, trivial, (show (radialRescaling x).2 ∈
          _ from (hemisphere_source A b).symm ▸ mem_univ x.2)⟩)

private lemma target_radialProduct (x : SphereCylinder) :
    x ∈ (radialProduct A b).target ↔ x.2 ∈ (hemisphere A b).target ∧ x.1 < 0 := by
 apply Iff.intro (fun h => ⟨h.1.2, h.2⟩) (fun h => ⟨⟨trivial, h.1⟩, h.2⟩)

private def halfBallChart : RadialChart := (radialProduct A b).trans RadialCoordinates.radial

@[simp] private lemma source_halfBallChart : (halfBallChart A b).source = univ := by
  simp [halfBallChart, source_radialProduct, show RadialCoordinates.radial.source = univ from rfl]

def halfSpace (A : AxisChart.OrthogonalMap) (b : Bool) := (side b • signedHeight A) ⁻¹' Ioi 0

def halfBall := disk 4 ∩ halfSpace A b

private lemma target_halfBallChart : (halfBallChart A b).target = halfBall A b := by
 ext x; by_cases m : x = 0
 · subst x; simp [halfBallChart, halfBall, halfSpace, show 0 ∉ RadialCoordinates.radial.target from fun h => h rfl]
 have e : x ∈ radial.target := m; rw [← RadialCoordinates.radial.apply_symm_apply e]; generalize RadialCoordinates.radial.symm x = z
 have t : RadialCoordinates.radial z ∈ halfSpace A b ↔ z.2 ∈ (hemisphere A b).target := by
    rw [stereoChart_mem]; change 0 < side b*signedHeight A (Real.exp z.1 • _ ) ↔ _; rw [map_smul, smul_eq_mul, mul_left_comm]; exact mul_pos_iff_of_pos_left (Real.exp_pos _)
 rw [halfBallChart, trans_target]; simp only [mem_inter_iff, mem_preimage];
 rw [and_iff_right (radial.mem_target (x := z) (by trivial)), RadialCoordinates.radial.symm_apply_apply (by trivial), target_radialProduct, halfBall, mem_inter_iff, t, radial_mem_disk]; tauto

private def smoothFloor (t : ℝ) := 1 + Real.smoothTransition t*(t-1)

private lemma smoothFloor_eq_self {t : ℝ} (i : 1 ≤ t) : smoothFloor t = t := by
  rw [smoothFloor, Real.smoothTransition.one_of_one_le i]; ring

@[fun_prop] private lemma smooth_smoothFloor : ContDiff ℝ ∞ smoothFloor :=
  contDiff_const.add (Real.smoothTransition.contDiff.mul (contDiff_id.sub contDiff_const))

private lemma smoothFloor_pos (x : ℝ) : 0 < smoothFloor x := by
 unfold smoothFloor; rcases le_or_gt x 0 with h|h
 · rw [Real.smoothTransition.zero_of_nonpos h]; simp
 have u:= transition_mem x; rcases u.1.eq_or_lt with t|t; rw [t.symm,zero_mul]; linarith
 nlinarith [u.2]

private def radialScale (x : ℝ) := ringRadius b/√(smoothFloor x)

private lemma radialScale_pos (x : ℝ) : 0 < radialScale b x :=
  div_pos (ringRadius_pos b) (Real.sqrt_pos.mpr (smoothFloor_pos _))

private lemma smooth_radialScale : ContDiff ℝ ∞ (radialScale b) :=
  contDiff_const.div (smooth_smoothFloor.sqrt (fun _ => (smoothFloor_pos _).ne'))
    (fun _ => (Real.sqrt_pos.mpr (smoothFloor_pos _)).ne')

private def reorder : DiskLabels.SplitSpace ≃ₘ[ℝ] E4 := by
 let g := fun x : DiskLabels.SplitSpace => ((axes x.2).1+ ‖x.1‖^2, planeToComplex x.1, (axes x.2).2)
 let f := fun x : E4 => (planeToComplex.symm x.2.1, axes.symm (x.1-‖x.2.1‖^2, x.2.2))
 refine {
  toFun := g
  invFun := f
  left_inv:=fun ⟨x,y⟩=> by dsimp only [f,g]; rw [planeToComplex.symm_apply_apply, planeToComplex.norm_map,add_sub_cancel_right]; exact Prod.ext rfl (axes.symm_apply_apply _)
  right_inv:=fun x=>by dsimp only [f,g]; rw [axes.apply_symm_apply,planeToComplex.symm.norm_map,planeToComplex.apply_symm_apply]; simp
  contMDiff_toFun := ?_
  contMDiff_invFun := ?_ }
 · have i : ContDiff ℝ ∞ g :=
     ((contDiff_fst.comp (axes.contDiff.comp contDiff_snd)).add
         ((contDiff_norm_sq (𝕜 := ℝ)).comp contDiff_fst)).prodMk
     ((planeToComplex.contDiff.comp contDiff_fst).prodMk (contDiff_snd.comp (axes.contDiff.comp contDiff_snd)))
   exact i.contMDiff
 have i : ContDiff ℝ ∞ f :=
   (planeToComplex.symm.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
     (axes.symm.contDiff.comp ((contDiff_fst.sub ((contDiff_norm_sq (𝕜 := ℝ)).comp
           (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)))
 exact i.contMDiff

private def scaleHorizontal : E4≃ₘ[ℝ] E4 := by
 refine {
 toFun x := (x.1, radialScale b x.1 • x.2.1, x.2.2)
 invFun x := (x.1, (radialScale b x.1)⁻¹ • x.2.1, x.2.2)
 left_inv x := Prod.ext rfl (Prod.ext (inv_smul_smul₀ (radialScale_pos _ _).ne' _) rfl)
 right_inv x := Prod.ext rfl (Prod.ext (smul_inv_smul₀ (radialScale_pos _ _).ne' _) rfl)
 contMDiff_toFun := (contDiff_fst.prodMk ((((smooth_radialScale b).comp contDiff_fst).smul (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))).contMDiff
 contMDiff_invFun := (contDiff_fst.prodMk (((((smooth_radialScale b).comp contDiff_fst).inv (fun x : E4 => (radialScale_pos _ _).ne')).smul (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))).contMDiff }

-- Stem frame normalization via rotating normal--two disjoint compression laws.
private def frameScale (x : DiskLabels.NormalPlane) :=
  -2*smoothFloor (‖x‖^2)/ringRadius b * radialDerivative b

private lemma frameScale_ne_zero (x) : frameScale b x ≠ 0 :=
  mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (smoothFloor_pos _).ne')
      (ringRadius_pos b).ne') (radialDerivative_ne_zero b)

@[fun_prop] private lemma smooth_frameScale : ContDiff ℝ ∞ (frameScale b) :=
  (((contDiff_const.mul (smooth_smoothFloor.comp (contDiff_norm_sq (𝕜 := ℝ)))).div_const _).mul
      contDiff_const)

private abbrev matrix (x : DiskLabels.NormalPlane) (u : DiskLabels.NormalPlane) :=
  axes ((basisOn b).symm (DiskLabels.normalFactor x • u))

private def changeFrame (x : DiskLabels.NormalPlane) (u : DiskLabels.NormalPlane) :=
  axes.symm (frameScale b x*(matrix b x u).1, stereographicFactor b*(matrix b x u).2)

private def inverseFrame (x : DiskLabels.NormalPlane) (u : DiskLabels.NormalPlane) :=
  (DiskLabels.normalFactor x)⁻¹ • basisOn b (axes.symm ((axes u).1/frameScale b x,
        (axes u).2/stereographicFactor b))

private lemma change_inverse (x : DiskLabels.NormalPlane) (u : DiskLabels.NormalPlane) :
    changeFrame b x (inverseFrame b x u) = u := by
 unfold changeFrame matrix inverseFrame; rw [smul_inv_smul₀ (DiskLabels.normalFactor_pos _).ne', (basisOn _).symm_apply_apply, axes.apply_symm_apply]
 have h (x y:ℝ) (i:y≠0) : y*(x/y)=x := by field_simp
 erw [h _ _ (frameScale_ne_zero b _), h _ _ (stereographicFactor_pos _).ne']; exact axes.symm_apply_apply _

private lemma inverse_change (x u) : inverseFrame b x (changeFrame b x u) = u := by
 unfold inverseFrame changeFrame matrix; rw [axes.apply_symm_apply]
 erw [mul_div_cancel_left₀ _ (frameScale_ne_zero b _), mul_div_cancel_left₀ _ (stereographicFactor_pos _).ne',
     axes.symm_apply_apply, (basisOn _).apply_symm_apply, inv_smul_smul₀
     (DiskLabels.normalFactor_pos _).ne']

private def changeNormal : DiskLabels.SplitSpace ≃ₘ[ℝ] DiskLabels.SplitSpace := by
 refine {
 toFun z := (z.1, changeFrame b z.1 z.2)
 invFun z := (z.1, inverseFrame b z.1 z.2)
 left_inv := fun z => Prod.ext rfl (inverse_change b _ _)
 right_inv := fun z => Prod.ext rfl (change_inverse b _ _)
 contMDiff_toFun := ?_
 contMDiff_invFun := ?_ }
 · have d : ContDiff ℝ ∞ (uncurry (matrix b)) :=
     axes.contDiff.comp ((basisOn b).symm.contDiff.comp
         (((DiskLabels.smooth_normalFactor).comp contDiff_fst).smul contDiff_snd))
   exact (contDiff_fst.prodMk (axes.symm.contDiff.comp
         ((((smooth_frameScale b).comp contDiff_fst).mul (contDiff_fst.comp d)).prodMk
           (contDiff_const.mul (contDiff_snd.comp d))))).contMDiff
 have d : ContDiff ℝ ∞ (axes ∘ (Prod.snd : DiskLabels.SplitSpace→DiskLabels.NormalPlane)) :=
   axes.contDiff.comp contDiff_snd
 exact (contDiff_fst.prodMk ((((DiskLabels.smooth_normalFactor.comp contDiff_fst).inv
         (fun x : DiskLabels.SplitSpace => (DiskLabels.normalFactor_pos _).ne')).smul
         ((basisOn b).contDiff.comp (axes.symm.contDiff.comp
   (((contDiff_fst.comp d).div ( (smooth_frameScale b).comp contDiff_fst) (fun x => (frameScale_ne_zero _ _))).prodMk ((contDiff_snd.comp d).div_const _))))))).contMDiff

-- Composed open positive or negative model f. actual precompose flip after everything.
private def Φ :=
  ((DiskLabels.splitCoordinates.toDiffeomorph.trans (changeNormal b)).trans
      (reorder.trans (scaleHorizontal b)))

private def diskChart : DiskLabels.ChartPath.LocalChart :=
  Φ b|>.toPartialDiffeomorph.trans (halfBallChart A b)

private abbrev radialParam (x : DiskLabels.NormalPlane) (u : DiskLabels.NormalPlane) :=
  (axes (changeFrame b x u)).1+‖x‖^2

private lemma coordinates_apply (x : DiskLabels.NormalPlane) (u : DiskLabels.NormalPlane) :
    Φ b (DiskLabels.splitCoordinates.symm (x, u)) = (radialParam b x u,
        (radialScale b (radialParam b x u) • planeToComplex x), (axes (changeFrame b x u)).2) := by
 let P := (DiskLabels.splitCoordinates.toDiffeomorph.symm);
 change (reorder.trans (scaleHorizontal b)) ((changeNormal b) (DiskLabels.splitCoordinates (DiskLabels.splitCoordinates.symm _))) = _; rw [DiskLabels.splitCoordinates.apply_symm_apply]; rfl

@[simp] private lemma source_diskChart : (diskChart A b).source = univ := by simp [diskChart]

lemma target_diskChart : (diskChart A b).target = halfBall A b := by
  simp [diskChart, target_halfBallChart]

variable {R : ℝ} (e : OppositeFramings.outRadius < R)

private lemma changeFrame_zero x : changeFrame b x 0 = 0 := by
  unfold changeFrame matrix; rw [smul_zero, map_zero, map_zero]; simp

private lemma radialParam_zero x : radialParam b x 0 = ‖x‖^2 := by
  rw [radialParam, changeFrame_zero, map_zero]; simp

def logThreshold := HalfBall.logRadius 1

private lemma diskChart_apply (x u) :
    diskChart A b (DiskLabels.splitCoordinates.symm (x, u)) =
      radial (HalfBall.logRadius (radialParam b x u), hemisphere A b
        (radialScale b (radialParam b x u) • planeToComplex x, (axes (changeFrame b x u)).2)) := by
 change halfBallChart A b (Φ b _) = _; rw [coordinates_apply]; rfl

private lemma threshold_lt_norm {x u} :
    Real.exp logThreshold < ‖diskChart A b (DiskLabels.splitCoordinates.symm (x, u))‖ ↔ 1 <
      radialParam b x u := by
  rw [diskChart_apply, norm_radial, Real.exp_lt_exp]; exact strictMono_logRadius.lt_iff_lt

private lemma norm_pos {x : DiskLabels.NormalPlane} (i : 1 < ‖x‖^2) : 0 < ‖x‖ := by
  nlinarith [norm_nonneg x]

private def unitDirection (x : DiskLabels.NormalPlane) (i : 0 < ‖x‖) : Circle :=
  ⟨‖x‖⁻¹ • planeToComplex x, mem_sphere_zero_iff_norm.mpr
      (by rw [norm_smul_of_nonneg (inv_nonneg.mpr i.le), planeToComplex.norm_map, inv_mul_cancel₀ i.ne'])⟩

private lemma norm_smul_unitDirection (x i) : planeToComplex x = ‖x‖ • (unitDirection x i : ℂ) :=
  (smul_inv_smul₀ i.ne' _).symm

private lemma diskChart_axial (x : DiskLabels.NormalPlane) (i : 1 < ‖x‖^2) :
    diskChart A b (DiskLabels.splitCoordinates.symm (x, 0)) = radial (HalfBall.logRadius (‖x‖^2),
        hemisphere A b (ringRadius b • (unitDirection x (norm_pos i) : ℂ), 0)) := by
 rw [diskChart_apply, radialParam_zero, changeFrame_zero, axes.map_zero, radialScale,
     smoothFloor_eq_self i.le, Real.sqrt_sq (norm_nonneg _)]
 rw [norm_smul_unitDirection x (norm_pos i), smul_smul, div_mul_cancel₀ _ (norm_pos i).ne']; rfl

private lemma mem_cone_iff {x u} (i : Real.exp logThreshold < ‖diskChart A b
      (DiskLabels.splitCoordinates.symm (x, u))‖) :
    diskChart A b (DiskLabels.splitCoordinates.symm (x, u)) ∈ (rimLink A e).cone.support ↔ u =
      0 := by
 have d := threshold_lt_norm A b|>.mp i; constructor
 · intro p; rw [diskChart_apply, (rimLink A e).cone_radial, mem_rimLink_iff] at p; obtain ⟨c, v⟩ := p; have V := congrArg norm (congrArg Prod.fst v); have t : (axes (changeFrame b x u)).2 = 0 := congrArg Prod.snd v
   have w := ringRadius_pos b
   have H : ringRadius b/√(radialParam b x u)* ‖x‖ = ringRadius b := by
     dsimp only at V; rw [norm_smul_of_nonneg (radialScale_pos _ _).le, norm_smul_of_nonneg w.le, Circle.norm_coe, planeToComplex.norm_map, mul_one, radialScale, smoothFloor_eq_self d.le] at V; exact V
   have j : ‖x‖ = √(radialParam b x u) := by
     have i : 0<√(radialParam b x u) := Real.sqrt_pos.mpr (by linarith)
     field_simp at H; nlinarith
   have r : (axes (changeFrame b x u)).1 = 0 := by
     have h : ‖x‖^2=radialParam b x u := by nth_rw 1 [j]; exact Real.sq_sqrt (by linarith)
     rw [radialParam] at h; linarith
   exact Eq.trans (inverse_change b x u).symm (by rw [(show changeFrame b x u = 0 from axes.map_eq_zero_iff.mp (Prod.ext r t))]; nth_rw 1 [← changeFrame_zero b x]; exact inverse_change ..)
 rintro rfl; rw [radialParam_zero] at d; rw [diskChart_axial A b _ d, (rimLink A e).cone_radial, mem_rimLink_iff]; exact ⟨_, rfl⟩

lemma mem_cone_iff_on_plane (x : AmbientSpace) (i : Real.exp logThreshold < ‖diskChart A b x‖) :
    (diskChart A b x ∈ (rimLink A e).cone.support ↔ x ∈ DiskLabels.framedPlane.support) := by
 obtain ⟨⟨x, z⟩, rfl⟩ := DiskLabels.splitCoordinates.symm.surjective x
 rw [mem_cone_iff A b e i, DiskLabels.framedPlane_on, DiskLabels.normal_split_symm]
-- Compute paths in tangential and normal directions separately. tangential follows because sheet
-- and collar agree on supports throughout ray.
private def tangential (z : DiskLabels.NormalPlane) := DiskLabels.splitCoordinates.symm (z, 0)

private lemma frame_tangential {x : DiskLabels.NormalPlane} (i : 1 < ‖x‖^2)
    (v : DiskLabels.NormalPlane) :
   ((rimLink A e).cone.frame (diskChart A b (tangential x))) ((diskChart A b).tangent (tangential x)
       (tangential v)) = 0 := by
 let p := fun t : ℝ => tangential (x+t • v)
 let P := diskChart A b; let q := P ∘ p
 have m : p 0=tangential x:= by simp only [p,zero_smul,add_zero]
 have j : HasDerivAt p (tangential v) 0 := by
   have w : HasDerivAt (fun t:ℝ=> x+t • v) v 0 := by simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
   exact (DiskLabels.splitCoordinates.symm.hasFDerivAt.comp_hasDerivAt _
       (w.prodMk (hasDerivAt_const (x := (0 : ℝ)) (0 : DiskLabels.NormalPlane))))
 have d : HasDerivAt q (P.tangent (tangential x) (tangential v)) 0 := by
   rw [←m, tangent, mfderiv_eq_fderiv]; exact ((mdifferentiableAt_iff_differentiableAt.mp (P.mdifferentiableAt (x := p 0) (by simp) (by simp [P]))).hasFDerivAt.comp_hasDerivAt _ j)
 have k : Real.exp logThreshold < ‖q 0‖ := by rw [show q 0=P (tangential x) from congrArg P m]; exact threshold_lt_norm A b|>.mpr (by rw [radialParam_zero]; exact i)
 have l : ∀ᶠ y in 𝓝 0, q y ∈ (rimLink A e).cone.support := by
   filter_upwards [(d.continuousAt).norm.eventually (lt_mem_nhds k)] with y k; exact ((mem_cone_iff A b e (u := 0) (x := x+y • v) k).mpr rfl)
 have h :=
   DFunLike.congr_fun (DiskLabels.ChartPath.FramedPath.frame_comp_velocity d.differentiableAt l)
     (1 : ℝ)
 change (rimLink A e).cone.frame (q 0) (deriv q 0) = 0 at h; rw [d.deriv, show q 0 = _ from congrArg P m] at h; exact h

private lemma changeFrame_smul (r : ℝ) (x v) : changeFrame b x (r • v) = r • changeFrame b x v := by
 unfold changeFrame matrix; rw [smul_comm _ r, map_smul, map_smul, ←axes.symm.map_smul]; refine congrArg axes.symm (Prod.ext ?_ ?_); all_goals simp [mul_left_comm]

private lemma deriv_radialScale {x : ℝ} (i : 1 < x) :
    deriv (radialScale b) x = -ringRadius b/(2*x*√x) := by
  have k : ContDiff ℝ ∞ (radialScale b) := smooth_radialScale b
  let p := ringRadius b
  have m:0<x:=by linarith
  have z:radialScale b=ᶠ[𝓝 x] (fun x=> p/√x) := by filter_upwards [lt_mem_nhds i] with y k; change _/√(smoothFloor y) = _; rw [smoothFloor_eq_self k.le]
  have h :=
    ((hasDerivAt_const (x := x) p).div (Real.hasDerivAt_sqrt (by linarith : x ≠ 0))
        (Real.sqrt_pos.mpr m).ne').congr_of_eventuallyEq z
  rw [h.deriv]; field_simp; rw [Real.sq_sqrt m.le]; dsimp [p]; ring

-- Normal derivative formula.
private def normalVector (v : DiskLabels.NormalPlane) := DiskLabels.splitCoordinates.symm (0, v)

private lemma frame_normal {x : DiskLabels.NormalPlane} (i : 1 < ‖x‖^2)
    (v : DiskLabels.NormalPlane) :
     ((rimLink A e).cone.frame (diskChart A b (tangential x))) ((diskChart A b).tangent
         (tangential x) (normalVector v)) = DiskLabels.normalFactor x • v := by
 let g : ℝ→AmbientSpace := fun t => DiskLabels.splitCoordinates.symm (x, t • v)
 have h : g 0=tangential x:= by simp only [g,zero_smul]; rfl
 let P := diskChart A b
 let C := unitDirection x (norm_pos i)
 let Y := (matrix b x v).1; let S := (matrix b x v).2
 have r : ‖x‖ = √(‖x‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
 have k : HasDerivAt g (normalVector v) 0 := by
   have u: HasDerivAt (fun t:ℝ=> t • v) v 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
   exact (DiskLabels.splitCoordinates.symm.hasFDerivAt.comp_hasDerivAt _
       ((hasDerivAt_const (x := (0 : ℝ)) x).prodMk u))
 -- A coordinates in (T,v). sphere frame formula tangent. compute via paths at fixed x as in W.
 let T := radialParam b x v
 let p (t : ℝ) := radialParam b x (t • v)
 let G := fun t : ℝ => (radialScale b (p t) • planeToComplex x, (axes (changeFrame b x (t • v))).2)
 let B := fun t : ℝ => (HalfBall.logRadius (p t), hemisphere A b (G t))
 have sp : p 0= ‖x‖^2 := by unfold p; rw [zero_smul,radialParam_zero]
 have m : axes (changeFrame b x v) = (frameScale b x*Y, stereographicFactor b*S) := axes.apply_symm_apply _
 have m2 (r:ℝ): axes (changeFrame b x (r • v))= r • (frameScale b x*Y,stereographicFactor b*S) := by rw [changeFrame_smul,map_smul,m]
 have f : G 0 = (ringRadius b • (C : ℂ), 0) := by
    unfold G; rw [sp, m2, zero_smul, norm_smul_unitDirection x (norm_pos i), smul_smul, radialScale, smoothFloor_eq_self i.le, ←r, div_mul_cancel₀ _ (norm_pos i).ne']; rfl
 have a : HasDerivAt p (frameScale b x*Y) 0 := by
    rw [show p = (fun t : ℝ => t* (frameScale b x*Y)+ ‖x‖^2) from funext fun t => (show _ = _ from congrArg (fun z : ℝ×ℝ => z.1+‖x‖^2) (m2 t))]; simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (frameScale b x * Y)).add_const (‖x‖^2))
 have j : HasDerivAt G (((radialDerivative b *Y) • (C : ℂ)), (stereographicFactor b*S)) 0 := by
   have y :
       HasDerivAt (fun t : ℝ => radialScale b (p t) • planeToComplex x)
         ((radialDerivative b *Y) • (C : ℂ)) 0 := by
      refine (((smooth_radialScale b|>.differentiable (by simp) (p 0)).hasDerivAt.comp 0
            a).smul_const (planeToComplex x)).congr_deriv ?_
      rw [sp, deriv_radialScale b i, norm_smul_unitDirection x (norm_pos i), smul_smul]; apply congrArg (· • (C : ℂ)); unfold frameScale; rw [smoothFloor_eq_self i.le, ←r]; field_simp [(norm_pos i).ne', (ringRadius_pos b).ne']
   refine y.prodMk ?_
   rw [show (fun t : ℝ => (axes (changeFrame b x (t • v))).2) = (fun t => t*(stereographicFactor b*S)) from funext fun t => congrArg Prod.snd (m2 t)]; simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (stereographicFactor b*S)
 let b' := hemisphere A b
 have d :=
   mdifferentiableAt_iff_differentiableAt.mpr ((smooth_logRadius.differentiable (by simp)
         (p 0)).comp (x := 0) a.differentiableAt)
 have iK : G 0∈ b'.source:= by simp [b']
 have L := j.differentiableAt.mdifferentiableAt
 have u := mfderiv_prodMk d ((b'.mdifferentiableAt (by simp) iK).comp (f := G) 0 L)
 rw [←modelWithCornersSelf_prod] at u
 have D : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, CylinderModel) B 0 := by
    rw [modelWithCornersSelf_prod]; exact MDifferentiableAt.prodMk d ((b'.mdifferentiableAt (by simp) iK).comp (f := G) 0 L)
 have β :
     ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, CylinderModel) B 0 (1 : ℝ)) : CylinderModel).2 =
       b'.tangent (G 0) (((radialDerivative b *Y) • (C : ℂ)), stereographicFactor b*S) := by
    rw [mfderiv_comp 0 (b'.mdifferentiableAt (by simp) iK) L] at u
    simp_rw [mfderiv_eq_fderiv] at u
    let U := DFunLike.congr_fun u (1 : ℝ); exact (congrArg Prod.snd U).trans (congrArg (b'.tangent (G 0)) j.deriv)
 let q : ℝ→AmbientSpace := P ∘ g
 have H : HasDerivAt q ((P.tangent (tangential x)) (normalVector v)) 0 := by rw [←h,tangent,mfderiv_eq_fderiv]; exact (mdifferentiableAt_iff_differentiableAt.mp (P.mdifferentiableAt (x:=g 0) (by simp) (by simp [P]))).hasFDerivAt.comp_hasDerivAt _ k
 let p' : ℝ→AmbientSpace := radial ∘ B
 let L' := B 0
 let M := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, CylinderModel) B 0 (1 : ℝ)
 have t' : q = p' := funext fun t => diskChart_apply A b _ _
 have t : deriv p' 0 = radial.tangent (B 0) M := by
    have s := mfderiv_comp 0 (radial.mdifferentiableAt (x := B 0) (by simp) (by trivial)) D; rw [mfderiv_eq_fderiv] at s; exact DFunLike.congr_fun s (1 : ℝ)
 change (rimLink A e).cone.frame _ ((P.tangent (tangential x)) (normalVector v)) = _
 rw [← H.deriv, t', t]; refine Eq.trans (b := (rimLink A e).sheet.frame L'.2 ( (M : CylinderModel).2)) ?_ ?_
 · rw [show diskChart A b (tangential x) = _ from (show diskChart A b (tangential x) = radial L' from ((congrArg P h).symm.trans (congrFun t' 0)))]; exact (rimLink A e).cone_frame _ _ _
 change (rimLink A e).sheet.frame (hemisphere A b (G 0)) _ = _; rw [show (M : CylinderModel).2 = _ from β, f]; rw [show (rimLink A e).sheet.frame _ _ = _ from (frame_ring A b e C (radialDerivative b*Y) (stereographicFactor b*S)), mul_div_cancel_left₀ _ (radialDerivative_ne_zero b), mul_div_cancel_left₀ _ (stereographicFactor_pos b).ne']; unfold Y S
 rw [Prod.mk.eta, matrix, axes.symm_apply_apply, (basisOn b).apply_symm_apply]

lemma pullsFrame_cone (x : AmbientSpace) (i : Real.exp logThreshold < ‖diskChart A b x‖) :
    DiskLabels.PullsFrame (diskChart A b) (rimLink A e).cone x := by
 let P := diskChart A b
 by_cases v : x ∈ DiskLabels.framedPlane.support; swap
 · unfold DiskLabels.PullsFrame; rw [((rimLink A e).cone.frame_zero_off_support _ (mt (mem_cone_iff_on_plane A b e x i).1 v)), DiskLabels.framedPlane.frame_zero_off_support _ v, ContinuousLinearMap.zero_comp]
 have s := DiskLabels.framedPlane_on.mp v
 obtain ⟨z, rfl⟩ := (show ∃ z, x = tangential z from ⟨DiskLabels.axial x, (by apply DiskLabels.splitCoordinates.injective; rw [tangential, DiskLabels.splitCoordinates.apply_symm_apply, DiskLabels.splitCoordinates_apply, s])⟩)
 have k := (threshold_lt_norm A b (x := z) (u := 0)).mp i
 rw [radialParam_zero] at k
 apply ContinuousLinearMap.ext; intro y
 have i0 : y = tangential (DiskLabels.axial y)+normalVector (DiskLabels.normal y) := by
   apply DiskLabels.splitCoordinates.injective; unfold tangential normalVector; rw [map_add, DiskLabels.splitCoordinates.apply_symm_apply, DiskLabels.splitCoordinates.apply_symm_apply, DiskLabels.splitCoordinates_apply]; simp
 change (rimLink A e).cone.frame _ ((diskChart A b).tangent (tangential z) y) = _
 nth_rw 1 [i0]; rw [map_add, map_add, frame_tangential _ _ _ k (DiskLabels.axial y), frame_normal _ _ _ k, zero_add, DiskLabels.framedPlane_frame s, show DiskLabels.axial (tangential z) = z from DiskLabels.axial_split_symm _]; rfl

def cutoffRadius := Real.exp (HalfBall.logRadius 4)

lemma threshold_lt_cutoff : Real.exp logThreshold < cutoffRadius :=
  Real.exp_lt_exp.mpr (strictMono_logRadius (by norm_num : (1 : ℝ) < 4))

lemma cutoffRadius_lt_one : cutoffRadius < 1 := Real.exp_lt_one_iff.mpr (logRadius_neg 4)

private lemma compact_truncation :
    IsCompact ((diskChart A b '' DiskLabels.framedPlane.support)∩ Metric.closedBall 0
        cutoffRadius) := by
 let p : (Euclidean 2)→AmbientSpace := diskChart A b ∘ tangential
 have v : DiskLabels.framedPlane.support = Set.range tangential := by
   ext x; rw [DiskLabels.framedPlane_on]; constructor
   · intro t; use DiskLabels.axial x; apply DiskLabels.splitCoordinates.injective; rw [tangential, DiskLabels.splitCoordinates.apply_symm_apply, DiskLabels.splitCoordinates_apply, t]
   rintro ⟨y, rfl⟩; exact DiskLabels.normal_split_symm _
 have e (x) : (p x) ∈ Metric.closedBall 0 cutoffRadius ↔ x ∈ Metric.closedBall 0 2 := by
    change (diskChart A b _ ∈ _) ↔ _
    rw [mem_closedBall_zero_iff, show diskChart A b (tangential x) = _ from (diskChart_apply A b x 0), norm_radial, mem_closedBall_zero_iff]; rw [cutoffRadius, Real.exp_le_exp, radialParam_zero]; change HalfBall.logRadius (‖x‖^2) ≤ HalfBall.logRadius 4 ↔ _
    rw [strictMono_logRadius.le_iff_le]; constructor <;> (intro h; nlinarith [norm_nonneg x])
 rw [v, ← Set.range_comp]; change IsCompact (range p∩_)
 rw [show range p ∩ Metric.closedBall 0 cutoffRadius = p '' Metric.closedBall 0 2 from ?_]
 · exact (isCompact_closedBall ..).image ((continuousOn_univ.mp (source_diskChart _ _ ▸
           (diskChart A b).continuousOn)).comp (DiskLabels.splitCoordinates.symm.continuous.comp
         (continuous_id.prodMk continuous_const)))
 ext x; constructor
 · rintro ⟨⟨x, rfl⟩, i⟩; exact mem_image_of_mem _ ((e x).mp i)
 rintro ⟨x, i, rfl⟩; exact ⟨mem_range_self _, (e x).2 i⟩

/-- Use with both signs and in any chosen orientation. -/
structure DiskChart (A : AxisChart.OrthogonalMap) (b : Bool) (e : OppositeFramings.outRadius <
      R) where
 chart : DiskLabels.ChartPath.LocalChart
 source_eq : chart.source = univ
 target_eq : chart.target = halfBall A b
 compact_truncated_image : IsCompact ((chart '' DiskLabels.framedPlane.support)∩Metric.closedBall 0 cutoffRadius)
 positive : ℬ.PreservesOrientation ℬ chart
 pulls_frame x (i : Real.exp logThreshold < ‖chart x‖) : DiskLabels.PullsFrame chart (rimLink A e).cone x

lemma nonempty_diskChart : Nonempty (DiskChart A b e) := by
 let P := diskChart A b
 by_cases p:ℬ.PreservesOrientation ℬ P; exact ⟨P, source_diskChart .., target_diskChart .., compact_truncation A b, p, pullsFrame_cone A b e⟩
 obtain ⟨t, m, h⟩ :=
   (show ∃ x ∈ P.source,¬ ℬ.positive P x from Classical.not_forall.mp
       (mt (ℬ.chart_preservesOrientation_iff P).mpr p) |>.imp (fun _ j => Classical.not_imp.mp j))
 let T : DiskLabels.NormalPlane≃ₗᵢ[ℝ] DiskLabels.NormalPlane :=
   planeToComplex.trans (Complex.conjLIE.trans planeToComplex.symm)
 let S := T.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ DiskLabels.NormalPlane)
 let G : AmbientSpace ≃L[ℝ] AmbientSpace :=
   (DiskLabels.splitCoordinates.trans S).trans DiskLabels.splitCoordinates.symm
 have z : G.toContinuousLinearMap.det < 0 := by
    have s : T.toContinuousLinearEquiv.toContinuousLinearMap.det < 0 := by
      have i := Manifold.SupportedIsotopy.det_conj planeToComplex.symm.toContinuousLinearEquiv Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap; rw [show T.toContinuousLinearEquiv.toContinuousLinearMap.det = Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.det from i]; rw [show Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.det=-1 from Complex.det_conjLIE]; norm_num
    have p : G.toContinuousLinearMap.det = S.toContinuousLinearMap.det :=
      Manifold.SupportedIsotopy.det_conj DiskLabels.splitCoordinates.symm S.toContinuousLinearMap
    rw [p]; change (ContinuousLinearMap.prodMap T.toContinuousLinearEquiv.toContinuousLinearMap (ContinuousLinearMap.id ℝ DiskLabels.NormalPlane)).det < _; rw [Manifold.SupportedIsotopy.det_prod]; apply mul_neg_of_neg_of_pos s; rw [show _ = _ from (show (ContinuousLinearMap.id ℝ DiskLabels.NormalPlane).det = 1 from LinearMap.det_id)]; norm_num
 let Q := (ofLinearEquiv G).trans P
 have i:Q.source=univ:= by simp [Q,P]
 refine ⟨Q,
     i, by simp [Q, P, target_diskChart], ?_, ℬ.chart_preservesOrientation Q (?_), fun x u => ?_⟩
 · change IsCompact ((P ∘ G '' DiskLabels.framedPlane.support)∩ Metric.closedBall 0 cutoffRadius); rw [Set.image_comp, show G '' DiskLabels.framedPlane.support = DiskLabels.framedPlane.support from ?_]; exact compact_truncation A b
   ext x; obtain ⟨x, rfl⟩ := G.surjective x; rw [G.injective.mem_set_image, DiskLabels.framedPlane_on, DiskLabels.framedPlane_on, show DiskLabels.normal (G x) = DiskLabels.normal x from DiskLabels.normal_split_symm (S (DiskLabels.splitCoordinates x))]
 · suffices ℬ.positive Q (G.symm t) from fun x j => (ℬ.positive_iff_of_isPreconnected
         (i ▸ isPreconnected_univ) Q (Subset.refl _) (i.symm ▸ Set.mem_univ _) j).1 this
   change 0 < (Q.tangent (G.symm t)).det
   unfold Q; rw [Manifold.tangent_det_trans (ofLinearEquiv G) _ (show G.symm t ∈ Q.source from i.symm ▸ mem_univ _), tangent_ofLinearEquiv, ofLinearEquiv_apply, G.apply_symm_apply]
   exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt h) (Manifold.tangent_det_ne_zero P m))
     z
 unfold DiskLabels.PullsFrame Q; rw [tangent_trans _ _ (show x ∈ Q.source from i.symm ▸ Set.mem_univ _), trans_apply, ofLinearEquiv_apply, ←ContinuousLinearMap.comp_assoc, show _ = _ from (pullsFrame_cone A b e (G x) u), tangent_ofLinearEquiv]
 have v : DiskLabels.normal.comp G.toContinuousLinearMap = DiskLabels.normal :=
   ContinuousLinearMap.ext fun x => DiskLabels.normal_split_symm (S (DiskLabels.splitCoordinates x))
 have t : DiskLabels.normal (G x) = DiskLabels.normal x := DFunLike.congr_fun v x
 by_cases h : DiskLabels.normal x = 0; swap
 · rw [DiskLabels.framedPlane.frame_zero_off_support, DiskLabels.framedPlane.frame_zero_off_support, ContinuousLinearMap.zero_comp]; rwa [DiskLabels.framedPlane_on]; rw [DiskLabels.framedPlane_on, t]; exact h
 rw [DiskLabels.framedPlane_frame (t.trans h), DiskLabels.framedPlane_frame h,
     show DiskLabels.axial (G x) = T (DiskLabels.axial x) from DiskLabels.axial_split_symm
     (S (DiskLabels.splitCoordinates x)), show DiskLabels.normalFactor (T (DiskLabels.axial x)) =
     DiskLabels.normalFactor (DiskLabels.axial x) from congrArg DiskLabels.radialFactor
     (T.norm_map _), ContinuousLinearMap.smul_comp, v]

end HalfBall

end

end OAI.Geometry.Skein.Unlink
