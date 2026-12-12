import Mathlib.Analysis.Complex.CoveringMap
import OAI.Geometry.Skein.BallIsotopy.Germ
import OAI.Geometry.Skein.NormalFraming
import OAI.Geometry.Skein.Sector.AngularCharts
import OAI.Topology.VanKampen.Transport

/-!
A diffeomorphism fixing the central plane straightens a defining map near its finite transverse
fibers.
-/

namespace OAI.Geometry.Skein.NormalFraming

open Function Set Filter Manifold.PartialDiffeomorph Relation
open scoped _root_.Manifold ContDiff _root_.Topology Function ComplexConjugate Real
open Skein _root_.Topology

noncomputable section
open CircleCoordinates.Winding CircleCoordinates.ComplexCoordinates
open Rotation ContinuousLinearMap
namespace PolarTube

abbrev Tube := Circle × NormalSpace

abbrev Model := Euclidean 1 × NormalSpace

scoped instance : ChartedSpace Model Tube:= prodChartedSpace _ _ _ _
private local instance finrank_complex : Fact (Module.finrank ℝ ℂ=1+1):= ⟨by norm_num⟩

local notation "C(" E ")" => 𝓘(ℝ,E)

abbrev polarMap (x : Tube) := toFour (Real.exp x.2.1 • x.1.val, x.2.2)

def polarInv (x : AmbientSpace) : Tube := (Sector.Meridian.Transport.AxisChart.argument (z x), Real.log ‖z x‖, w x)

abbrev axisComplement := {x | z x ≠ 0}

lemma norm_fst (x : Tube) : ‖z (polarMap x)‖ = Real.exp x.2.1 := by
  unfold polarMap; rw [z_toFour]; simp

lemma mem_axisComplement (x : Tube) : polarMap x ∈ axisComplement :=
  norm_ne_zero_iff.mp ((norm_fst x).trans_ne (Real.exp_ne_zero _))

lemma polarMap_polarInv (x : AmbientSpace) (v : x ∈ axisComplement) :
    polarMap (polarInv x) = x := by
 unfold polarMap polarInv; change toFour (Real.exp (Real.log ‖z x‖) • _, _) = _; rw [Sector.Meridian.Transport.AxisChart.argument_coe _ v, Real.exp_log (norm_pos_iff.mpr v), smul_inv_smul₀ (norm_ne_zero_iff.mpr v)]; exact toFour_z_w x

lemma polarInv_polarMap (p : Tube) : polarInv (polarMap p) = p := by
 refine Prod.ext (Subtype.ext (show (Sector.Meridian.Transport.AxisChart.argument _ : ℂ) = _ from ?_)) (Prod.ext ?_ ?_)
 · rw [Sector.Meridian.Transport.AxisChart.argument_coe _ (mem_axisComplement p), norm_fst, polarMap, z_toFour]; exact inv_smul_smul₀ (Real.exp_ne_zero _) _
 · change Real.log _ = _; rw [norm_fst, Real.log_exp]
 exact w_toFour ..

private lemma contMDiff_polarMap : ContMDiff C(Model) (𝓡 4) ∞ polarMap := by
 rw [modelWithCornersSelf_prod]; let v := Rotation.Fiber
 let sr : NormalSpace→L[ℝ]ℝ := fst ℝ ℝ ℂ; let sl : NormalSpace→L[ℝ]ℂ := snd ℝ ℝ ℂ
 exact toFour.contDiff.contMDiff.comp (((Real.contDiff_exp.contMDiff.comp
         (sr.contMDiff.comp contMDiff_snd)).smul (CircleSmoothness.smooth_coe.comp
         contMDiff_fst)).prodMk_space (sl.contMDiff.comp contMDiff_snd))

lemma contMDiffAt_polarInv {x : AmbientSpace} (t : x ∈ axisComplement) :
    ContMDiffAt (𝓡 4) C(Model) ∞ polarInv x := by
 rw [modelWithCornersSelf_prod]; exact ((Sector.Meridian.Transport.AxisChart.argument_smooth t).comp x z.contMDiff.contMDiffAt).prodMk (((((contDiffAt_norm ℝ (show z x ≠ 0 from t)).log (norm_ne_zero_iff.mpr t)).contMDiffAt.comp x z.contMDiff.contMDiffAt).prodMk_space w.contMDiff.contMDiffAt))

abbrev TubeChart := Manifold.SmoothPartialEquiv Model AmbientSpace Tube AmbientSpace

def chart : TubeChart where
 toFun := polarMap
 invFun := polarInv
 source := univ
 target := axisComplement
 open_source := isOpen_univ
 open_target := (isClosed_eq z.continuous continuous_const).isOpen_compl
 map_source' x _ := mem_axisComplement x
 map_target' _ _ := trivial
 left_inv' x _ := polarInv_polarMap x
 right_inv' := polarMap_polarInv
 contMDiffOn_toFun := contMDiff_polarMap.contMDiffOn
 contMDiffOn_invFun x p := (contMDiffAt_polarInv (x := x) p).contMDiffWithinAt

def zeroSection (x : Circle) : Tube := (x, 0)

abbrev core (x : Circle) : AmbientSpace := chart (zeroSection x)

end PolarTube
end

end OAI.Geometry.Skein.NormalFraming

namespace OAI.Geometry.Skein.NormalFraming.PolarTube

open Function Set Filter Manifold.PartialDiffeomorph Relation
open scoped _root_.Manifold ContDiff _root_.Topology Function ComplexConjugate Real
open Skein _root_.Topology

noncomputable section
open Rotation ContinuousLinearMap

abbrev AmbientMap := AmbientSpace→ AmbientSpace

structure FixesCoreSmoothly (f : AmbientMap) : Prop where
 fixes (x) : f (core x) = core x
 smooth (x : Circle) : ∀ᶠ s in 𝓝 (core x), ContDiffAt ℝ ∞ f s

variable {f : AmbientMap} (p : FixesCoreSmoothly f)

abbrev actOnFiber (v : FrameField) (x : Tube) := (x.1, v x.1 x.2)

end

end OAI.Geometry.Skein.NormalFraming.PolarTube

namespace OAI.Geometry.Skein.NormalFraming.PolarTube

open Function Set Filter Manifold.PartialDiffeomorph Relation
open scoped _root_.Manifold ContDiff _root_.Topology Function Real
open Skein _root_.Topology

open Rotation ContinuousLinearMap BallIsotopy Manifold.IsotopyExtension CircleCoordinates.Winding
  CircleCoordinates.ComplexCoordinates
noncomputable section

abbrev orientation := Manifold.ChartOrientation.standard AmbientSpace

def PreservesOrientation (m : AmbientSpace≃ₘ[ℝ]AmbientSpace) :=
  orientation.PreservesOrientation orientation m.toPartialDiffeomorph

variable (C : PolarTube.TubeChart) (p : ∀ u : Circle, zeroSection u ∈ C.source)

include p

def twistedChart {n : ℕ} (U : AngleLift n) (x : Bool) (p : Tube) :=
  chart (actOnFiber (signedRotation x (phase U)) p)

end

end OAI.Geometry.Skein.NormalFraming.PolarTube

namespace OAI.Geometry.Skein.TubeSlices

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function
open Skein
noncomputable section

open CircleCoordinates.Winding CircleCoordinates.ComplexCoordinates NormalFraming
  NormalFraming.Rotation

variable {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

abbrev OrientationPreserving (f : V ≃ₘ[ℝ]V) : Prop := ∀ x : V, 0 < (fderiv ℝ f x).det

namespace OrientationPreserving
variable {f g : V≃ₘ[ℝ]V}

theorem of_pos_at (x : V) (h : 0 < (fderiv ℝ f x).det) : OrientationPreserving f := fun y => by
 have w :=
   (Manifold.ChartOrientation.standard V).positive_iff_of_isPreconnected isPreconnected_univ
     f.toPartialDiffeomorph Subset.rfl (mem_univ x) (mem_univ y)
 change (0 < (mfderiv _ _ f x).det ↔ 0 < (mfderiv _ _ f y).det) at w; simp_rw [mfderiv_eq_fderiv] at w; exact w.mp h

lemma of_eventually_id (x : V) (q : (f : V→V)=ᶠ[𝓝 x]id) : OrientationPreserving f := by
 apply of_pos_at x; rw [q.fderiv_eq, fderiv_id]; change 0 < LinearMap.det (LinearMap.id (R := ℝ) (M := V)); simp

lemma differentiable (f : V ≃ₘ[ℝ] F) : Differentiable ℝ f :=
  f.contMDiff.contDiff.differentiable (by simp)

lemma trans (h : OrientationPreserving f) (p : OrientationPreserving g) :
    OrientationPreserving (f.trans g) := by
 intro x; change 0 < (fderiv ℝ (g ∘ f) x).det; rw [fderiv_comp _ (differentiable g _) (differentiable f _)]; exact (show (ContinuousLinearMap.comp _ _).det = _ from LinearMap.det_comp (fderiv ℝ g (f x)).toLinearMap (fderiv ℝ f x).toLinearMap) ▸ mul_pos (p _) (h _)

def conjugate (f : V≃ₘ[ℝ]V) (p : V≃L[ℝ]F) := (p.symm.toDiffeomorph.trans f).trans p.toDiffeomorph

lemma conj (h : OrientationPreserving f) (p : V≃L[ℝ]F) : OrientationPreserving (conjugate f p) := by
 intro x; change 0 < (fderiv ℝ (p ∘ (f ∘ p.symm)) x).det; rw [fderiv_comp _ p.differentiableAt ((differentiable f _).comp x p.symm.differentiableAt), fderiv_comp _ (differentiable f _) p.symm.differentiableAt, p.fderiv, p.symm.fderiv]
 have e := LinearMap.det_conj (fderiv ℝ f (p.symm x)).toLinearMap p.toLinearEquiv; rw [show (ContinuousLinearMap.comp _ _).det = _ from e]; exact h _

lemma posOn (h : OrientationPreserving f) :
    (Manifold.ChartOrientation.standard V).PreservesOrientation
      (Manifold.ChartOrientation.standard V) f.toPartialDiffeomorph :=
  (Manifold.ChartOrientation.standard V).chart_preservesOrientation _
    (fun x _ => by change 0 < (mfderiv _ _ f x).det; rw [mfderiv_eq_fderiv]; exact h x)

end OrientationPreserving

structure NormalRotation where
 exponent : ℕ
 phase : AngleLift exponent
 orientation : Bool

namespace NormalRotation
variable (P : NormalRotation)

abbrev rotation := NormalFraming.Rotation.phase P.phase

def act (x : Circle) (u : ℂ) := P.rotation x*signedConj P.orientation u

lemma norm_act (x u) : ‖P.act x u‖ = ‖u‖ := by
  rw [act, norm_mul, norm_phase, one_mul]; cases h : P.orientation; rfl; exact Complex.norm_conj u

lemma act_smul (x a w) : P.act x ((a : ℝ) • w) = a • P.act x w :=
  map_smul ((NormalFraming.Rotation.mulLinear _).comp
      (signedConj P.orientation).toContinuousLinearMap) a w

private lemma rotation_ne_zero (x) : P.rotation x ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_phase P.phase _).trans_ne one_ne_zero)

lemma injective (x) : Injective (P.act x) :=
  (mul_right_injective₀ (P.rotation_ne_zero _)).comp (signedConj P.orientation).injective

lemma surjective (x) : Surjective (P.act x) :=
  fun y => ⟨(signedConj P.orientation).symm
      ((P.rotation
          x)⁻¹ *y), by rw [act, ContinuousLinearEquiv.apply_symm_apply]; exact mul_inv_cancel_left₀ (P.rotation_ne_zero _) _⟩

abbrev polarFrame (x : Circle) (a : ℝ) (w : ℂ) : ComplexPlanePair := (Real.exp a • x.val, P.act x w)

end NormalRotation

structure DefiningMap where
 domain : Set ComplexPlanePair
 toFun : ComplexPlanePair→ℂ
 isOpen_domain : IsOpen domain
 smoothAt x : x ∈ domain → ContDiffAt ℝ ∞ toFun x
 radius : ℝ
 radius_pos : 0 < radius
 isClosed_tube : IsClosed (domain∩toFun ⁻¹' Metric.closedBall 0 radius)

namespace DefiningMap
variable (B : DefiningMap)

lemma smoothOn : ContDiffOn ℝ ∞ B.toFun B.domain := fun x h => (B.smoothAt x h).contDiffWithinAt

protected def pullback (f : ComplexPlanePair≃ₘ[ℝ]ComplexPlanePair) : DefiningMap where
  domain := f ⁻¹' B.domain
  toFun := B.toFun ∘ f
  isOpen_domain := B.isOpen_domain.preimage f.continuous
  smoothAt x b := (B.smoothAt _ b).comp x f.contMDiff.contDiff.contDiffAt
  radius := B.radius
  radius_pos := B.radius_pos
  isClosed_tube := B.isClosed_tube.preimage f.continuous

def fiber (y : ℂ) := B.domain∩B.toFun ⁻¹' {y}

theorem isClosed_preimage (a : Set ℂ) (u : a ⊆ Metric.closedBall 0 B.radius) (p : IsClosed a) :
    IsClosed (B.domain∩B.toFun ⁻¹' a) := by
 rw [show B.domain∩B.toFun ⁻¹' a = (B.domain∩B.toFun ⁻¹' Metric.closedBall 0 B.radius) ∩
     B.toFun ⁻¹' a from ?_]
 · exact (B.smoothOn.continuousOn.mono inter_subset_left).preimage_isClosed_of_isClosed
     B.isClosed_tube p
 ext x; exact ⟨fun ⟨c, e⟩ => ⟨⟨c, u e⟩, e⟩, fun ⟨⟨c, _⟩, e⟩ => ⟨c, e⟩⟩

theorem isClosed_fiber {y : ℂ} (h : ‖y‖ ≤ B.radius) : IsClosed (B.fiber y) :=
  B.isClosed_preimage _ (singleton_subset_iff.mpr (mem_closedBall_zero_iff.mpr h))
    isClosed_singleton

end DefiningMap

structure SmallWidth (η : ℝ) : Prop where
  pos : 0 < η
  le_bound : η ≤ 1/512

structure CollarModel (η : ℝ) (P : NormalRotation) (B : DefiningMap) :
    Prop extends SmallWidth η where
  map_on_collar (x:Circle) (a:ℝ) (w:ℂ) (h: |Real.exp a-1| ≤5*η)(p:‖w‖≤5*η) :
    let y := P.polarFrame x a w;y ∈ B.domain ∧ B.toFun y = Complex.mk a w.im

end

end OAI.Geometry.Skein.TubeSlices

namespace OAI.Geometry.Skein.TubeSlices

open Function Set Filter Manifold.PartialDiffeomorph Metric
open scoped _root_.Topology _root_.Manifold ContDiff Function
open Skein
noncomputable section

open CircleCoordinates.Winding CircleCoordinates.ComplexCoordinates Real
variable {B : DefiningMap} {P : NormalRotation} {ε : ℝ} {c : ℂ}
namespace SmallWidth

abbrev innerRadius (ε : ℝ) := 1-3*ε

abbrev middleRadius (ε : ℝ) := 1-2*ε

variable (h : SmallWidth ε)
include h
lemma innerRadius_pos : 0 < innerRadius ε := by unfold innerRadius; linarith [h.le_bound]

lemma innerRadius_lt_middle : innerRadius ε < middleRadius ε := by
  unfold innerRadius middleRadius; linarith [h.pos]

abbrev cutoff (ε t : ℝ) := smoothTransition ((t-innerRadius ε)/ε)

omit h in
lemma contDiff_cutoff : ContDiff ℝ ∞ (cutoff ε) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

omit h in
lemma cutoff_bounds (r : ℝ) : cutoff ε r ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

lemma cutoff_inner {t} (k : t ≤ innerRadius ε) : cutoff ε t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k) h.pos.le)

lemma cutoff_middle {t} (k : middleRadius ε ≤ t) : cutoff ε t = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ h.pos).mpr
      (by unfold middleRadius at k; unfold innerRadius; linarith))

end SmallWidth
open SmallWidth

namespace DefiningMap

abbrev sliceDomain (B:DefiningMap):= {z:ℂ | (z,(0:ℂ))∈ B.domain}

def slice (B : DefiningMap) (z : ℂ) := B.toFun (z, 0)

def sliceFiber (B : DefiningMap) (k : ℝ) (z : ℂ) :=
  closedBall (0 : ℂ) k ∩ sliceDomain B ∩ B.slice ⁻¹' {z}

lemma mem_fiber_zero (B : DefiningMap) (y : ℂ) (z : ℂ) :
    (z, 0) ∈ B.fiber y ↔ z ∈ B.sliceDomain ∧ B.slice z = y := Iff.rfl

lemma mem_sliceFiber {x y : ℂ} {k} : x ∈ B.sliceFiber k y ↔ ‖x‖ ≤ k ∧ (x, 0) ∈ B.fiber y := by
  rw [sliceFiber, B.mem_fiber_zero, mem_inter_iff, mem_inter_iff, mem_closedBall_zero_iff]; exact and_assoc

lemma mem_sliceDomain {x y : ℂ} {k} (p : x ∈ B.sliceFiber k y) : x ∈ B.sliceDomain := p.1.2

lemma slice_eq {x y : ℂ} {k} (p : x ∈ B.sliceFiber k y) : B.slice x = y := p.2

lemma contDiffAt_slice {u} (p : u ∈ B.sliceDomain) : ContDiffAt ℝ ∞ B.slice u := by
  apply (B.smoothAt _ p).comp u ((contDiff_id.prodMk contDiff_const).contDiffAt (n:=∞)  )

lemma isCompact_sliceFiber {k} {y : ℂ} (v : ‖y‖ ≤ B.radius) : IsCompact (B.sliceFiber k y) :=
  (isCompact_closedBall (0 : ℂ) k).of_isClosed_subset (by
  rw [show B.sliceFiber k y = closedBall 0 k∩ (fun x => (x, (0 : ℂ))) ⁻¹' B.fiber y from by ext; simp only [mem_sliceFiber, mem_inter_iff, mem_preimage, mem_closedBall_zero_iff]]
  exact isClosed_closedBall.inter ((B.isClosed_fiber v).preimage (continuous_id.prodMk continuous_const))) (inter_subset_left.trans inter_subset_left)

lemma isOpen_sliceDomain (B : DefiningMap) : IsOpen B.sliceDomain :=
  B.isOpen_domain.preimage (continuous_id.prodMk continuous_const)

def RegularSlice (y : ℂ) (B : DefiningMap) (k : ℝ) :=
  ∀ u ∈ sliceFiber B k y, (fderiv ℝ B.slice u).det ≠ 0

end DefiningMap

structure SmallOffset (ε : ℝ) (B : DefiningMap) (c : ℂ) : Prop where
 norm_lt_width : ‖c‖ < ε
 norm_lt_radius : ‖c‖ < B.radius
 exp_re_bound : |exp c.re - 1|< ε/2

abbrev ShiftsCollar (ε : ℝ) (P : NormalRotation) (c : ℂ)
    (f : ComplexPlanePair≃ₘ[ℝ]ComplexPlanePair) :
    Prop :=
  ∀ (x a w), SmallWidth.innerRadius ε ≤ exp a → f (P.polarFrame x a w) = P.polarFrame x a
    (w+cutoff ε (exp a) • (c.im • Complex.I))

structure ShiftedCollar (ε : ℝ) (P : NormalRotation)
    (B : DefiningMap) extends CollarModel ε P B where
 offset : ℂ
 smallOffset : SmallOffset ε B offset
 diffeo : ComplexPlanePair≃ₘ[ℝ]ComplexPlanePair
 orientationPreserving : OrientationPreserving diffeo
 shiftsCollar : ShiftsCollar ε P offset diffeo

namespace SmallOffset
variable {f : ComplexPlanePair ≃ₘ[ℝ] ComplexPlanePair} (b : SmallWidth ε) (h : SmallOffset ε B c)
include h
lemma norm_cutoff_im_le {t} : ‖cutoff ε t • (c.im • Complex.I)‖ ≤ ε := by
 rw [norm_smul,norm_smul,Complex.norm_I,mul_one]; change |cutoff ε t| * |c.im| ≤ ε; rw [abs_of_nonneg (cutoff_bounds t).1]
 exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (cutoff_bounds t).2)
   ((Complex.abs_im_le_norm c).trans h.norm_lt_width.le)

end SmallOffset
namespace ShiftedCollar

variable (F : ShiftedCollar ε P B)

abbrev pulledMap := B.pullback F.diffeo
local notation "εt"=> SmallWidth.innerRadius ε
local notation "z"=> F.offset
lemma pulledMap_on_collar (x a w) (h : exp a ∈ Icc εt (1+4*ε)) (q : ‖w‖ ≤ 4*ε) : let r := P.polarFrame x a w;r ∈ F.pulledMap.domain ∧ F.pulledMap.toFun r = Complex.mk a (w.im+cutoff ε (exp a)* (z).im) := by
 let v := exp a; let u : ℂ := cutoff ε v • ((z).im • Complex.I)
 have i : |exp a-1| ≤5*ε:=by rw [abs_le]; unfold SmallWidth.innerRadius at h; have i:= F.pos; constructor <;> linarith [h.1,h.2]
 have j : ‖w+u‖≤5*ε:=by have t : ‖u‖≤ ε := F.smallOffset.norm_cutoff_im_le; linarith [norm_add_le w u]
 have t := F.map_on_collar x a (w+u) i j
 have p : F.diffeo (P.polarFrame x a w) = P.polarFrame x a (w+u) := F.shiftsCollar x a w h.1
 refine ⟨(show F.diffeo (P.polarFrame x a w) ∈ B.domain from p.symm ▸ t.1), ?_⟩
 show B.toFun (F.diffeo (P.polarFrame x a w)) = _; rw [p, t.2]; simp [u, v]

end ShiftedCollar

end

end OAI.Geometry.Skein.TubeSlices

namespace OAI.Geometry.Skein.TubeSlices

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function
open Skein
noncomputable section

open CircleCoordinates.Winding CircleCoordinates.ComplexCoordinates Real Metric
open SmallWidth
variable {ε : ℝ} {P : NormalRotation} {B : DefiningMap} {c : ℂ}
namespace DefiningMap
variable {y x : ℂ} {T : ℝ}

lemma injective_of_det_ne_zero {L : ℂ→L[ℝ]ℂ} (p : L.det ≠ 0) : Injective L := by
 let k := LinearMap.equivOfIsUnitDet (f := L.toLinearMap) (isUnit_iff_ne_zero.mpr p)
 exact (show ⇑k = ⇑L from funext fun x => LinearMap.equivOfIsUnitDet_apply _ x) ▸ k.injective

variable (p : B.RegularSlice y T) (u : x ∈ B.sliceFiber T y)

include p u
lemma localDiffeomorph_slice : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ B.slice x :=
  Khovanov.DoublePoints.trans_near rfl
 ((B.isOpen_sliceDomain.eventually_mem u.1.2).mono fun _ m => B.contDiffAt_slice m)
   ((B.contDiffAt_slice u.1.2 |>.differentiableAt (by simp)).hasFDerivAt)
   (fun x q => injective_of_det_ne_zero (p _ u) (q.trans (map_zero _).symm))

lemma exists_sliceChart : ∃ v : Manifold.SmoothChart ℂ ℂ, ⇑v = B.slice ∧ x ∈ v.source := by
 obtain ⟨A, k, h, e⟩ :=
   Manifold.EmbeddingChart.chart_near id (K := {x}) isCompact_singleton (injOn_singleton B.slice x)
     (fun y m => (show y = x from m) ▸ localDiffeomorph_slice p u) (subset_univ _) isOpen_univ
 exact ⟨A, e, k rfl⟩

omit u in
lemma finite_sliceFiber (z : ‖y‖ ≤ B.radius) : (B.sliceFiber T y).Finite := by
 apply (DefiningMap.isCompact_sliceFiber z).finite; apply isDiscrete_iff_forall_mem_exists_isOpen.mpr; intro x u
 obtain ⟨a, e, h⟩ := DefiningMap.exists_sliceChart p u; refine ⟨a.source, a.open_source, ?_⟩
 ext y; refine ⟨fun m => a.injOn_source m.1 h ((congrFun e _).trans ((slice_eq m.2).trans ((slice_eq u).symm.trans (congrFun e _).symm))), fun w => ?_⟩; exact (show y = x from w) ▸ (show _ from ⟨h, u⟩)

omit p u in
lemma exists_locally_constant_extension {V : Type} {S : Set ℂ} (z : S.Finite) (f : ℂ→V) :
    ∃ u : ℂ→V, ∀ x ∈ S, ∀ᶠ y in 𝓝 x, u y = f x := by

 classical
 induction S, z using Set.Finite.induction_on with
 | empty=> exact ⟨f, by simp⟩
 | @insert u T h k q=>
   obtain ⟨a, p⟩ := q; let H := closure T; have e := k.isClosed.closure_eq
   obtain ⟨C, D, c, d, cv, dv, k2⟩ :=
     normal_separation (show IsClosed ({u} : Set ℂ) from isClosed_singleton) k.isClosed (by simpa)
   use C.piecewise (fun _ => f u) a; intro x v
   rcases v with v|v; · subst x; filter_upwards [c.mem_nhds (cv rfl)] with y q using ite_eq_left q
   filter_upwards [d.mem_nhds (dv v), p x v] with y q l using (ite_eq_right
       (Set.disjoint_right.mp k2 q)).trans l

private def offsetMap (B : DefiningMap) (e : ℂ→ℂ) (v : ComplexPlanePair) : ComplexPlanePair :=
  (B.toFun v+e v.1, v.2)

lemma localDiffeomorph_offsetMap (q : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ComplexPlanePair) 𝓘(ℝ, ComplexPlanePair) ∞
      (fun v : ComplexPlanePair => offsetMap B (fun _ => q) v) (x, (0 : ℂ)) := by
 let X : ComplexPlanePair := (x, 0)
 let L : ℂ →L[ℝ] ComplexPlanePair := ContinuousLinearMap.inl ..
 have h := B.smoothAt X u.1.2 |>.differentiableAt (by simp) |>.hasFDerivAt
 have l : fderiv ℝ B.slice x = (fderiv ℝ B.toFun X).comp L := (h.comp x L.hasFDerivAt).fderiv
 apply Khovanov.DoublePoints.trans_near rfl ((B.isOpen_domain.eventually_mem
       (show X ∈ B.domain from u.1.2)).mono
     (fun z m => ((B.smoothAt z m).add contDiffAt_const).prodMk contDiffAt_snd))
   ((h.add_const _).prodMk ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt))
 rintro ⟨w, z⟩ v
 obtain rfl : z = 0 := congrArg Prod.snd v
 exact Prod.ext (injective_of_det_ne_zero (p x u) (show fderiv ℝ B.slice x w = fderiv ℝ B.slice x 0 from by rw [map_zero, l]; exact congrArg Prod.fst v)) rfl
omit u
local notation "D₀"=> B.sliceFiber T y
private lemma exists_offsetChart (v : ‖y‖ ≤ B.radius) :
    ∃ (e : ℂ→ℂ) (Q : Manifold.SmoothPartialEquiv ComplexPlanePair ComplexPlanePair ComplexPlanePair
        ComplexPlanePair), (∀ x ∈ D₀, ∀ᶠ u in 𝓝 x, e u = x) ∧
      (Q : ComplexPlanePair→ComplexPlanePair) = offsetMap B e ∧ ∀ x ∈ D₀, (x, (0 : ℂ)) ∈
      Q.source := by
 obtain ⟨e, c⟩ := exists_locally_constant_extension (finite_sliceFiber p v) id
 let K := (fun x : ℂ => (x, (0 : ℂ))) '' D₀
 have k : IsCompact K := ((finite_sliceFiber p v).image _).isCompact
 have i : InjOn (offsetMap B e) K := by
   rintro _ ⟨x, q, rfl⟩ _ ⟨z, l, rfl⟩ w
   have h (x : ℂ)(u : x ∈ D₀) : offsetMap B e (x, 0) = (y, x-x)+(x, 0) := by
     unfold offsetMap; rw [show B.toFun _ = y from u.2, show e x = x from (c x u).self_of_nhds]; simp
   rw [h _ q, h _ l] at w; congr; simpa using congrArg Prod.fst w
 have s (x : ℂ)(u : x ∈ D₀) :
     IsLocalDiffeomorphAt 𝓘(ℝ, ComplexPlanePair) 𝓘(ℝ, ComplexPlanePair) ∞ (offsetMap B e)
       (x, (0 : ℂ)) := by
   apply Manifold.IsLocalDiffeomorphAt.congr (localDiffeomorph_offsetMap p u x); filter_upwards [continuousAt_fst.eventually (c x u)] with u i; rw [offsetMap, offsetMap, show e u.1 = x from i]
 obtain ⟨A, k, h, t⟩ := Manifold.EmbeddingChart.chart_near id k i (fun x m => (show _ from by obtain ⟨x, u, rfl⟩ := m; exact s x u)) (subset_univ _) isOpen_univ
 exact ⟨e, A, c, t, fun x h => k (mem_image_of_mem _ h)⟩

variable {e : ℂ→ℂ} {Q : Manifold.SmoothPartialEquiv ComplexPlanePair ComplexPlanePair
    ComplexPlanePair ComplexPlanePair}
    (t : (Q : ComplexPlanePair→ComplexPlanePair) = offsetMap B e) (j : (x, (0 : ℂ)) ∈ Q.source)

private def freezeChart (Q : Manifold.SmoothPartialEquiv ComplexPlanePair ComplexPlanePair
      ComplexPlanePair ComplexPlanePair) (v : ComplexPlanePair) :=
  ( (Q (v.1, 0)).1, v.2)
omit p
include t
private lemma freezeChart_zero (z : ℂ) : freezeChart Q (z, (0 : ℂ)) = Q (z, (0 : ℂ)) :=
  Prod.ext rfl (by show (0 : ℂ) = _; rw [congrFun t _]; rfl)

include j
private lemma smooth_near_fiber :
    ∀ᶠ v in 𝓝 (x, (0 : ℂ)), ContDiffAt ℝ ∞ (Q.symm ∘ freezeChart Q) v := by
 let f : ComplexPlanePair→ComplexPlanePair := fun u => (u.1, 0)
 let a : ComplexPlanePair := (x, 0); have h : ∀ᶠ v in 𝓝 a, ContDiffAt ℝ ∞ (freezeChart Q) v :=
   ((continuousAt_fst.prodMk continuousAt_const).eventually (Q.open_source.eventually_mem (show f a ∈ Q.source from j))).mono fun z c => (((Q.contMDiffAt c).contDiffAt.comp z (contDiffAt_fst.prodMk contDiffAt_const)).fst).prodMk contDiffAt_snd
 filter_upwards [h, h.self_of_nhds.continuousAt.eventually (Q.open_target.eventually_mem
       (show freezeChart Q a ∈ Q.target from freezeChart_zero t x ▸ Q.mem_target j))] with v m
   i using (Q.symm.contMDiffAt i).contDiffAt.comp v m
omit t j
include p
open Manifold.IsotopyExtension in
private lemma exists_straighteningFamily (v : ‖y‖ ≤ B.radius) (l : D₀ ⊆ ball 0 T) :
    ∃ f : ℂ→ (ℂ≃ₘ[ℝ]ℂ), f 0 = Diffeomorph.refl .. ∧
 (∀ x ∈ D₀, ∀ᶠ s : ComplexPlanePair in 𝓝 (x, (0 : ℂ)), B.toFun (f s.2 s.1, s.2) =
     B.toFun (s.1, 0)) ∧ (∀ t x, T ≤ ‖x‖ → f t x = x) ∧ ContDiff ℝ ∞ (fun s :
     ComplexPlanePair => f s.2 s.1) ∧ ContDiff ℝ ∞ (fun s : ComplexPlanePair => (f s.2).symm
     s.1) := by
 obtain ⟨e, Q, c, t, s⟩ := exists_offsetChart p v
 let g : ComplexPlanePair→ComplexPlanePair := Q.symm ∘ freezeChart Q; let a : ComplexPlanePair→ℂ := fun x => (g x.swap).1
 have k : ∀ x ∈ D₀, a ∘ (fun y => (0, y)) =ᶠ[𝓝 x] id := by
   intro x e; filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually (Q.open_source.eventually_mem (s x e))] with y m; change (Q.symm (freezeChart Q (y, 0))).1 = y; rw [freezeChart_zero t, Q.symm_apply_apply (show (y, 0) ∈ Q.source from m)]
 have h :
     ∀ x ∈ D₀, ∀ᶠ s : ℂ× ℂ in 𝓝 ((0 : ℂ), x), ContMDiffAt (ProductModel ℂ ℂ) 𝓘(ℝ, ℂ) ∞ a s := by
   change ∀ x ∈ D₀, ∀ᶠ s : ComplexPlanePair in 𝓝 ((0 : ℂ), x), ContMDiffAt ((𝓘(ℝ, ℂ)).prod 𝓘(ℝ, ℂ)) _ _ _ _; rw [←modelWithCornersSelf_prod, chartedSpaceSelf_prod]
   intro x v; filter_upwards [(continuousAt_snd.prodMk continuousAt_fst).eventually (smooth_near_fiber t (s x v))] with y m using ((m.comp y (contDiffAt_snd.prodMk contDiffAt_fst : ContDiffAt ℝ ∞ Prod.swap y)).fst).contMDiffAt
 obtain ⟨f, k⟩ :=
   exists_germExtension (E := ℂ) (K := D₀) (finite_sliceFiber p v).isCompact (d := 0) a k h
     (b := show D₀ ⊆ interior (ball 0 T) from (isOpen_ball (x := (0 : ℂ))
         (ε := T)).interior_eq.symm ▸ l) univ_mem
 let S:ComplexPlanePair→ComplexPlanePair:= fun x=>(x.2,x.1); have w: ContMDiff 𝓘(ℝ,ComplexPlanePair) (ProductModel ℂ ℂ) ∞ S:=by rw [ProductModel,←modelWithCornersSelf_prod,chartedSpaceSelf_prod]; exact (contDiff_snd.prodMk contDiff_fst : ContDiff ℝ ∞ S).contMDiff
 refine ⟨f, k.start, fun x v => ?_, fun t x j => ?_, (k.smooth.comp w).contDiff,
     (k.smooth_inv.comp w).contDiff⟩
 · have l : g (x,0)=(x,0):= by unfold g; rw [comp_apply,freezeChart_zero t,Q.symm_apply_apply (s x v)]
   let L := (x, (0 : ℂ)); have H : ContinuousAt g L := (smooth_near_fiber t (s x v) |>.self_of_nhds).continuousAt
   have tq : ContinuousAt (freezeChart Q) L :=
     ((Q.continuousAt (s x v)).comp (x := L) (f := fun v => (v.1, 0))
         (continuousAt_fst.prodMk continuousAt_const)).fst.prodMk continuousAt_snd
   filter_upwards [(continuousAt_snd.prodMk continuousAt_fst).eventually (k.eventually_eq x v),
       H.eventually (show ∀ᶠ y : ComplexPlanePair in 𝓝 (g L), e y.1 = x from l.symm ▸
         (continuousAt_fst (p := L)).eventually (c x v)), H.eventually (show ∀ᶠ y in 𝓝 (g L),
         y ∈ Q.source from l.symm ▸ Q.open_source.eventually_mem (s x v)),
       (continuousAt_fst (p := L)).eventually (c x v), tq.eventually
       (Q.open_target.eventually_mem (show freezeChart Q L ∈ Q.target from freezeChart_zero t x ▸
           Q.mem_target (s x v)))] with y u h j c τ
   have v : Q (g y) = freezeChart Q y := ?_
   change f y.2 y.1 = (g y).1 at u
   unfold freezeChart at v; rw [congrFun t _, congrFun t _, offsetMap, offsetMap, h, c] at v; rw [u]; nth_rw 1 [← (show (g y).2 = y.2 from (Prod.mk.inj v).2)]; exact add_right_cancel (congrArg Prod.fst v)

   exact Q.apply_symm_apply τ
 · obtain ⟨K, m, j', u⟩ := k.compact_support; exact u x (mt (fun a => mem_ball_zero_iff.mp (j' a)) (not_lt.mpr j)) t
-- Glue to `ComplexPlanePair`.
private def fiberDiffeomorph (f : ℂ→ (ℂ≃ₘ[ℝ]ℂ))
    (k : ContDiff ℝ ∞ (fun s : ComplexPlanePair => f s.2 s.1))
    (m : ContDiff ℝ ∞ (fun s : ComplexPlanePair => (f s.2).symm s.1)) :
    ComplexPlanePair≃ₘ[ℝ]ComplexPlanePair where
 toFun x := (f x.2 x.1, x.2)
 invFun x := ((f x.2).symm x.1, x.2)
 left_inv _ := Prod.ext ((f _).symm_apply_apply _) rfl
 right_inv _ := Prod.ext ((f _).apply_symm_apply _) rfl
 contMDiff_toFun := (k.prodMk contDiff_snd).contMDiff
 contMDiff_invFun := (m.prodMk contDiff_snd).contMDiff

local notation "ζ"=> ℂ
lemma exists_straightening (v : ‖y‖ ≤ B.radius) (l : D₀ ⊆ ball 0 T) (pos : 0 < T) :
    ∃ f : ComplexPlanePair ≃ₘ[ℝ]ComplexPlanePair, OrientationPreserving f ∧
  (∀ x : ComplexPlanePair, T ≤ ‖x.1‖ → f x = x) ∧ (∀ x : ℂ, f (x, (0 : ℂ)) = (x, (0 : ℂ))) ∧ ∀ x ∈
    D₀, ∀ᶠ s : ComplexPlanePair in 𝓝 (x, (0 : ℂ)), (B.pullback f).toFun s = B.slice s.1 := by
 obtain ⟨f, e, p, k, h, l⟩ := exists_straighteningFamily p v l
 let g := fiberDiffeomorph f h l
 have o x (t : T ≤ ‖x.1‖) : g x = x := Prod.ext (k _ _ t) rfl
 exact ⟨g, by
    let x : ℂ := Complex.ofReal (T+1)
    have u : T< ‖x‖:=by unfold x; rw [Complex.norm_real, Real.norm_eq_abs,abs_of_pos (add_pos pos zero_lt_one)]; linarith
    apply OrientationPreserving.of_eventually_id (x,(0:ℂ)); filter_upwards [((continuousAt_fst (p:=(x,(0:ζ)))).norm).eventually (lt_mem_nhds u)] with a p using o a (le_of_lt (show T< ‖a.1‖ from p)),o, (fun x=> Prod.ext (by change f 0 x=x; rw [e]; rfl) rfl), p⟩

end DefiningMap

end

end OAI.Geometry.Skein.TubeSlices

namespace OAI.Geometry.Skein.TubeSlices

open Function Set Filter Manifold.PartialDiffeomorph
open scoped _root_.Topology _root_.Manifold ContDiff Function
open Skein
noncomputable section

open CircleCoordinates.Winding CircleCoordinates.ComplexCoordinates Real Metric
variable {B : DefiningMap} {ε : ℝ} {y : ℂ} {k : ℝ}

abbrev LocallyVertical (B : DefiningMap) (x : ℂ) :=
  (fun v : ComplexPlanePair => B.toFun v)=ᶠ[𝓝 (x, (0 : ℂ))] (fun v => B.slice v.1)

namespace DefiningMap

variable (v : ‖y‖ < B.radius) (b : (B.sliceFiber k y) ⊆ ball 0 k) (z : B.RegularSlice y k)
  (l : ∀ x ∈ (B.sliceFiber k y), LocallyVertical B x)
include z
private def sliceChart (i : (B.sliceFiber k y)) : Manifold.SmoothChart ℂ ℂ :=
  (DefiningMap.exists_sliceChart z i.prop).choose
local notation "Z"=> DefiningMap.sliceChart z

abbrev sliceDet (B : DefiningMap) (u : ℂ) := (fderiv ℝ B.slice u).det

include v

abbrev PairIndex (n : ℕ) : Type := Fin n× Bool

structure PairedFibers (B : DefiningMap) (k : ℝ) (x : Bool→ℂ) {n : ℕ} (a : PairIndex n→ℂ) :
    Prop where
 injective : Injective a
 range_eq (s) : range (fun i : Fin n => a (i, s)) = B.sliceFiber k (x s)
 mem_ball (i) : a i ∈ ball 0 k
 locallyVertical (i) : LocallyVertical B (a i)
 same_sign (u : Fin n) : 0 < (fderiv ℝ B.slice (a (u, true))).det * (fderiv ℝ B.slice (a (u, false))).det

namespace PairedFibers
variable {S : Bool→ℂ} {n : ℕ} {a : PairIndex n→ℂ} (p : PairedFibers B k S a)
omit v z
include p
lemma mem_sliceFiber (i : PairIndex n) : a i ∈ B.sliceFiber k (S i.2) :=
  p.range_eq i.2 ▸ mem_range_self i.1

lemma det_ne_zero (i : PairIndex n) : DefiningMap.sliceDet B (a i) ≠ 0 := by
 intro w; change (fderiv ℝ B.slice (a i)).det = 0 at w; obtain ⟨i, s⟩ := i; have h := p.same_sign i; cases s <;> rw [show (fderiv ℝ B.slice _).det = 0 from w] at h <;> simp_all

end PairedFibers

end DefiningMap

end

end OAI.Geometry.Skein.TubeSlices

namespace OAI.Geometry.Skein.TubeSlices

open Function Set Filter Manifold.PartialDiffeomorph
open scoped _root_.Topology _root_.Manifold ContDiff Function
open Skein
noncomputable section

open CircleCoordinates.Winding CircleCoordinates.ComplexCoordinates Real Metric
variable {B : DefiningMap} {ε : ℝ} {P : NormalRotation}
namespace DiskMotion
variable {U : Set ℂ} {x y z : ℂ} {a : ℝ}

def SupportedIn (U : Set ℂ) (f : ℂ≃ₘ[ℝ]ℂ) : Prop := EqOn f id Uᶜ

lemma supportedIn_refl : SupportedIn U (Diffeomorph.refl ..) := fun _ _ => rfl

lemma supportedIn_symm {f : ℂ≃ₘ[ℝ]ℂ} (p : SupportedIn U f) : SupportedIn U f.symm := by
  intro x v; rw [← show f.symm (f x) = id x from f.symm_apply_apply x, p v]; rfl

lemma supportedIn_trans {f g : ℂ≃ₘ[ℝ]ℂ} (p : SupportedIn U f) (h : SupportedIn U g) :
    SupportedIn U (f.trans g) :=
  fun _ v => (congrArg g (p v)).trans (h v)

lemma map_mem_iff {f : ℂ≃ₘ[ℝ]ℂ} (p : SupportedIn U f) {x : ℂ} : f x ∈ U ↔ x ∈ U :=
 by
   constructor
   · intro h; by_contra e; rw [p e] at h; exact e h
   intro h; by_contra e; exact e ((congrArg (·∈U) (f.injective (show f x = f (f x) from (p e).symm))) ▸ h)

abbrev CanMove (U : Set ℂ) (x y : ℂ) := ∃ f : ℂ ≃ₘ[ℝ]ℂ, SupportedIn U f ∧ f x = y

lemma eventually_canMove (e : IsOpen U) (h : x ∈ U) : ∀ᶠ y in 𝓝 x, CanMove U x y := by
 let F (p : ComplexPlanePair) := p.2+p.1; let K : Set ℂ := {x}; let m : K ⊆ interior U := e.interior_eq.symm ▸ singleton_subset_iff.mpr h
 have k: ContMDiff (Manifold.IsotopyExtension.ProductModel ℂ ℂ) 𝓘(ℝ,ℂ) ∞ F:=by rw [Manifold.IsotopyExtension.ProductModel,←modelWithCornersSelf_prod,chartedSpaceSelf_prod]; exact (contDiff_snd.add contDiff_fst : ContDiff ℝ ∞ F).contMDiff
 obtain ⟨f, p⟩ :=
   Manifold.IsotopyExtension.exists_germExtension (E := ℂ) (K := K) isCompact_singleton (d := 0) F
     (fun _ _ => Eventually.of_forall fun y => (show F (0, y) = y from add_zero _))
     (fun _ _ => Eventually.of_forall fun _ => k.contMDiffAt) m univ_mem
 let V : Tendsto (fun y => (y-x, x)) (𝓝 x) (𝓝 ((0 : ℂ), x)) := by
   simpa [ContinuousAt] using (show ContinuousAt (fun y => (y-x, x))
       x from (continuousAt_id.sub continuousAt_const).prodMk continuousAt_const)
 obtain ⟨K, a, v, b⟩ := p.compact_support; filter_upwards [V.eventually (p.eventually_eq x rfl)] with y a; refine ⟨f (y-x), fun u v0 => b u (mt (@v u) v0) _, (show f (y-x) x = x+(y-x) from a).trans ?_⟩; ring

lemma canMove_symm (p : CanMove U x y) : CanMove U y x := by
  obtain ⟨f, k, rfl⟩ := p; exact ⟨f.symm, supportedIn_symm k, f.symm_apply_apply x⟩

lemma canMove_trans (p : CanMove U x y) (q : CanMove U y z) : CanMove U x z := by
  obtain ⟨f, k, rfl⟩ := p; obtain ⟨g, l, rfl⟩ := q; exact ⟨f.trans g, supportedIn_trans k l, rfl⟩

lemma canMove_of_preconnected (p : IsPreconnected U) (o : IsOpen U) (h : x ∈ U) (e : y ∈ U) :
    CanMove U x y := by
 let Q:= {y| CanMove U x y}
 have w {y} (s : y ∈ U) (l : y ∈ Q) : y ∈ interior Q :=
   mem_interior_iff_mem_nhds.mpr ((eventually_canMove o s).mono fun z t => canMove_trans l t)
 have k : U ⊆ interior Q ∪ interior (Qᶜ) := by
   intro y t; by_cases m : y ∈ Q; exact Or.inl (w t m); exact Or.inr (mem_interior_iff_mem_nhds.mpr ((eventually_canMove o t).mono fun z t v => m (canMove_trans v (canMove_symm t))))
 have e0 :=
   p.subset_left_of_subset_union isOpen_interior isOpen_interior
     (disjoint_compl_right.mono interior_subset interior_subset) k ⟨x, h,
       w h (show x ∈ Q from ⟨Diffeomorph.refl .., supportedIn_refl, rfl⟩)⟩
 change y ∈ Q; exact interior_subset (e0 e)

lemma preconnected_ball_diff_finite {S : Set ℂ} (p : S.Finite) (e : 0 < a) :
    IsPreconnected (ball (0 : ℂ) a \ S) := by
 let f := OpenPartialHomeomorph.univBall (0 : ℂ) a
 have k : f.source = univ := OpenPartialHomeomorph.univBall_source ..
 have m : f.target = ball (0 : ℂ) a := OpenPartialHomeomorph.univBall_target _ e
 have v : IsPreconnected ((f ⁻¹' S)ᶜ) :=
   ( (p.preimage (fun x _ y _ h => f.injOn (k.symm ▸ mem_univ _) (k.symm ▸ mem_univ _)
           h)).countable.isConnected_compl_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank
         (by simp))).isPreconnected
 rw [show ball (0 : ℂ) a\ S = f '' (f ⁻¹' S)ᶜ from ?_]; exact v.image _ (OpenPartialHomeomorph.continuous_univBall ..).continuousOn
 ext x; constructor
 · intro t; obtain ⟨x, h, rfl⟩ := f.surjOn (m.symm ▸ t.1); exact ⟨x, t.2, rfl⟩
 rintro ⟨z, p, rfl⟩; exact ⟨m ▸ f.map_source (k.symm ▸ mem_univ z), p⟩

local notation "o"=> ball (0:ℂ) a
lemma move_finite {V : Type} (T : Set V) (k : T.Finite) (F G : V→ℂ) (p : InjOn F T) (q : InjOn G T)
    (w : MapsTo F T o) (b : MapsTo G T o) (e : 0 < a) :
    ∃ f : ℂ≃ₘ[ℝ]ℂ, SupportedIn o f ∧ EqOn (f ∘ F) G T := by
 induction T, k using Set.Finite.induction_on with
 | empty=> exact ⟨Diffeomorph.refl ..,supportedIn_refl,fun _ h=> False.elim h⟩
 | @insert v U u k h=>
   let P : Set ℂ := o \ G '' U; have t := mem_insert v U
   have k0 := k.image G
   obtain ⟨f, c, m⟩ :=
     h (p.mono (subset_insert ..)) (q.mono (subset_insert ..)) (fun x h => w (Or.inr h))
       (fun x h => b (Or.inr h))
   have κ : f (F v) ∈ P :=
     ⟨(map_mem_iff c).mpr (w t), by rintro ⟨x, l, e⟩;exact u ((p (Or.inr l) t (f.injective ((m l).trans e))) ▸ l)⟩
   have i : G v ∈ P := ⟨b t, by rintro ⟨x, l, e⟩; exact u ((q (Or.inr l) t e) ▸ l)⟩
   obtain ⟨g, r, a⟩ :=
     canMove_of_preconnected (preconnected_ball_diff_finite k0 e) (isOpen_ball.sdiff k0.isClosed) κ
       i
   refine ⟨f.trans g, supportedIn_trans c (fun x h => r (mt (fun v : P x => v.1) h)), fun x j => ?_⟩
   rcases j with p|p; subst x; exact a
   exact (congrArg g (m p)).trans (r (fun v => v.2 (mem_image_of_mem _ p)))

lemma move_configuration {V : Type}[Finite V] (F G : V→ℂ) (p : Injective F) (q : Injective G)
    (w : ∀ x, ‖F x‖ < a) (b : ∀ x,‖G x‖ < a) (e : 0 < a) :
    ∃ f : ℂ≃ₘ[ℝ]ℂ, SupportedIn o f ∧ f ∘ F = G := by
 obtain ⟨f, h, z⟩ := move_finite univ (Set.finite_univ) F G p.injOn q.injOn (fun i _ => mem_ball_zero_iff.mpr (w i)) (fun i _ => mem_ball_zero_iff.mpr (b i)) e; exact ⟨f, h, funext fun x => z (mem_univ _)⟩

private lemma exists_norm_gt (p : 0 < a) : ∃ z : ℂ, a < ‖z‖ := by
  refine ⟨Complex.ofReal (a+1), ?_⟩; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (add_pos p zero_lt_one)]; linarith

variable (f : ℂ≃ₘ[ℝ]ℂ) (h : SupportedIn (ball 0 a) f) (p : 0 < a)

def liftFirst : ComplexPlanePair ≃ₘ[ℝ]ComplexPlanePair where
 toFun x := (f x.1, x.2)
 invFun x := (f.symm x.1, x.2)
 left_inv _ := Prod.ext (f.symm_apply_apply _) rfl
 right_inv _ := Prod.ext (f.apply_symm_apply _) rfl
 contMDiff_toFun := ((f.contMDiff.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
 contMDiff_invFun := ((f.symm.contMDiff.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
include h p
lemma orientationPreserving : OrientationPreserving f := by
 obtain ⟨x, t⟩ := exists_norm_gt p; apply OrientationPreserving.of_eventually_id x; filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds t)] with y t using h (mt mem_ball_zero_iff.mp (not_lt.mpr (le_of_lt t)))

omit p in
lemma liftFirst_of_le_norm (x : ComplexPlanePair) (m : a ≤ ‖x.1‖) : liftFirst f x = x :=
  Prod.ext (h (mt mem_ball_zero_iff.mp (not_lt.mpr m))) rfl

lemma orientationPreserving_liftFirst : OrientationPreserving (liftFirst f) := by
 obtain ⟨x, t⟩ := exists_norm_gt p; apply OrientationPreserving.of_eventually_id (x, (0 : ℂ)); filter_upwards [continuousAt_fst.norm.eventually (lt_mem_nhds (show a < ‖x‖ from t))] with x v using liftFirst_of_le_norm f h x (le_of_lt v)

end DiskMotion

end

end OAI.Geometry.Skein.TubeSlices
