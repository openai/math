import OAI.Geometry.Skein.SliceStraightening

/-!
After rescaling, the paired fibers in a ball are annuli and parallel disks transverse to the
boundary sphere.
-/

namespace OAI.Geometry.Skein.TubeSlices

open Function Set Filter Manifold.PartialDiffeomorph
open scoped _root_.Topology _root_.Manifold ContDiff Function
open Skein
noncomputable section

open CircleCoordinates CircleCoordinates.Winding CircleCoordinates.ComplexCoordinates Real Metric
open SmallWidth DefiningMap
variable {B : DefiningMap} {ε : ℝ} {P : NormalRotation} {y : ℂ} {k : ℝ} {r : ℝ}
namespace DiskCenters

abbrev count (n : ℕ) := Fintype.card (PairIndex n)

abbrev indexEquiv (n : ℕ) := Fintype.equivFin (PairIndex n)

variable {n : ℕ}

abbrev center (i : PairIndex n) : ℂ :=
  Latitude.radius Subdivision.slope • unitVector (Subdivision.midpoint (indexEquiv n i))

lemma ring_radius : Latitude.radius Subdivision.slope = (3 : ℝ)/5 := by
  unfold Latitude.radius; rw [Subdivision.normalizer_slope]; norm_num

lemma norm_center (i : PairIndex n) : ‖center i‖ = 3/5 := by
  rw [center, ring_radius, norm_smul, Real.norm_eq_abs, norm_unitVector]; norm_num

lemma injective_center : Injective (center (n := n)) := by
 intro i j q; set f := indexEquiv n; let a := Subdivision.midpoint (k := count n)
 have l (i): a i=Subdivision.angle i 0:=by simp [Subdivision.angle,a]
 have v(i): a i∈ Ico 0 (0+Winding.period):= by rw [l,zero_add]; exact Subdivision.angle_mem_period ..
 have t : unitVector (a (f i)) = unitVector (a (f j)) :=
   smul_right_injective _ (Latitude.radius_pos Subdivision.slope).ne' q
 obtain u := injOn_unitVector 0 (v _) (v _) t; rw [l, l] at u; exact f.injective (by_contra fun t => Subdivision.angles_ne t u)

end DiskCenters

abbrev outerRadius (ε : ℝ) := 1+ε

namespace SmallWidth
variable (p : SmallWidth ε)
include p
lemma outerRadius_pos : 0 < outerRadius ε := add_pos zero_lt_one p.pos

lemma le_collar_bound {a : ℝ} (j : a ≤ outerRadius ε) : a ≤ 1+4*ε :=
  j.trans (by unfold outerRadius; linarith [p.pos])

lemma middleRadius_lt_outer : middleRadius ε < outerRadius ε := by
  unfold middleRadius outerRadius; linarith [p.pos]

lemma norm_center_lt_inner (n : ℕ) (i : DefiningMap.PairIndex n) :
    ‖outerRadius ε • DiskCenters.center i‖ < innerRadius ε := by
  rw [norm_smul_of_nonneg p.outerRadius_pos.le, DiskCenters.norm_center]; unfold outerRadius innerRadius; nlinarith [p.le_bound]

end SmallWidth

def levelValue (c : ℂ) (r : ℝ) (s : Bool) := c + r • (ParallelTori.axis 0 s : ℂ)

lemma im_levelValue {s} : (levelValue y r s).im = y.im := by simp [levelValue]

abbrev normalizedRadius (ε t : ℝ) := Real.exp t / outerRadius ε

structure InCollar (ε : ℝ) (B : DefiningMap) (c : ℂ) : Prop where
  norm_le : ‖c‖ ≤ B.radius
  lt_exp_re : middleRadius ε < Real.exp c.re
  exp_re_lt : Real.exp c.re < outerRadius ε

structure AnnularRadii (ε : ℝ) (B : DefiningMap) (c : ℂ) (r : ℝ) where
 radius_pos : 0 < r
 inCollar (i) : InCollar ε B (levelValue c r i)
 pair : SlopePair
 outer_eq : Latitude.radius pair.upper = normalizedRadius ε (levelValue c r false).re
 inner_eq : Latitude.radius pair.lower = normalizedRadius ε (levelValue c r true).re

namespace InCollar
variable (p : SmallWidth ε) (s : InCollar ε B y)
include s p

lemma normalizedRadius_bounds : 49/50 ≤ normalizedRadius ε y.re ∧ normalizedRadius ε y.re < 1 := by
 refine ⟨(le_div_iff₀ p.outerRadius_pos).mpr ?_, (div_lt_one p.outerRadius_pos).mpr s.exp_re_lt⟩
 unfold outerRadius; have h : 1-2*ε < exp _ := s.lt_exp_re; nlinarith [p.le_bound]

end InCollar
namespace SmallOffset
variable {u : ℂ}

lemma collar_bounds (_p:SmallWidth ε)(v:SmallOffset ε B u) : ‖u‖< B.radius ∧ middleRadius ε < Real.exp u.re ∧ Real.exp u.re < outerRadius ε:=by have a:=abs_lt.mp v.exp_re_bound; refine ⟨v.norm_lt_radius,?_,?_⟩ <;> first | (unfold outerRadius; linarith [a.1,a.2,_p.pos]) | (unfold middleRadius; linarith [a.1,a.2,_p.pos])

end SmallOffset

structure PairedLayout (ε : ℝ) (P : NormalRotation) (B : DefiningMap)
    (r : ℝ) extends ShiftedCollar ε P B where
 radii : AnnularRadii ε B offset r
 numPairs : ℕ
 pairedFibers : DefiningMap.PairedFibers toShiftedCollar.pulledMap (innerRadius ε) (levelValue offset r) (fun i : PairIndex numPairs => outerRadius ε • DiskCenters.center i)

end

end OAI.Geometry.Skein.TubeSlices

namespace OAI.Geometry.Skein.TubeSlices

open Function Set Filter Manifold.PartialDiffeomorph
open scoped _root_.Topology _root_.Manifold ContDiff Function
open Skein
noncomputable section

open CircleCoordinates CircleCoordinates.Winding CircleCoordinates.ComplexCoordinates Real Metric
open SmallWidth DefiningMap
variable {B : DefiningMap} {ε : ℝ} {P : NormalRotation} {y : ℂ} {k : ℝ} {r : ℝ}
namespace LocallyVertical

abbrev VerticalFiber (B : DefiningMap) (y : ℂ) (q : ComplexPlanePair) : Prop :=
  (q ∈ B.fiber y ↔ (q.1, (0 : ℂ)) ∈ B.fiber y) ∧ ((q.1, (0 : ℂ)) ∈ B.fiber y →
      B.toFun=ᶠ[𝓝 q] B.slice ∘ Prod.fst)

variable (L : ∀ x ∈ B.sliceFiber k y, LocallyVertical B x) (e : ‖y‖ ≤ B.radius)

include L e in
private lemma eventually_vertical (q : ℂ) (h : ‖q‖ ≤ k) :
    ∀ᶠ x in 𝓝 (q, (0 : ℂ)), VerticalFiber B y x := by
 by_cases k' : (q, (0 : ℂ)) ∈ B.fiber y; swap
 · filter_upwards [(B.isClosed_fiber e).isOpen_compl.mem_nhds k',
       (continuousAt_fst.prodMk continuousAt_const).eventually
       ((B.isClosed_fiber e).isOpen_compl.mem_nhds k')] with u p t using (show VerticalFiber B y
       u from ⟨iff_of_false p t, fun x => absurd x t⟩)
 let a := (q, (0 : ℂ)); let f (x : ComplexPlanePair) : ComplexPlanePair := (x.1, 0); have u : Tendsto f (𝓝 a) (𝓝 a) := continuousAt_fst.prodMk continuousAt_const
 have p : ∀ᶠ u in 𝓝 a, u ∈ B.domain := B.isOpen_domain.eventually_mem k'.1
 have k := eventually_eventually_nhds.mpr (L q (mem_sliceFiber.mpr ⟨h, k'⟩))
 filter_upwards [p, u.eventually p, k] with u t b k; refine ⟨?_, fun _ => k⟩
 change (_ ∧ B.toFun u = y) ↔ _ ∧ B.slice u.1 = y; exact and_congr (iff_of_true t b) (congrArg (·=y) k.self_of_nhds ▸ Iff.rfl)

include L e in
lemma exists_vertical_width :
    ∃ η > 0, ∀ (x : ComplexPlanePair), ‖x.1‖ ≤ k→ ‖x.2‖ < η → VerticalFiber B y x := by
 let D := closedBall (0 : ℂ) k
 let : CompactSpace (↥D) := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
 let f : ℂ× (↥D) → ComplexPlanePair := fun p => (p.2.val, p.1)
 have p : Continuous f := (continuous_subtype_val.comp continuous_snd).prodMk continuous_fst
 have u : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ x:↥D, VerticalFiber B y (x.val, w) :=
   SeparatingCut.tube_around (p := VerticalFiber B y ∘ f) (fun y => p.continuousAt
       (x := ((0 : ℂ), y))|>.eventually (eventually_vertical L e _
         (mem_closedBall_zero_iff.mp y.prop)))
 obtain ⟨a, f, g⟩ := Metric.mem_nhds_iff.mp u; exact ⟨a, f, fun x p u => (show ∀ x' : D, VerticalFiber B y (x'.val, x.2) from g (mem_ball_zero_iff.mpr u)) ⟨x.1, mem_closedBall_zero_iff.mpr p⟩⟩

end LocallyVertical

structure RadialScale (ε κ d : ℝ) : Prop extends SmallWidth ε where
    inner_pos : 0 < d
    inner_le_outer : d ≤ κ

namespace RadialScale
variable {κ d : ℝ} (p : RadialScale ε κ d)

def factor (ε κ d x : ℝ) := d+(κ-d)*cutoff ε x

omit p in
lemma contDiff_factor : ContDiff ℝ ∞ (factor ε κ d) :=
  contDiff_const.add (contDiff_const.mul contDiff_cutoff)
include p
lemma factor_bounds (x) : factor ε κ d x ∈ Icc d κ := by
  unfold factor; have v := @cutoff_bounds ε x; constructor <;> nlinarith [v.1, v.2, p.inner_le_outer]

lemma factor_inner {x} (l : x ≤ innerRadius ε) : factor ε κ d x = d := by
  rw [factor, p.toSmallWidth.cutoff_inner l, mul_zero, add_zero]

lemma factor_outer {x} (l : middleRadius ε ≤ x) : factor ε κ d x = κ := by
  rw [factor, p.toSmallWidth.cutoff_middle l, mul_one]; ring

lemma factor_pos (x) : 0 < factor ε κ d x := p.inner_pos.trans_le (p.factor_bounds x).1

lemma contDiff_factor_norm : ContDiff ℝ ∞ (fun x : ℂ => factor ε κ d ‖x‖) := by
 apply contDiff_iff_contDiffAt.mpr; intro x; by_cases h : x = 0; swap; exact contDiff_factor.contDiffAt.comp x (contDiffAt_norm ℝ h)
 apply (contDiffAt_const (c := d)).congr_of_eventuallyEq; subst x; filter_upwards [ball_mem_nhds (0 : ℂ) p.toSmallWidth.innerRadius_pos] with y h using p.factor_inner (mem_ball_zero_iff.mp h).le

abbrev scaleSecond (ε κ d : ℝ) (x : ComplexPlanePair) : ComplexPlanePair :=
  (x.1, factor ε κ d ‖x.1‖ • x.2)

def scaleSecondEquiv : ComplexPlanePair≃ₘ[ℝ]ComplexPlanePair where
 toFun := scaleSecond ε κ d
 invFun x := (x.1, (factor ε κ d ‖x.1‖)⁻¹ • x.2)
 left_inv x := Prod.ext rfl (inv_smul_smul₀ (p.factor_pos _).ne' x.2)
 right_inv x := Prod.ext rfl (smul_inv_smul₀ (p.factor_pos _).ne' x.2)
 contMDiff_toFun := (contDiff_fst.prodMk ((p.contDiff_factor_norm.comp contDiff_fst).smul contDiff_snd) : ContDiff ℝ ∞ _).contMDiff
 contMDiff_invFun := (contDiff_fst.prodMk (((p.contDiff_factor_norm.inv fun x => (p.factor_pos (‖(x : ℂ)‖)).ne').comp contDiff_fst).smul contDiff_snd) : ContDiff ℝ ∞ _).contMDiff

omit p in
lemma det_smul_id_pos (r : ℝ) (h : 0 < r) : 0 < (r • ContinuousLinearMap.id ℝ ℂ).det := by
  change 0 < LinearMap.det (r • (LinearMap.id : ℂ→ₗ[ℝ]ℂ)); rw [LinearMap.det_smul, LinearMap.det_id, mul_one]; positivity

def scaling {r : ℝ} (p : 0 < r) : ℂ ≃L[ℝ]ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 r p.ne')

def scaleFirst (p : SmallWidth ε) : ComplexPlanePair≃L[ℝ]ComplexPlanePair :=
  (scaling p.outerRadius_pos).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)

omit p in
lemma orientationPreserving_first (p : SmallWidth ε) :
    OrientationPreserving (scaleFirst p).toDiffeomorph := by
 intro x; change 0 < (fderiv ℝ (scaleFirst p) x).det; rw [(scaleFirst p).fderiv]; change 0 < LinearMap.det (LinearMap.prodMap (outerRadius ε • (LinearMap.id : ℂ→ₗ[ℝ]ℂ)) (LinearMap.id : ℂ→ₗ[ℝ]ℂ)); rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]; exact det_smul_id_pos (outerRadius ε) p.outerRadius_pos

lemma orientationPreserving_second : OrientationPreserving p.scaleSecondEquiv := by
 apply OrientationPreserving.of_pos_at 0; let a : ComplexPlanePair→L[ℝ]ComplexPlanePair := (ContinuousLinearMap.id ℝ ℂ).prodMap (d • ContinuousLinearMap.id ℝ ℂ)
 have w :
     (p.scaleSecondEquiv : ComplexPlanePair→ComplexPlanePair)=ᶠ[𝓝 (0 : ComplexPlanePair)] a := by
   filter_upwards [continuousAt_fst.eventually (ball_mem_nhds (0 : ℂ) p.toSmallWidth.innerRadius_pos)] with x v; refine Prod.ext rfl ?_; change factor _ _ _ _ • x.2 = d • x.2; rw [p.factor_inner (mem_ball_zero_iff.mp v).le]
 rw [w.fderiv_eq, a.fderiv]; change 0 < LinearMap.det (LinearMap.prodMap (LinearMap.id : ℂ→ₗ[ℝ]ℂ) (d • (LinearMap.id : ℂ→ₗ[ℝ]ℂ))); rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul]; exact det_smul_id_pos _ p.inner_pos

def rescale (p : RadialScale ε κ d) : ComplexPlanePair≃ₘ[ℝ]ComplexPlanePair :=
  (scaleFirst p.toSmallWidth).toDiffeomorph.trans p.scaleSecondEquiv

lemma rescale_apply (x : ComplexPlanePair) :
    rescale p x = (outerRadius ε • x.1, factor ε κ d ‖outerRadius ε • x.1‖ • x.2) := rfl

lemma orientationPreserving : OrientationPreserving (rescale p) := by
  apply OrientationPreserving.trans (orientationPreserving_first p.toSmallWidth)
    p.orientationPreserving_second

end RadialScale

open RadialScale

structure ScaledLayout {r : ℝ} (J : PairedLayout ε P B r) (κ W : ℝ) where
    width_pos : 0 < W
    width_bound : κ*W ≤ ε
    innerScale : ℝ
    radialScale : TubeSlices.RadialScale ε κ innerScale
    vertical_inner : ∀ i (x : ComplexPlanePair),‖x.1‖ ≤ innerRadius ε → ‖x.2‖ ≤ innerScale*W →
        LocallyVertical.VerticalFiber J.toShiftedCollar.pulledMap (levelValue J.offset r i) x

namespace ScaledLayout
variable {J : PairedLayout ε P B r} {κ W : ℝ} (A : ScaledLayout J κ W)

def chart := (rescale A.radialScale).trans J.diffeo

lemma orientationPreserving : OrientationPreserving A.chart :=
  A.radialScale.orientationPreserving.trans J.orientationPreserving

abbrev pulledMap := B.pullback A.chart

abbrev aperture (ε : ℝ) := innerRadius ε / outerRadius ε
local notation "R"=> outerRadius ε
local notation "J'"=> J.toShiftedCollar.pulledMap
include A
omit A in
protected lemma norm_smul_le (_A : ScaledLayout J κ W) {x : ℂ} :
    ‖R • x‖ ≤ innerRadius ε ↔ ‖x‖ ≤ aperture ε := by
  rw [norm_smul_of_nonneg J.toSmallWidth.outerRadius_pos.le, mul_comm, aperture,
      le_div_iff₀ J.toSmallWidth.outerRadius_pos]

omit A in
protected lemma norm_smul_lt (_A : ScaledLayout J κ W) {x : ℂ} :
    ‖R • x‖ < innerRadius ε ↔ ‖x‖ < aperture ε := by
  rw [norm_smul_of_nonneg J.toSmallWidth.outerRadius_pos.le, mul_comm, aperture,
      lt_div_iff₀ J.toSmallWidth.outerRadius_pos]

theorem vertical_at_aperture (i : Bool) (x : ComplexPlanePair) (h : ‖x.1‖ ≤ aperture ε)
    (w : ‖x.2‖ ≤ W) :
    LocallyVertical.VerticalFiber A.pulledMap (levelValue J.offset r i) x := by
 let z := rescale A.radialScale
 have u : ‖R • x.1‖ ≤ innerRadius ε := A.norm_smul_le.mpr h
 have e := A.vertical_inner i (z x) u (by change ‖factor ε κ A.innerScale ‖R • x.1‖ • x.2‖ ≤ _; rw [A.radialScale.factor_inner u, norm_smul_of_nonneg A.radialScale.inner_pos.le]; exact mul_le_mul_of_nonneg_left w A.radialScale.inner_pos.le)
 have p (x : ComplexPlanePair) : A.pulledMap.slice x.1 = (J').slice (z x).1 := by
   have h : z (x.1, 0) = ((z x).1, 0) := Prod.ext rfl (smul_zero ..)
   exact congrArg (J').toFun h
 have t : z (x.1, 0) = ((z x).1, 0) := Prod.ext rfl (smul_zero ..)
 have l : (x.1,(0:ℂ))∈A.pulledMap.fiber (levelValue J.offset r i) ↔ ((z x).1,(0:ℂ))∈(J').fiber (levelValue J.offset r i):=by change z (x.1,0)∈(J').fiber (levelValue J.offset r i) ↔ _; rw [t]
 exact ⟨e.1.trans l.symm, fun k => (z.continuous.continuousAt.eventually (show ∀ᶠ y :
         ComplexPlanePair in _, (J').toFun y = (J').slice y.1 from e.2 (l.mp k))).mono fun y
     m => (show _ from m.trans (p y).symm)⟩

end ScaledLayout

end

end OAI.Geometry.Skein.TubeSlices

namespace OAI.Geometry.Skein.TubeSlices

open Function Set Filter Manifold.PartialDiffeomorph
open scoped _root_.Topology _root_.Manifold ContDiff Function
open Skein
noncomputable section

open CircleCoordinates CircleCoordinates.Winding CircleCoordinates.ComplexCoordinates Real Metric
open SmallWidth DefiningMap
variable {B : DefiningMap} {ε : ℝ} {P : NormalRotation} {y : ℂ} {k : ℝ} {r : ℝ}
open RadialScale

namespace ScaledLayout
variable {J : PairedLayout ε P B r} {κ W : ℝ} (A : ScaledLayout J κ W)
local notation "R"=> outerRadius ε
local notation "K"=> J.toShiftedCollar.pulledMap
local notation "Z"=> DiskCenters.center (n:=J.numPairs)
local notation "L"=> ScaledLayout.pulledMap A
lemma slice_scaled (x) : (L).slice x = (K).slice (R • x) :=
  congrArg (K).toFun (show rescale A.radialScale (x, 0) = (R • x, 0) from Prod.ext rfl
      (smul_zero ..))

lemma mem_scaledFiber (y : ℂ) (x : ℂ) :
    x ∈ (L).sliceFiber (aperture ε) y ↔ R • x ∈ (K).sliceFiber (innerRadius ε) y := by
 rw [mem_sliceFiber, mem_sliceFiber]; exact and_congr A.norm_smul_le.symm (show A.radialScale.rescale (x, (0 : ℂ)) ∈ (K).fiber y ↔ _ from by rw [rescale_apply]; simp)

lemma pairedFibers : DefiningMap.PairedFibers (L) (aperture ε) (levelValue J.offset r) Z := by
 apply PairedFibers.mk DiskCenters.injective_center
 · intro s; ext x; rw [A.mem_scaledFiber, ←J.pairedFibers.range_eq]
   constructor
   · rintro ⟨i, h⟩; exact ⟨i, h ▸ rfl⟩
   rintro ⟨i, h⟩; exact ⟨i, smul_right_injective _ J.toSmallWidth.outerRadius_pos.ne' h⟩
 · exact fun i => mem_ball_zero_iff.mpr (A.norm_smul_lt.mp
       (J.toSmallWidth.norm_center_lt_inner _ i))
 · intro i; let z : ComplexPlanePair := (Z i, 0)
   have h : ‖(Z i)‖ ≤ aperture ε := (A.norm_smul_lt.mp (J.toSmallWidth.norm_center_lt_inner _ i)).le
   have a := A.vertical_at_aperture i.2 z h (show ‖(0 : ℂ)‖ ≤ W from by rw [norm_zero]; exact A.width_pos.le)
   exact a.2 ((mem_sliceFiber.mp ((A.mem_scaledFiber _ _).2 (J.pairedFibers.mem_sliceFiber i))).2)
 intro i
 let v : ℂ ≃L[ℝ]ℂ := RadialScale.scaling J.toSmallWidth.outerRadius_pos
 have e(y : DefiningMap.PairIndex J.numPairs) :
     (L).sliceDet (Z y) = (K).sliceDet (R • Z y)*v.toContinuousLinearMap.det := by
   let p : ℂ := Z y; let h := (K).contDiffAt_slice (show v p ∈ (K).sliceDomain from (J.pairedFibers.mem_sliceFiber y).1.2)
   unfold DefiningMap.sliceDet; rw [show (L).slice = (K).slice ∘ v from funext A.slice_scaled, fderiv_comp _ ((h).differentiableAt (by simp)) v.differentiableAt, v.fderiv]; exact LinearMap.det_comp _ _
 have h := J.pairedFibers.same_sign i; change 0 < (K).sliceDet _*(K).sliceDet _ at h
 change 0 < (L).sliceDet _*(L).sliceDet _
 rw [e, e]; have p : 0 < v.toContinuousLinearMap.det := RadialScale.det_smul_id_pos _ J.toSmallWidth.outerRadius_pos; nlinarith only [mul_pos h (mul_pos p p)]

end ScaledLayout

namespace NormalRotation
open _root_.OAI.Geometry.Skein.Sector.Meridian.Transport (AxisChart)

abbrev polarPoint (ε : ℝ) (P : NormalRotation) (x : Circle) (a : ℝ) (w : ℂ) : ComplexPlanePair :=
  (normalizedRadius ε a • x.val, P.act x w)
-- No proof implicit width adjustment within.
variable (p : SmallWidth ε) (t : P = P)
include p
lemma normalizedRadius_pos (a) : 0 < normalizedRadius ε a := div_pos (exp_pos _) p.outerRadius_pos

lemma norm_fst (x a w) : ‖(polarPoint ε P x a w).1‖ = normalizedRadius ε a := by
  rw [polarPoint, norm_smul_of_nonneg (normalizedRadius_pos p _).le]; simp

omit p in
lemma norm_snd (x a w) : ‖(polarPoint ε P x a w).2‖ = ‖w‖ := P.norm_act x w

lemma polarPoint_injective {w a x a' w' x'} (u : polarPoint ε P x a w = polarPoint ε P x' a' w') :
    a = a' ∧ x = x' ∧ w = w' := by
 have d : a = a' :=
   Real.exp_injective ((div_left_inj' (p.outerRadius_pos.ne')).mp ((norm_fst p x a w).symm.trans
         ((congrArg (fun v : ComplexPlanePair=>‖v.1‖) u).trans (norm_fst p ..))))
 subst a'
 obtain rfl : x = x' :=
   Subtype.ext (show x.val = x'.val from smul_right_injective _ (normalizedRadius_pos p a).ne'
       (congrArg Prod.fst u))
 exact ⟨rfl, rfl, P.injective _ (congrArg Prod.snd u)⟩

lemma exists_polarPoint (x : ComplexPlanePair) (h : x.1 ≠ 0) :
    ∃ z a w, x = polarPoint ε P z a w := by
 obtain ⟨s, a⟩ := P.surjective (Sector.Meridian.Transport.AxisChart.argument x.1) x.2; use Sector.Meridian.Transport.AxisChart.argument x.1, Real.log (outerRadius ε * ‖x.1‖), s; refine Prod.ext ?_ a.symm
 change x.1 = normalizedRadius _ _ • ((Sector.Meridian.Transport.AxisChart.argument x.1) : ℂ); rw [normalizedRadius, Real.exp_log (mul_pos p.outerRadius_pos (norm_pos_iff.mpr h)), Sector.Meridian.Transport.AxisChart.argument_coe _ h, mul_div_cancel_left₀ _ p.outerRadius_pos.ne', smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

end NormalRotation

open NormalRotation
namespace ScaledLayout
variable {J : PairedLayout ε P B r} {κ W : ℝ} (A : ScaledLayout J κ W)
local notation "R"=>outerRadius ε

local notation "L"=>ScaledLayout.pulledMap A
local notation "Θ"=> A.radialScale
local notation "h"=> J.toSmallWidth
local notation "ρ"=> factor ε κ A.innerScale

theorem rescale_polar (x a w) :
    rescale A.radialScale (polarPoint ε P x a w) = P.polarFrame x a (ρ (exp a) • w) := by
 have t : R • (normalizedRadius ε a • x.val) = exp a • x.val:=by rw [smul_smul,mul_comm,normalizedRadius,div_mul_cancel₀ _ (h).outerRadius_pos.ne']
 rw [RadialScale.rescale_apply, NormalRotation.polarPoint]; dsimp only; rw [t, norm_smul_of_nonneg (exp_pos _).le, show ‖(x : ℂ)‖ = 1 from by simp, mul_one]; exact Prod.ext rfl (P.act_smul ..).symm

include A in
lemma scale_pos : 0 < κ := (Θ).inner_pos.trans_le (Θ).inner_le_outer

lemma chart_transition (x a w) (k : innerRadius ε ≤ exp a) :
    A.chart (polarPoint ε P x a w) = P.polarFrame x a (ρ (exp a) • w+ SmallWidth.cutoff ε (exp a) •
        (J.offset.im • Complex.I)) := by
 change J.diffeo (rescale _ _) = _; rw [A.rescale_polar]; apply J.shiftsCollar; exact k

lemma chart_outer (x a w) (k : middleRadius ε ≤ exp a) :
    A.chart (polarPoint ε P x a w) = P.polarFrame x a (κ • w+J.offset.im • Complex.I) := by
 rw [A.chart_transition (k := (h).innerRadius_lt_middle.le.trans k), (h).cutoff_middle k, one_smul,
     (Θ).factor_outer k]

theorem map_on_collar (x a w) (g : exp a ∈ Icc (innerRadius ε) (1+4*ε)) (z : ‖w‖ ≤ W) : let y := polarPoint ε P x a w; y ∈ (L).domain ∧ (L).toFun y = Complex.mk a (ρ (exp a)* w.im+SmallWidth.cutoff ε (exp a)*J.offset.im) := by
 let φ := P.polarFrame x a (ρ (exp a) • w); have p := J.pulledMap_on_collar x a (ρ (exp a) • w) g (by
   rw [norm_smul_of_nonneg ((Θ).factor_pos _).le]; exact (mul_le_mul ((Θ).factor_bounds _).2 z (norm_nonneg _) A.scale_pos.le).trans (A.width_bound.trans (le_mul_of_one_le_left (h).pos.le (by norm_num))))
 -- Notation projection fields.
 have v := A.rescale_polar x a w
 refine ⟨?_, ?_⟩
 · show J.diffeo (rescale A.radialScale (polarPoint ε P x a w)) ∈ B.domain; rw [v]; exact p.1
 show B.toFun (J.diffeo (A.radialScale.rescale (polarPoint ε P x a w))) = _; rw [v]; exact p.2.trans (by simp)
lemma mem_outer_fiber (x a w) (u : middleRadius ε ≤ exp a) (g : exp a ≤ 1+4*ε) (z : ‖w‖ ≤ W)
    (i : Bool) :
    polarPoint ε P x a w ∈ (L).fiber (levelValue J.offset r i) ↔ a = (levelValue J.offset r i).re ∧
      w.im = 0 := by
 let y := levelValue J.offset r i; let s := polarPoint ε P x a w
 have e := A.map_on_collar x a w ⟨(h).innerRadius_lt_middle.le.trans u, g⟩ z; rw [(h).cutoff_middle u, (Θ).factor_outer u, one_mul] at e
 have l : κ ≠ 0 := A.scale_pos.ne'; change s ∈ _ ∧ (L).toFun s = y ↔ _; change _ ∧ (L).toFun s = _ at e
 rw [and_iff_right e.1, e.2]; erw [Complex.ext_iff, im_levelValue]; simp [l, y]

lemma not_mem_transition_fiber (x a w) (u : exp a ∈ Icc (innerRadius ε) (middleRadius ε))
    (z : ‖w‖ ≤ W) (i : Bool) :
    polarPoint ε P x a w ∉ (L).fiber (levelValue J.offset r i) :=
  fun p => (not_lt.mpr u.2) ((J.radii.inCollar i).lt_exp_re.trans_eq
      (congrArg Real.exp (congrArg Complex.re ((show _ = (L).toFun _ from (show (L).toFun _ =
          levelValue J.offset r i from p.2).symm).trans (A.map_on_collar x a w
          ⟨u.1, (h).le_collar_bound (u.2.trans (h).middleRadius_lt_outer.le)⟩ z).2))))

end ScaledLayout

namespace PairedLayout
variable (J : PairedLayout ε P B r)

abbrev level := levelValue J.offset r

def annularPoint (i : Bool) (x : Circle) (t : ℝ) :=
  NormalRotation.polarPoint ε P x (J.level i).re (Complex.ofReal t)

def annulus (i : Bool) := range (uncurry (J.annularPoint i))

def diskPlane (j: DefiningMap.PairIndex J.numPairs):Set ComplexPlanePair:= {x| x.1=DiskCenters.center j}

lemma norm_fst_annulus {x : ComplexPlanePair} {i : Bool} (s : x ∈ J.annulus i) :
    ‖x.1‖ = normalizedRadius ε (J.level i).re := by
  obtain ⟨u, rfl⟩ := s; exact NormalRotation.norm_fst J.toSmallWidth ..

lemma aperture_lt_annulus {x : ComplexPlanePair} {i : Bool} (s : x ∈ J.annulus i) :
    ScaledLayout.aperture ε < ‖x.1‖ := by
 rw [J.norm_fst_annulus s]; exact div_lt_div_of_pos_right (J.toSmallWidth.innerRadius_lt_middle.trans (J.radii.inCollar i).lt_exp_re) J.toSmallWidth.outerRadius_pos

lemma disk_lt_aperture {x : ComplexPlanePair} {i} (s : x ∈ J.diskPlane i) :
    ‖x.1‖ < ScaledLayout.aperture ε := by
 change x.1 = _ at s; rw [s]; apply (lt_div_iff₀ J.toSmallWidth.outerRadius_pos).mpr; rw [mul_comm]; rw [← norm_smul_of_nonneg J.toSmallWidth.outerRadius_pos.le]; exact J.toSmallWidth.norm_center_lt_inner _ _

def levelSurface (i : Bool) := J.annulus i ∪ ⋃ j : Fin J.numPairs, J.diskPlane (j, i)

end PairedLayout
namespace ScaledLayout
variable {J : PairedLayout ε P B r} {κ W : ℝ} (A : ScaledLayout J κ W)
local notation "h"=> J.toSmallWidth

lemma mem_fiber_iff {x : ComplexPlanePair} (p : ‖x.1‖ ≤ 1+ε) (q : ‖x.2‖ ≤ W) (i : Bool) :
    x ∈ A.pulledMap.fiber (J.level i) ↔ x ∈ J.levelSurface i := by
 by_cases l : ‖x.1‖ ≤ aperture ε
 · rw [(A.vertical_at_aperture i x l q).1, PairedLayout.levelSurface, mem_union, or_iff_right (fun u => (J.aperture_lt_annulus (i := i) u).not_ge l), mem_iUnion]; change _ ↔ ∃ j, x.1 = DiskCenters.center (j, i); have e := A.pairedFibers.range_eq i; rw [← mem_sliceFiber.trans (and_iff_right l), ←e]; exact exists_congr (fun j => eq_comm)
 unfold PairedLayout.levelSurface; rw [mem_union, or_iff_left (fun u => l (let ⟨j, p⟩ := mem_iUnion.mp u; (J.disk_lt_aperture p).le))]; obtain ⟨z, a, w, rfl⟩ := NormalRotation.exists_polarPoint (P := P) J.toSmallWidth x (fun t => l (by rw [t, norm_zero]; exact div_nonneg (h).innerRadius_pos.le (h).outerRadius_pos.le))
 rw [NormalRotation.norm_fst h] at p l; rw [NormalRotation.norm_snd] at q
 have y : innerRadius ε < exp a :=
   (div_lt_div_iff_of_pos_right (h).outerRadius_pos).mp (lt_of_not_ge l :
       innerRadius ε / outerRadius ε < exp a/outerRadius ε)
 have o:= (div_le_iff₀ (h).outerRadius_pos).mp p; have p:exp a≤1+4*ε:= by unfold outerRadius at o; nlinarith [(h).le_bound,(h).pos]
 constructor
 · intro e; obtain d|d:= le_total (middleRadius ε) (exp a); swap; exact (A.not_mem_transition_fiber z a w ⟨y.le,d⟩ q i e).elim
   obtain ⟨m, v⟩ := (A.mem_outer_fiber z a w d p q i).mp e; exact ⟨(z, w.re), congrArg₂ (fun a w => polarPoint ε P z a w) m.symm (show (↑w.re : ℂ) = w from Complex.ext rfl v.symm)⟩
 rintro ⟨⟨z', t⟩, m⟩; obtain ⟨e, _, v⟩ := NormalRotation.polarPoint_injective h (m.symm : polarPoint ε P _ _ _ = polarPoint ε P _ _ _); exact (A.mem_outer_fiber z a w (e.symm ▸ (J.radii.inCollar i).lt_exp_re.le) p q i).mpr ⟨e, v ▸ rfl⟩

end ScaledLayout

end

end OAI.Geometry.Skein.TubeSlices

namespace OAI.Geometry.Skein.TubeSlices

open Function Set Filter Manifold.PartialDiffeomorph
open scoped _root_.Topology _root_.Manifold ContDiff Function
open Skein
noncomputable section

open CircleCoordinates CircleCoordinates.Winding CircleCoordinates.ComplexCoordinates Real Metric
open SmallWidth DefiningMap NormalRotation
variable {B : DefiningMap} {ε : ℝ} {P : NormalRotation} {y : ℂ} {d : ℝ} {r : ℝ}
namespace ChartRadius

abbrev ChartCoords := ℝ × ℂ

abbrev normal (p : ChartCoords) := p.2

abbrev time (p : ChartCoords) := p.1

abbrev transverse (p : ChartCoords) := Complex.mk p.1 p.2.im

abbrev transverseSq (p : ChartCoords) := p.1^ (2 : ℕ)+p.2.im^ (2 : ℕ)

lemma norm_transverse_sq (p) : ‖transverse p‖^2 = transverseSq p := by
  rw [←Complex.normSq_eq_norm_sq]; simp [transverse, Complex.normSq_apply, transverseSq, pow_two]

abbrev fiberRadius (ε : ℝ) (y : ℂ):=√(1-normalizedRadius ε y.re ^ (2 : ℕ))

abbrev normalScale (ε d : ℝ) (y : ℂ) (r : ℝ) := r*d/fiberRadius ε y

abbrev offsetPoint (r : ℝ) (y : ℂ) (p : ChartCoords) := y+r • normal p

abbrev normalPoint (r : ℝ) (y : ℂ) (p : ChartCoords) := Complex.mk (r*p.1) (offsetPoint r y p).im

abbrev chartPoint (ε d r : ℝ) (y : ℂ) (P : NormalRotation) (p : ChartCoords) (x : Circle) :
    ComplexPlanePair :=
  polarPoint ε P x (offsetPoint r y p).re ( (fiberRadius ε y / d) • transverse p)

abbrev framePoint (r : ℝ) (y : ℂ) (P : NormalRotation) (p : ChartCoords) (x : Circle) :
    ComplexPlanePair :=
  P.polarFrame x (offsetPoint r y p).re (normalPoint r y p)

variable (h : SmallWidth ε) (c : SmallOffset ε B y) (z : 0 < d)
include h c
lemma radicand_pos : 1-normalizedRadius ε y.re^ (2 : ℕ) > 0 := by
 have u : TubeSlices.InCollar ε B y :=
   ⟨c.norm_lt_radius.le, (c.collar_bounds h).2.1, (c.collar_bounds h).2.2⟩
 have p := u.normalizedRadius_bounds h; nlinarith [p.1, p.2]

lemma fiberRadius_pos : 0 < fiberRadius ε y := sqrt_pos.mpr (radicand_pos h c)

include z

lemma chart_chartPoint (x) (v : middleRadius ε ≤ exp (offsetPoint r y x).re)
    {J : PairedLayout ε P B r} {W : ℝ} (e : J.offset = y)
    (A : ScaledLayout J (normalScale ε d y r) W) (u : Circle) :
    A.chart (chartPoint ε d r y P x u) = framePoint r y P x u := by
 rw [chartPoint, A.chart_outer _ _ _ v]; unfold framePoint; apply congrArg (P.polarFrame u _)
 rw [e, smul_smul, show normalScale ε d y r*(fiberRadius ε y/d) = r from ?_]; apply Complex.ext <;> simp [transverse, offsetPoint, normal]; ring
 unfold normalScale; field_simp [ne_of_gt z, ne_of_gt (fiberRadius_pos h c)]

omit h c z in
def radiusSq (ε d r : ℝ) (y : ℂ) (p : ChartCoords) :=
  normalizedRadius ε (offsetPoint r y p).re ^(2 : ℕ)+ (fiberRadius ε y/d)^2 * transverseSq p

omit c z in
lemma norm_chartPoint_sq (p : ChartCoords) (x : Circle) :
    ‖toFour (chartPoint ε d r y P p x)‖^2 = radiusSq ε d r y p := by
 rw [ComplexCoordinates.norm_toFour_sq, chartPoint, NormalRotation.norm_fst h, NormalRotation.norm_snd, norm_smul, mul_pow, norm_transverse_sq, Real.norm_eq_abs, sq_abs]; rfl

omit h c z in
def InCollar (ε r : ℝ) (y : ℂ) (p : ChartCoords) : Prop :=
  exp (offsetPoint r y p).re ∈ Ioo (middleRadius ε) (outerRadius ε) ∧ ‖normalPoint r y p‖ < 5*ε

omit h c z in
def RadialBounds (ε d r : ℝ) (y : ℂ) (K H C : Set ChartCoords) : Prop :=
  (∀ x ∈ K, ChartRadius.InCollar ε r y x) ∧ (∀ x ∈ H, radiusSq ε d r y x < 1) ∧
    (∀ x ∈ C, 1 < radiusSq ε d r y x)

end ChartRadius

end

end OAI.Geometry.Skein.TubeSlices

namespace OAI.Geometry.Skein.TubeSlices

open Function Set Filter Manifold.PartialDiffeomorph
open scoped _root_.Topology _root_.Manifold ContDiff Function
open Skein
noncomputable section

open CircleCoordinates CircleCoordinates.Winding CircleCoordinates.ComplexCoordinates Real Metric
open SmallWidth DefiningMap NormalRotation
variable {B : DefiningMap} {ε : ℝ} {P : NormalRotation} {y : ℂ} {k : ℝ} {r : ℝ}
namespace NormalRotation

lemma act_real (x : Circle) (u : ℝ) : P.act x ((u : ℂ)) = u • P.rotation x := by
 rw [show (u : ℂ) = u • (1 :
       ℂ) by simp, P.act_smul, act, NormalFraming.Rotation.signedConj_one, mul_one]

lemma norm_rotation (x) : ‖P.rotation x‖ = 1 := NormalFraming.Rotation.norm_phase P.phase _

end NormalRotation

namespace PairedLayout
variable (J : PairedLayout ε P B r)

abbrev annulusRadius (i : Bool) := normalizedRadius ε (J.level i).re

abbrev ratio (i : Bool) := if i then J.radii.pair.lower else J.radii.pair.upper

def halfWidth (i) := J.annulusRadius i * J.ratio i

lemma radius_eq (i : Bool) : Latitude.radius (J.ratio i) = J.annulusRadius i := by
  cases i; exacts [J.radii.outer_eq, J.radii.inner_eq]

lemma annulusRadius_pos (i : Bool) : 0 < J.annulusRadius i :=
  NormalRotation.normalizedRadius_pos J.toSmallWidth _

lemma ratio_pos(i : Bool) : 0 < J.ratio i := by
  cases i; exacts [J.radii.pair.lower_pos.trans J.radii.pair.lower_lt_upper, J.radii.pair.lower_pos]

lemma halfWidth_pos (i) : 0 < J.halfWidth i := mul_pos (J.annulusRadius_pos i) (J.ratio_pos i)

lemma sum_sq_eq_one (i) : J.annulusRadius i^2+J.halfWidth i^2 = 1 := by
  unfold halfWidth; rw [←J.radius_eq, Latitude.radius]; field_simp [ne_of_gt (normalizer_pos (J.ratio i))]; nlinarith [normalizer_sq (J.ratio i)]

lemma annularPoint_apply (i x u) :
    J.annularPoint i x u = (J.annulusRadius i • x.val, u • P.rotation x) :=
  Prod.ext rfl (act_real ..)

lemma norm_annularPoint_sq (i x u) :
    ‖toFour (J.annularPoint i x u)‖^2 = J.annulusRadius i^2+u^2 := by
  rw [ComplexCoordinates.norm_toFour_sq, J.annularPoint_apply]; simp only [norm_smul_of_nonneg (J.annulusRadius_pos i).le, Circle.norm_coe, mul_one, norm_smul, NormalRotation.norm_rotation, Real.norm_eq_abs, sq_abs]

lemma annularPoint_on_sphere (i x u) :
    ‖toFour (J.annularPoint i x u)‖ = 1 ↔ u = J.halfWidth i ∧ 0 < u ∨ u = -J.halfWidth i ∧ u <
      0 := by
 have h := J.sum_sq_eq_one i; have q := J.halfWidth_pos i
 rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, J.norm_annularPoint_sq]; constructor
 · intro t; rcases le_or_gt 0 u with t|t; · left; constructor <;> nlinarith
   right; constructor <;> nlinarith
 rintro (⟨p,u⟩|⟨p,u⟩) <;> rw [p] <;> nlinarith

lemma mem_annulus (x : Circle) (i : Bool) (t) : J.annularPoint i x t ∈ J.annulus i := ⟨(x, t), rfl⟩

end PairedLayout
namespace DiskCenters
variable {n : ℕ}

lemma norm_disk_sq (x : ℂ) (i : PairIndex n) : ‖toFour (center i, x)‖^2 = (3/5 : ℝ)^2+‖x‖^2 := by
  rw [ComplexCoordinates.norm_toFour_sq]; rw [norm_center]

lemma disk_on_sphere (x : ℂ) (i : PairIndex n) : ‖toFour (center i, x)‖ = 1 ↔ ‖x‖ = 4/5 := by
 rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_disk_sq]; constructor <;> intro p <;> nlinarith [norm_nonneg x]

end DiskCenters

def PairedLayout.surface (J : PairedLayout ε P B r) : Set ComplexPlanePair := ⋃ i, J.levelSurface i

structure AnnuliAndDisks (J : PairedLayout ε P B r)
    (s : FramedSubmanifold AmbientSpace AmbientSpace 2) :
    Prop where
 support_eq (x : ComplexPlanePair)(h : ‖toFour x‖ ≤ 1+ ε) : toFour x ∈ s.support ↔ x ∈ J.surface
 isClosed_support : IsClosed s.support

namespace AnnuliAndDisks
variable {J : PairedLayout ε P B r} {s : FramedSubmanifold AmbientSpace AmbientSpace 2}

lemma of_scaledLayout {κ W : ℝ} {A : ScaledLayout J κ W} (j : 2 ≤ W) (k : ∀ x : ComplexPlanePair,
      toFour x ∈ s.support ↔ x ∈ ⋃ i : Bool, A.pulledMap.fiber (J.level i)) :
    AnnuliAndDisks J s := by
 apply AnnuliAndDisks.mk
 · intro x h; rw [k, PairedLayout.surface, mem_iUnion, mem_iUnion]
   have d := ComplexCoordinates.norm_toFour_sq x; have a := norm_nonneg (toFour x); have w := J.toSmallWidth.pos
   apply exists_congr; intro i; apply A.mem_fiber_iff _ _ i <;> nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖, J.toSmallWidth.le_bound]
 let U:=⋃ i : Bool, A.pulledMap.fiber (J.level i)
 have p : IsClosed U :=
   isClosed_iUnion_of_finite (fun i => A.pulledMap.isClosed_fiber (show ‖J.level i‖ ≤
         A.pulledMap.radius from (J.radii.inCollar i).norm_le))
 rw [show s.support = toFour.symm ⁻¹' U from ?_]; exact p.preimage toFour.symm.continuous
 ext x; obtain ⟨y, rfl⟩ := toFour.surjective x; rw [k, mem_preimage, toFour.symm_apply_apply]

variable (p : AnnuliAndDisks J s)
include p
lemma mem_annulus_or_disk (x : ComplexPlanePair) (h : ‖toFour x‖ ≤ 1+ε) :
    toFour x ∈ s.support ↔ (∃ i : Bool, x ∈ J.annulus i) ∨ ∃ j, x ∈ J.diskPlane j := by
 rw [p.support_eq _ h, PairedLayout.surface]; simp only [PairedLayout.levelSurface, mem_iUnion, mem_union, exists_or, Prod.exists]; exact or_congr Iff.rfl exists_comm

end AnnuliAndDisks

end

end OAI.Geometry.Skein.TubeSlices

namespace OAI.Geometry.Skein.TubeSlices

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function
open Skein SeparatingCut SeparatingCut.Straightening SeparatingCut.Straightening.TimeSpace
  SeparatingCut.FrameField
noncomputable section

open CircleCoordinates CircleCoordinates.Winding CircleCoordinates.ComplexCoordinates Real Metric
open SmallWidth DefiningMap NormalRotation
variable {B : DefiningMap} {ε : ℝ} {P : NormalRotation} {y : ℂ} {k : ℝ} {r : ℝ}

namespace RadialTransversality
open RadialCoordinates
variable {s : FramedSubmanifold AmbientSpace AmbientSpace 2}

abbrev squaredNorm (x : AmbientSpace) : ℝ := ‖x‖^2

lemma contDiff_squaredNorm : ContDiff ℝ ∞ squaredNorm := contDiff_norm_sq ℝ

lemma frame_derivative_zero {x : ℝ→AmbientSpace} {t : ℝ} {v : AmbientSpace} (u : HasDerivAt x v t)
    (q : ∀ᶠ a in 𝓝 t, x a ∈ s.support) :
    s.frame (x t) v = 0 := by
 let a := x t
 obtain ⟨f, m, w⟩ := s.exists_flattening_chart a q.self_of_nhds; rw [(w a m).2 q.self_of_nhds]; unfold tangent; rw [mfderiv_eq_fderiv]
 have j :=
   (Skein.normalProjection 2).hasFDerivAt.comp_hasDerivAt t
     (((f.contMDiffAt m).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t u)
 have h : HasDerivAt ((Skein.normalProjection 2) ∘ (f ∘ x)) 0 t :=
   (hasDerivAt_const t (0 : Euclidean 2)).congr_of_eventuallyEq (by
   filter_upwards [u.continuousAt.eventually (f.open_source.eventually_mem m), q] with y p q using (w _ p).1.mpr q)
 exact j.unique h

lemma radial_chain_rule {E V : Type} [NormedAddCommGroup E][NormedSpace ℝ E][TopologicalSpace
      V][ChartedSpace E V]
    (c : Manifold.SmoothPartialEquiv E AmbientSpace V AmbientSpace)(φ : V→ℝ)
      (k : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ)(z : V)(v : z ∈ c.source)(p : φ z = 0)
    (m : ∀ x : V, squaredNorm (c x) = Real.exp (φ x)^2)(a : E) : fderiv ℝ squaredNorm (c z)
      (c.tangent z a) = 2 * (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ z a) := by
 let L(t : ℝ) := Real.exp t^2
 have h : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (squaredNorm ∘ c) z= mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (L ∘ φ) z:= by rw [show squaredNorm ∘ c = L ∘ φ from funext m]
 have g : HasDerivAt L (2 : ℝ) (φ z) :=
   p ▸ ((hasDerivAt_exp (0 : ℝ)).pow (n := 2) |>.congr_deriv (by simp))
 rw [mfderiv_comp z (contDiff_squaredNorm.contMDiff.mdifferentiable (by simp) _)
     (c.mdifferentiableAt (by simp) v), mfderiv_comp z g.differentiableAt.mdifferentiableAt
     (k.mdifferentiable (by simp) z), mfderiv_eq_fderiv, mfderiv_eq_fderiv,
     g.hasFDerivAt.fderiv] at h
 exact (DFunLike.congr_fun h a).trans (mul_comm (_ : ℝ) (2 : ℝ))

lemma radial_zero (z : ThreeSphere) : radial (0, z) = z.val := by simp

abbrev radialPullback (s : FramedSubmanifold AmbientSpace AmbientSpace 2) :=
  s.pushforward radial.symm

lemma mem_radialPullback (z : SphereCylinder) :
    z ∈ (radialPullback s).support ↔ radial z ∈ s.support :=
  s.mem_pushforward _ (show z ∈ radial.source from trivial)

lemma mem_radialPullback_zero (z : ThreeSphere) :
    ((0, z) : SphereCylinder) ∈ (radialPullback s).support ↔ z.val ∈ s.support := by
  rw [mem_radialPullback, radial_zero]

private lemma radial_derivative {z : SphereCylinder} (h : z.1 = 0) (x : CylinderModel) :
    fderiv ℝ squaredNorm (radial z) (radial.tangent z x) = 2 *
      (show ℝ from mfderiv 𝓘(ℝ, CylinderModel) 𝓘(ℝ, ℝ) (Prod.fst : SphereCylinder→ℝ) z x) :=
  radial_chain_rule radial _ sm_fst _ trivial h (fun p => show squaredNorm
      (exp p.1 • (p.2 : AmbientSpace)) =
      _ from by unfold squaredNorm; rw [norm_smul_of_nonneg (Real.exp_pos _).le, show ‖(p.2 : AmbientSpace)‖ = 1 from by simp, mul_one])
    _

theorem transverse_of_radialDerivative {z : ThreeSphere} {a : AmbientSpace}
    (p : fderiv ℝ squaredNorm z.val a ≠ 0) (w : s.frame z.val a = 0) :
    Straightening.TransverseAt (radialPullback s) Prod.fst (0, z) := by
 obtain ⟨u, rfl⟩ := (radial.tangentIso (x := (0, z)) trivial).surjective a
 use u; constructor
 · unfold radialPullback; rw [s.pushforward_frame radial.symm (y := (0, z)) trivial, ContinuousLinearMap.comp_apply]; erw [radial_zero]; exact w
 intro t; exact p ((show fderiv ℝ squaredNorm z.val (radial.tangent (0, z) u) = 0 from by rw [← radial_zero z, radial_derivative (z := (0, z)) rfl, t]; exact mul_zero (2 : ℝ)))

end RadialTransversality
namespace PairedLayout
variable (J : PairedLayout ε P B r)

abbrev ruling (i : Bool) (x : Circle) := toFour ∘ J.annularPoint i x

def rulingDir (P : NormalRotation) (x : Circle) := toFour ((0 : ℂ), P.rotation x)

lemma hasDerivAt_ruling (t : ℝ) (x : Circle) (i : Bool) :
    HasDerivAt (J.ruling i x) (rulingDir P x) t := by
 unfold ruling; rw [show J.annularPoint i x = fun t => (J.annulusRadius i • x.val, t • P.rotation x) from funext fun t => J.annularPoint_apply ..]
 exact toFour.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t (J.annulusRadius i • x.val)).prodMk
     ((hasDerivAt_id' t).smul_const (P.rotation x) |>.congr_deriv (one_smul _ _)))

lemma radialDeriv_ruling (t : ℝ) (x : Circle) (i : Bool) :
    fderiv ℝ RadialTransversality.squaredNorm (J.ruling i x t) (rulingDir P x) = 2*t := by
 have e := (RadialTransversality.contDiff_squaredNorm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (J.hasDerivAt_ruling t x i); rw [show RadialTransversality.squaredNorm ∘ J.ruling i x = fun t => J.annulusRadius i^2+t^2 from funext fun _ => J.norm_annularPoint_sq ..] at e
 exact e.unique (((hasDerivAt_const t (J.annulusRadius i^2)).add
       ((hasDerivAt_id' t).pow 2)).congr_deriv (by simp))

end PairedLayout
namespace AnnuliAndDisks
open RadialTransversality
variable {J : PairedLayout ε P B r} {s : FramedSubmanifold AmbientSpace AmbientSpace 2}
  (p : AnnuliAndDisks J s) {z : ThreeSphere}
include p
lemma transverse_annulus {i t x} (h : z.val = J.ruling i x t) :
    Straightening.TransverseAt (radialPullback s) Prod.fst (0, z) := by
 have l := (J.annularPoint_on_sphere i x t).1 (by rw [show toFour (J.annularPoint i x t) = z.val from h.symm]; simp)
 apply transverse_of_radialDerivative (a := PairedLayout.rulingDir P x)
 · rw [h, J.radialDeriv_ruling]; exact mul_ne_zero two_ne_zero (l.elim (fun l => l.2.ne') (fun r => r.2.ne))
 rw [h]; apply frame_derivative_zero (J.hasDerivAt_ruling t x i)
 filter_upwards [ (J.hasDerivAt_ruling t x i).continuousAt.norm.eventually (gt_mem_nhds (show ‖J.ruling i x t‖ < 1+ε from by rw [←h]; simp [J.toSmallWidth.pos]))] with t v using (p.mem_annulus_or_disk _ (le_of_lt v)).2 (Or.inl ⟨i, J.mem_annulus x i t⟩)

private lemma transverse_disk {i : DefiningMap.PairIndex J.numPairs} {t : ℂ}
    (h : z.val = toFour (DiskCenters.center i, t)) :
    Straightening.TransverseAt (radialPullback s) Prod.fst (0, z) := by
 have l : ‖t‖ = 4/5 := (DiskCenters.disk_on_sphere t i).1 (by rw [←h]; simp)
 let X (x:ℝ):= toFour (DiskCenters.center i,x • t); let L:=toFour (0,t); have q:X 1=z.val:=by unfold X; rw [one_smul,h]
 have e : HasDerivAt X L (1 : ℝ) :=
   toFour.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const _ (DiskCenters.center i)).prodMk
       ((hasDerivAt_id' (1 : ℝ)).smul_const t |>.congr_deriv (one_smul _ _)))
 apply transverse_of_radialDerivative (a := L)
 · have a := (RadialTransversality.contDiff_squaredNorm.differentiable (by simp) _ |>.hasFDerivAt).comp_hasDerivAt 1 e; rw [q, show RadialTransversality.squaredNorm ∘ X = fun s : ℝ => (3/5 : ℝ)^2 + s^2*(4/5 : ℝ)^2 from ?_] at a
   · intro h; rw [h] at a; have i := a.unique ((hasDerivAt_const (1 : ℝ) ((3/5 : ℝ)^2)).add (((hasDerivAt_id' 1).pow 2).mul_const ((4/5 : ℝ)^2))); norm_num at i
   exact funext fun x => (DiskCenters.norm_disk_sq _ i).trans
     (by rw [norm_smul, Real.norm_eq_abs, l, mul_pow, sq_abs])
 rw [←q]; apply frame_derivative_zero e
 filter_upwards [ e.continuousAt.norm.eventually (gt_mem_nhds (show ‖X 1‖ < 1+ε from by rw [q]; simp [J.toSmallWidth.pos]))] with x v using (p.mem_annulus_or_disk _ (le_of_lt v)).2 (Or.inr ⟨i, rfl⟩)

lemma transverse_sphere : Straightening.RegularSlice (radialPullback s) 0 := by
 refine ⟨fun z h => ?_, fun z h => ?_⟩
 · let y := toFour.symm z.val; have e : z.val = toFour y := (toFour.apply_symm_apply _).symm
   have v : toFour y ∈ s.support := (e ▸ mem_radialPullback_zero _|>.1 h)
   rcases (p.mem_annulus_or_disk y (show _ from by rw [←e]; simp [J.toSmallWidth.pos.le])).1 v with ⟨i,a,t⟩|⟨j,q⟩
   · exact p.transverse_annulus (e.trans (congrArg toFour t.symm))
   exact p.transverse_disk (e.trans (congrArg toFour (show y = (DiskCenters.center j,
           y.2) from Prod.ext q rfl)))
 have u := p.isClosed_support.isOpen_compl.eventually_mem (mt (@mem_radialPullback s (0, z)).2 h)
 exact ((RadialCoordinates.radial.continuousAt (show ((0, z) : SphereCylinder) ∈
         _ from trivial)).eventually u).mono fun _ k u => k ((mem_radialPullback _).1 u)

abbrev boundaryLink : FramedLink := ⟨p.transverse_sphere.strand, p.transverse_sphere.closed⟩

end AnnuliAndDisks

end

end OAI.Geometry.Skein.TubeSlices
