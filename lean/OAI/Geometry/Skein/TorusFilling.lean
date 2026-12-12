import OAI.Geometry.Skein.SectorModel

/-!
Disjoint framed tori realize pairs of parallel disk germs with prescribed conormals of opposite
signs.
-/

namespace OAI.Geometry.Skein.SectorModel.TorusFilling

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open Skein SeparatingCut EulerShift
noncomputable section

open NormalFraming Real Complex Metric Reframing OAI.Topology.AlexanderSpanier TubeSlices
  CircleCoordinates.ComplexCoordinates TubePlacement Tangle
open ContinuousLinearMap (prod comp_apply coe_id' coe_prod)

abbrev Torus := Circle×Circle

abbrev zeroSet (p : ComplexPlanePair→ℂ) : Set ComplexPlanePair := p ⁻¹' {0}

structure RegularTorus (p : ComplexPlanePair→ℂ) : Prop where
   smooth : ContDiff ℝ ∞ p
   regular x : p x = 0→Surjective (fderiv ℝ p x)
   torusEmbedding : ∃ f : TorusFilling.Torus→ComplexPlanePair, IsEmbedding f ∧ range f = zeroSet p

structure PairedTorus (p : ComplexPlanePair→ℂ) (x : Bool→ℂ) : Prop extends RegularTorus p where
    distinct : x true ≠ x false
    oppositeSigns : (fderiv ℝ (fun z => p (z, 0)) (x true)).det * (fderiv ℝ (fun z => p (z, 0)) (x false)).det < 0
    zeros_in_slab (v : ComplexPlanePair) : ‖v.2‖ ≤ 2 → (p v = 0 ↔ ∃ i, v.1 = x i)
    locally_constant_snd (v : ComplexPlanePair) : ‖v.2‖ ≤ 2→ p v = 0→ p=ᶠ[𝓝 v] (fun z => p (z.1, 0))

namespace RegularTorus
variable {p : ComplexPlanePair→ℂ} (v : RegularTorus p)
include v
lemma pullback (D : ComplexPlanePair≃ₘ[ℝ]ComplexPlanePair) : RegularTorus (p ∘ D) := by
 obtain ⟨f, u, r⟩ := v.torusEmbedding
 refine ⟨v.smooth.comp D.contMDiff.contDiff, fun x a => ?_, D.symm ∘ f,
     D.symm.toHomeomorph.isEmbedding.comp u, ?_⟩
 · rw [fderiv_comp _ (v.smooth.differentiable (by simp) _)
       (OrientationPreserving.differentiable D _)]
   apply (v.regular (D x) a).comp
   let q := tangentIso D.toPartialDiffeomorph (x := x) (mem_univ _); change Surjective (fderiv ℝ D x); rw [← mfderiv_eq_fderiv]; exact q.surjective
 rw [range_comp, r]; ext x; constructor; · rintro ⟨y, u, h⟩; rw [← h]; change p (D (D.symm y)) = (0 : ℂ); rw [D.apply_symm_apply]; exact u
 intro h; exact ⟨D x, h, D.symm_apply_apply x⟩

end RegularTorus

private abbrev complexCoords := Complex.equivRealProdCLM.symm
-- Plane radius polynomial.
private def circleFunction(z : ℂ) : ℝ := z.re*z.re + z.im*z.im-1

private def torusFunction : ComplexPlanePair→ℂ :=
  fun p => TorusFilling.complexCoords (circleFunction p.1, circleFunction p.2)

private lemma circleFunction_eq_zero(z : ℂ) : circleFunction z = 0 ↔ z ∈ sphere (0 : ℂ) 1 := by
 rw [Metric.mem_sphere, dist_zero_right, norm_def]; unfold circleFunction; rw [normSq_apply]; constructor
 · intro v; rw [sub_eq_zero.mp v, Real.sqrt_one]
 intro v; nlinarith [Real.sq_sqrt (show 0 ≤ z.re*z.re+z.im*z.im from Complex.normSq_nonneg z)]

private lemma torusFunction_eq_zero (z : ComplexPlanePair) :
    torusFunction z = 0 ↔ z ∈ sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 := by
  rw [torusFunction, map_eq_zero_iff _ TorusFilling.complexCoords.injective, Prod.ext_iff]; exact and_congr (circleFunction_eq_zero z.1) (circleFunction_eq_zero z.2)

private def torusInclusion (p : TorusFilling.Torus) : ComplexPlanePair := (p.1.val, p.2.val)

private lemma hasFDerivAt_circleFunction (z : ℂ) :
    HasFDerivAt circleFunction (z.re • reCLM + z.re • reCLM + (z.im • imCLM+ z.im • imCLM)) z :=
  ((reCLM.hasFDerivAt.mul reCLM.hasFDerivAt).add
      (imCLM.hasFDerivAt.mul imCLM.hasFDerivAt)).sub_const 1

private abbrev DefiningMap := TubeSlices.DefiningMap

private lemma surjective_fderiv_circleFunction(z : ℂ) (u : circleFunction z = 0) :
    Surjective (fderiv ℝ circleFunction z) := by
 rw [(hasFDerivAt_circleFunction ..).fderiv]; intro t; refine ⟨(t/2) • z, ?_⟩
 unfold circleFunction at u; simp; nlinarith [mul_eq_zero_of_left u t]

private lemma regularTorus : RegularTorus torusFunction := by
 let h : ContDiff ℝ ∞ circleFunction :=
   ((reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)).sub contDiff_const
 refine ⟨TorusFilling.complexCoords.contDiff.comp ((h.comp contDiff_fst).prodMk
       (h.comp contDiff_snd)), fun x p => ?_, torusInclusion,
     (show Continuous torusInclusion from continuous_subtype_val.prodMap
       continuous_subtype_val).isClosedEmbedding (show Injective torusInclusion from fun x y
       h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
       (Subtype.ext (congrArg Prod.snd h))) |>.isEmbedding, ?_⟩
 · let a := x.1; let b := x.2; let f := fderiv ℝ circleFunction a; let g := fderiv ℝ circleFunction b; have m : HasFDerivAt torusFunction (TorusFilling.complexCoords.toContinuousLinearMap.comp (f.prodMap g)) x := TorusFilling.complexCoords.hasFDerivAt.comp x (((h.differentiable (by simp) _).hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt).prodMk ((h.differentiable (by simp) _).hasFDerivAt.comp x (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt))
   rw [m.fderiv]; exact TorusFilling.complexCoords.surjective.comp ((surjective_fderiv_circleFunction _ ((circleFunction_eq_zero _).mpr ((torusFunction_eq_zero x).mp p).1)).prodMap ((surjective_fderiv_circleFunction _ ((circleFunction_eq_zero _).mpr ((torusFunction_eq_zero x).mp p).2))))
 ext x; constructor; · rintro ⟨y, rfl⟩; exact (torusFunction_eq_zero (torusInclusion y)).mpr ⟨y.1.prop, y.2.prop⟩
 intro h; obtain ⟨s, v⟩ := (torusFunction_eq_zero x).mp h; exact ⟨(⟨_, s⟩, (⟨_, v⟩ : Circle)), rfl⟩

private def shear : ComplexPlanePair ≃ₘ[ℝ]ComplexPlanePair where
  toFun x := (TorusFilling.complexCoords (x.1.re, x.2.re), TorusFilling.complexCoords (x.1.im, x.2.im+(1-x.1.re)))
  invFun x := (TorusFilling.complexCoords (x.1.re, x.2.re), TorusFilling.complexCoords (x.1.im, x.2.im-(1-x.1.re)))
  left_inv x:=by simp [TorusFilling.complexCoords]; rfl
  right_inv x:=by simp [TorusFilling.complexCoords]; rfl
  contMDiff_toFun := by
    apply ContDiff.contMDiff; change ContDiff ℝ ∞ (fun x : ComplexPlanePair => (TorusFilling.complexCoords (reCLM x.1, reCLM x.2), TorusFilling.complexCoords (imCLM x.1, imCLM x.2 + (1-reCLM x.1)))); fun_prop
  contMDiff_invFun := by
    apply ContDiff.contMDiff; change ContDiff ℝ ∞ (fun x : ComplexPlanePair => (TorusFilling.complexCoords (reCLM x.1, reCLM x.2), TorusFilling.complexCoords (imCLM x.1, imCLM x.2 - (1-reCLM x.1)))); fun_prop

private def shearedFunction : ComplexPlanePair→ℂ := torusFunction ∘ shear

private lemma regularTorus_sheared : RegularTorus shearedFunction := regularTorus.pullback shear

private def intersection(x : Bool) : ℂ := Complex.mk 1 (orientationSign x)

private lemma intersection_ne : intersection true ≠ intersection false := by
  norm_num [intersection, orientationSign]

private def centralSlice (x : ℂ) := shearedFunction (x, (0 : ℂ))

private lemma centralSlice_apply (x : ℂ) :
    centralSlice x = TorusFilling.complexCoords (x.re*x.re-1, x.im*x.im+(1-x.re)*(1-x.re)-1) := by
  apply congrArg TorusFilling.complexCoords; change (x.re*x.re+0*0-1, x.im*x.im+(0+(1-x.re))*(0+(1-x.re))-1) = _; simp

private lemma centralSlice_eq_zero (x : ℂ) : centralSlice x = 0 ↔ ∃ i, x = intersection i := by
 rw [centralSlice_apply, map_eq_zero_iff TorusFilling.complexCoords TorusFilling.complexCoords.injective]; constructor
 · intro h; obtain ⟨g, t⟩ := Prod.ext_iff.mp h; change (_*_+_-(_ : ℝ)) = 0 at t; change (_*_-(_ : ℝ)) = 0 at g
   have s:x.re=1:=by nlinarith
   rw [s] at t; obtain a|a:x.im=1 ∨ x.im= -1:=by apply or_iff_not_imp_right.mpr; intro v; rcases lt_or_gt_of_ne v with v|v <;> nlinarith
   exacts [⟨true, Complex.ext s a⟩, ⟨false, Complex.ext s a⟩]
 rintro ⟨i, rfl⟩; cases i <;> ext <;> norm_num [intersection, orientationSign]

private lemma fderiv_centralSlice_pos :
    fderiv ℝ centralSlice (intersection true) = (2 : ℝ) • ContinuousLinearMap.id ℝ ℂ := by
 let f : ℂ→L[ℝ]ℝ := reCLM; let g : ℂ→L[ℝ]ℝ := imCLM; let x := intersection true
 have u :
     centralSlice = (TorusFilling.complexCoords ∘ (fun x : ℂ => (f x*f x-1,
             g x*g x+(1-f x)*(1-f x)-1))) :=
   funext centralSlice_apply

 have w := (hasFDerivAt_const (𝕜 := ℝ) (c := (1 : ℝ)) x).sub f.hasFDerivAt
 let k :=
   (TorusFilling.complexCoords.hasFDerivAt.comp x
       (((f.hasFDerivAt.mul f.hasFDerivAt).sub_const 1).prodMk
         (((g.hasFDerivAt.mul g.hasFDerivAt).add (w.mul w)).sub_const 1))).fderiv
 rw [u]; erw [k]
 apply ContinuousLinearMap.ext; intro y; apply Complex.ext <;> simp [f, g, TorusFilling.complexCoords, x, intersection, orientationSign] <;> ring

private lemma det_mul_neg :
    (fderiv ℝ centralSlice (intersection true)).det*(fderiv ℝ centralSlice
        (intersection false)).det < 0 := by
 let p : ℂ≃L[ℝ]ℂ := conjCLE; have t : centralSlice ∘ p = centralSlice := funext (fun x => by change centralSlice (p x) = _; rw [centralSlice_apply, centralSlice_apply]; apply congrArg TorusFilling.complexCoords; simp [p])
 have e : p (intersection false)=intersection true:= by apply Complex.ext <;> simp [intersection,orientationSign,p]
 let m := intersection false; let M := intersection true; rw [show fderiv ℝ centralSlice m = (fderiv ℝ centralSlice M).comp p.toContinuousLinearMap from ?_]; swap
 · nth_rw 1 [← t]; have v : DifferentiableAt ℝ centralSlice (p m) := ((regularTorus_sheared.smooth.comp (contDiff_id.prodMk contDiff_const) : ContDiff ℝ ∞ centralSlice).differentiable (by simp) (p m)); rw [fderiv_comp m v p.differentiableAt, e]; rw [p.fderiv];
 rw [det_comp, show p.toContinuousLinearMap.det = -1 from Complex.det_conjLIE, fderiv_centralSlice_pos]; nlinarith [TubeSlices.RadialScale.det_smul_id_pos 2 (by norm_num)]

private lemma norm_fst_lt {x} (h : shearedFunction x = 0) : ‖x.1‖ < 2 := by
 let a := (shear x).1; let b := (shear x).2; obtain ⟨s, v⟩ : circleFunction a = 0 ∧ circleFunction b = 0 := Prod.ext_iff.mp ((map_eq_zero_iff TorusFilling.complexCoords TorusFilling.complexCoords.injective).mp h)
 unfold circleFunction at s v; change x.1.re* _+_ -1 = 0 at s; change x.1.im*_ +_ -1 = 0 at v
 change x.1.re*x.1.re+a.im*a.im-1 = 0 at s; change x.1.im*x.1.im+b.im*b.im-1 = 0 at v
 have u := Complex.normSq_eq_norm_sq x.1; rw [Complex.normSq_apply] at u; nlinarith [sq_nonneg a.im, sq_nonneg b.im]

private def shearedMap : TorusFilling.DefiningMap where
  domain := univ
  toFun := shearedFunction
  isOpen_domain := isOpen_univ
  smoothAt _ _ := regularTorus_sheared.smooth.contDiffAt
  radius := 1
  radius_pos:=by norm_num
  isClosed_tube:=by simpa only [univ_inter] using isClosed_closedBall.preimage regularTorus_sheared.smooth.continuous

private lemma mem_centralFiber (x) (p : ‖x‖ ≤ (2 : ℝ)) :
    x ∈ shearedMap.sliceFiber 2 0 ↔ ∃ i, x = intersection i := by
 rw [DefiningMap.mem_sliceFiber, and_iff_right p]; change ( _ ∧ centralSlice x = 0) ↔ _; rw [and_iff_right (show (x, (0 : ℂ)) ∈ shearedMap.domain from trivial), centralSlice_eq_zero]

private lemma centralFiber_subset : shearedMap.sliceFiber 2 0 ⊆ ball 0 2 :=
  fun x m => mem_ball_zero_iff.mpr (norm_fst_lt (x := (x, 0)) m.2)

private lemma regular_centralFiber : shearedMap.RegularSlice 0 2 := by
  intro x t; obtain ⟨i, rfl⟩ := (mem_centralFiber x (DefiningMap.mem_sliceFiber.mp t).1).1 t; intro t; change (fderiv ℝ centralSlice _).det = 0 at t; have s := det_mul_neg; cases i <;> rw [t] at s <;> simp_all

private lemma norm_intersection_lt (i) : ‖intersection i‖ < 2 :=
  norm_fst_lt (x := (intersection i, 0)) ((centralSlice_eq_zero _).mpr ⟨i, rfl⟩)

structure BoundedTorus (p : ComplexPlanePair→ℂ) (x : Bool→ℂ) : Prop extends PairedTorus p x where
  norm_fst_lt {y} : p y = 0 → ‖y.1‖ < 2

open TubeSlices.DefiningMap

lemma exists_boundedTorus : ∃ p x, BoundedTorus p x := by
 obtain ⟨f, d, u, w, s⟩ :=
   DefiningMap.exists_straightening regular_centralFiber
     (by simp [shearedMap] : ‖(0 : ℂ)‖ ≤ shearedMap.radius) centralFiber_subset (by norm_num)
 let T := shearedMap.pullback f; have a : T.toFun ∘ (fun x : ℂ => (x, (0 : ℂ))) = centralSlice := funext fun _ => congrArg shearedFunction (w _)
 have h' : T.domain = univ := preimage_univ
 have k {x:ComplexPlanePair} : T.toFun x=0 ↔ x∈T.fiber 0:= by refine (and_iff_right (show x∈T.domain from h'.symm ▸ mem_univ x)).symm
 have m x (e:T.toFun x=0) : ‖x.1‖< 2:= by by_contra! p; change shearedFunction (f x)=0 at e; rw [u _ p] at e; exact p.not_gt (norm_fst_lt e)
 have hue x (h : x ∈ T.sliceFiber 2 0) : LocallyVertical T x :=
   (s x (show x ∈ shearedMap.sliceFiber 2 0 from (mem_centralFiber x
           (DefiningMap.mem_sliceFiber.mp h).1).mpr ((centralSlice_eq_zero _).mp
           ((congrFun a _).symm.trans (show T.toFun (x, 0) = 0 from h.2))))).mono
     (fun y u => u.trans (congrFun a _).symm)
 obtain ⟨t, v, b⟩ := LocallyVertical.exists_vertical_width hue (by change ‖(0 : ℂ)‖ ≤ 1; simp : _)
 let g:ℝ:= t/4; have z':0<g:= by unfold g; positivity
 let h : ComplexPlanePair ≃L[ℝ] ComplexPlanePair :=
   (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (TubeSlices.RadialScale.scaling z')
 have l x : h x = (x.1, g • x.2) := rfl
 have i (x:ℂ) : h (x,0)=(x,0):=by simp [l];
 let Q : ComplexPlanePair→ℂ := T.toFun ∘ h
 have e : ∀ x, ‖x.2‖ ≤ (2:ℝ)→ ‖(h x).2‖< t:= fun x m=> by rw [l]; change ‖g • _‖<t; rw [norm_smul_of_nonneg z'.le]; calc
      _ ≤ g*2 := mul_le_mul_of_nonneg_left m z'.le
      _< t:=by unfold g; linarith
 have cost : (fun z:ℂ => Q (z,0))= centralSlice := by ext x:1; dsimp [Q,comp_apply]; try rw [i]; exact congrFun a _
 have height (x : ComplexPlanePair) (p : Q x = 0) : ‖x.1‖ < 2 := m (h x) p
 use Q, intersection
 refine ⟨⟨(regularTorus_sheared.pullback f).pullback h.toDiffeomorph, intersection_ne, ?_,
       fun x p => ?_, fun x l c => ?_⟩, fun {q} e' => height _ e'⟩
 · rw [cost]; exact det_mul_neg
 · refine ⟨fun v => (centralSlice_eq_zero _).mp ?_, fun v => ?_⟩
   · refine (congrFun a _).symm.trans (k.mpr ((b (h x) (height x v).le (e x p)).1.mp (k.mp v)))
   have i0 : ‖x.1‖<2:= by obtain ⟨i,h⟩:=v; rw [h]; exact norm_intersection_lt i
   exact k.mpr ((b (h x) i0.le (e x p)).1.mpr (k.mp ((congrFun a _).trans
           ((centralSlice_eq_zero _).mpr v))))
 have H := b (h x) (height x c).le (e x l)
 have v : T.toFun=ᶠ[𝓝 (h x)] T.slice ∘ Prod.fst := H.2 (H.1.mp (k.mp c)); exact ((v.comp_tendsto h.continuous.continuousAt).trans (Eventually.of_forall (fun z => (congrFun a _).trans (congrFun cost _).symm)))

end

end OAI.Geometry.Skein.SectorModel.TorusFilling

namespace OAI.Geometry.Skein.SectorModel.TorusFilling

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open Skein SeparatingCut EulerShift
noncomputable section

open Real Complex Metric Reframing OAI.Topology.AlexanderSpanier TubeSlices
  CircleCoordinates.ComplexCoordinates TubePlacement Tangle

abbrev Port := EmbeddedBall (Manifold.ChartOrientation.standard AmbientSpace)

private lemma orientationPreserving_symm {f : ℂ≃ₘ[ℝ]ℂ} (p : OrientationPreserving f) :
    OrientationPreserving f.symm := fun x => by
 let Z : Manifold.ChartOrientation ℂ ℂ := Manifold.ChartOrientation.standard ℂ; obtain q := Z.preservesOrientation_symm p.posOn; rw [←mfderiv_eq_fderiv]; exact (Manifold.ChartOrientation.chart_preservesOrientation_iff ..).mp q x (mem_univ _)

variable {T : ComplexPlanePair→ℂ} {x : Bool→ℂ}
namespace PairedTorus
variable (p : PairedTorus T x)
local notation "X(" b ")"=> fderiv ℝ (fun u=> T (u,0)) (x b)
include p
lemma det_ne_zero (i) : (fderiv ℝ (fun z => T (z, 0)) (x i)).det ≠ 0 := by
  intro h; have a := p.oppositeSigns; cases i<;> rw [h] at a <;> simp_all

lemma zero_at_intersection (i : Bool) : T (x i, 0) = (0 : ℂ) :=
  (p.zeros_in_slab (x i, 0) (by simp)).2 ⟨i, rfl⟩

lemma pushforward (f : ℂ≃ₘ[ℝ]ℂ) (r : OrientationPreserving f) :
    PairedTorus (T ∘ (DiskMotion.liftFirst f).symm) (f ∘ x) := by
 let A := T ∘ (DiskMotion.liftFirst f).symm; change PairedTorus A _
 let J : ℂ→ℂ := fun x => T (x, 0); let g := DiskMotion.liftFirst f
 refine ⟨p.toRegularTorus.pullback (DiskMotion.liftFirst f).symm,
     (fun a => p.distinct (f.injective a)), ?_, fun ι0 l => ?_, fun v e u => ?_⟩
 · have v (b : Bool) :
       fderiv ℝ (fun z => A (z, 0)) (f (x b)) = (fderiv ℝ J (x b)).comp
         (fderiv ℝ f.symm (f (x b))) := by
       let a := f (x b); change fderiv ℝ (J ∘ f.symm) a = _; rw [fderiv_comp _ (show DifferentiableAt ℝ J (f.symm a) from ((p.smooth.comp (contDiff_id.prodMk contDiff_const) : ContDiff ℝ ∞ J).differentiable (by simp)) _) (OrientationPreserving.differentiable f.symm _), f.symm_apply_apply]
   rw [Function.comp_apply, Function.comp_apply, v, v, det_comp, det_comp]; change ((X(true)).det* _) * ((X(false)).det *_) < 0
   nlinarith only [p.oppositeSigns, mul_neg_of_neg_of_pos p.oppositeSigns (mul_pos (orientationPreserving_symm r (f (x true))) (orientationPreserving_symm r (f (x false))))]
 · let z' := ι0
   refine (p.zeros_in_slab (g.symm z') l).trans (exists_congr fun i => ?_); change f.symm z'.1 = x i ↔ _; constructor
   · intro m; rw [Function.comp_apply, ← m, f.apply_symm_apply]
   exact fun m => m.symm ▸ f.symm_apply_apply _
 let v' := p.locally_constant_snd (g.symm v) e u
 exact v'.comp_tendsto g.symm.continuous.continuousAt

end PairedTorus

namespace BoundedTorus
variable (p : BoundedTorus T x)

def stretch (t : ℝ) (v : 0 < t) :=
  (RadialScale.scaling (by norm_num : 0 < (2 : ℝ))).prodCongr (RadialScale.scaling (inv_pos.mpr v))

def ellipsoid (t : ℝ) (v : 0 < t) : Port where
 chart := (OrientationPreserving.conjugate (stretch t v).toDiffeomorph toFour).toPartialDiffeomorph
 disk_subset_source := subset_univ _
 preserves_orientation := ((OrientationPreserving.conj (p := toFour) (f := (stretch t v).toDiffeomorph) (by
       intro x; change 0 < (fderiv ℝ (stretch t v) x).det; rw [(stretch t v).fderiv]; change 0 < LinearMap.det (LinearMap.prodMap ((2 : ℝ) • (LinearMap.id : ℂ→ₗ[ℝ]ℂ)) (t⁻¹ • (LinearMap.id : ℂ→ₗ[ℝ]ℂ))); rw [LinearMap.det_prodMap]; exact mul_pos (RadialScale.det_smul_id_pos _ zero_lt_two) (RadialScale.det_smul_id_pos _ (inv_pos.mpr v)) )).posOn)

lemma norm_fst_le (t : ℝ) (v : 0 < t) (x : AmbientSpace) (p : x ∈ (ellipsoid t v).body) :
    ‖z x‖ ≤ 2 := by
 obtain ⟨y, a, rfl⟩ := p; obtain ⟨y, rfl⟩ := toFour.surjective y; change ‖z (toFour ((stretch t v) (toFour.symm _)))‖ ≤ _; rw [toFour.symm_apply_apply, z_toFour]; change ‖(2 : ℝ) • y.1‖ ≤ _; rw [norm_smul_of_nonneg (zero_le_two)]; nlinarith [show ‖toFour y‖ ≤ 1 from mem_closedBall_zero_iff.mp a, norm_toFour_sq y, sq_nonneg ‖y.2‖, norm_nonneg (toFour y)]
include p
lemma exists_containingPort :
    ∃ (b : Port), toFour '' zeroSet T ⊆ b.inside ∧ ∀ x ∈ b.body, ‖z x‖ ≤ 2 := by
 obtain ⟨f, u, r⟩ := p.torusEmbedding
 let K := zeroSet T; have k : IsCompact K := (show IsCompact (zeroSet T) from r ▸ isCompact_range u.continuous); let := isCompact_iff_compactSpace.mp k
 let U (a : ℝ)(b : ComplexPlanePair) := ( (1/2 : ℝ) • b.1, a • b.2);
 have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : K, ‖toFour (U t i.val)‖ < 1 := by
    let C:ℝ× K →AmbientSpace:= fun p=> toFour (U p.1 p.2.val); have c:Continuous C:= by unfold C U; fun_prop
    apply SeparatingCut.tube_around (p := fun p => ‖C p‖ < 1); intro x; let Q : ‖x.val.1‖ < 2 := p.norm_fst_lt x.prop
    apply c.continuousAt.norm.eventually (gt_mem_nhds ?_); let t : C (0,x)=toFour ((1/2:ℝ) • x.val.1,(0:ℂ)):= by unfold C U; simp
    change ‖C (0, x)‖ < 1; rw [t, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, norm_toFour_sq]; simp only [norm_smul, Real.norm_eq_abs, norm_zero]; rw [abs_of_pos (by norm_num : 0 < (1/2 : ℝ))]; nlinarith [norm_nonneg x.val.1]
 obtain ⟨t, v, h⟩ :=
   ((show ∀ᶠ t : ℝ in 𝓝[>]0, 0 < t from self_mem_nhdsWithin).and
       (h.filter_mono nhdsWithin_le_nhds)).exists
 use ellipsoid t v; refine ⟨?_, norm_fst_le t v⟩; rintro _ ⟨z, p, rfl⟩; use toFour (U t z), mem_ball_zero_iff.mpr (h ⟨z, p⟩); change toFour (stretch t v (toFour.symm _)) = toFour z; rw [toFour.symm_apply_apply]; apply congrArg toFour; change ((2 : ℝ) • ((1/2 : ℝ) • z.1), t⁻¹ • (t • z.2)) = _; apply Prod.ext <;> dsimp only [U]; · rw [smul_smul]; norm_num
 rw [inv_smul_smul₀ v.ne']

end BoundedTorus
variable (f : ℂ≃ₘ[ℝ]ℂ) (q : OrientationPreserving (DiskMotion.liftFirst f))

abbrev liftDiffeomorph (f : ℂ≃ₘ[ℝ]ℂ) :=
  OrientationPreserving.conjugate (DiskMotion.liftFirst f) toFour

lemma liftDiffeomorph_apply (a : ComplexPlanePair) :
    liftDiffeomorph f (toFour a) = toFour (f a.1, a.2) := by
  change toFour (f (toFour.symm _).1, (toFour.symm _).2) = _; rw [toFour.symm_apply_apply]

abbrev mapPort (v : Port) : Port :=
  v.place (liftDiffeomorph f).toPartialDiffeomorph ((q.conj toFour).posOn) (subset_univ _)

variable {f}

lemma fst_liftDiffeomorph (x : AmbientSpace) : z (liftDiffeomorph f x) = f (z x) := by
  obtain ⟨x, rfl⟩ := toFour.surjective x; rw [liftDiffeomorph_apply, z_toFour, z_toFour]

lemma body_mapPort (z : Port) : (mapPort _ q z).body = liftDiffeomorph f '' z.body :=
  EmbeddedBall.place_body ..
include q
lemma zeroSet_subset_mapPort {p : Port} (u : toFour '' zeroSet T ⊆ p.inside) :
    toFour '' zeroSet (T ∘ (DiskMotion.liftFirst f).symm) ⊆ (mapPort _ q p).inside := by
 rintro _ ⟨z, h, rfl⟩; erw [mapPort, EmbeddedBall.place_inside]; let Z := (f.symm z.1, z.2); exact ⟨toFour Z, u (mem_image_of_mem _ (show Z ∈ zeroSet T from h)), by change liftDiffeomorph _ _ = toFour z; rw [liftDiffeomorph_apply]; exact congrArg toFour (Prod.ext (f.apply_symm_apply _) rfl)⟩

end

end OAI.Geometry.Skein.SectorModel.TorusFilling

namespace OAI.Geometry.Skein.SectorModel.TorusFilling

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open Skein SeparatingCut EulerShift
noncomputable section

open Real Complex Metric Reframing OAI.Topology.AlexanderSpanier TubeSlices
  CircleCoordinates.ComplexCoordinates TubePlacement Tangle
open SectorChart TubeSlices.DiskCenters DiskPairs
namespace DisjointTori

private def affineMap (r : ℝ) (h : 0 < r) (x : ℂ) : ℂ ≃ₘ[ℝ]ℂ :=
  (RadialScale.scaling h).toDiffeomorph.trans (ProductCharts.translate _ x)

variable {r : ℝ} (Z : ℂ) (h : 0 < r) {T : ComplexPlanePair→ℂ} {x : Bool→ℂ}

private abbrev affineDiffeomorph := affineMap r h Z

private lemma affineDiffeomorph_apply (u) : affineDiffeomorph Z h u = r • u+ Z := rfl
include h
private lemma orientationPreserving : OrientationPreserving (affineDiffeomorph Z h) := by
 intro u; rw [(show fderiv ℝ (affineDiffeomorph Z h) u = _ from ((RadialScale.scaling h).hasFDerivAt.add_const Z).fderiv)]; exact RadialScale.det_smul_id_pos r h

private lemma orientationPreserving_prod :
    OrientationPreserving (DiskMotion.liftFirst (affineDiffeomorph Z h)) := fun x => by
 let L := RadialScale.scaling h; let f := L.prodCongr (ContinuousLinearEquiv.refl ℝ ℂ); rw [(show fderiv ℝ (DiskMotion.liftFirst (affineDiffeomorph Z h)) x = f.toContinuousLinearMap from ?_)]; swap
 · apply HasFDerivAt.fderiv; apply (f.hasFDerivAt.add_const (Z, 0)).congr_of_eventuallyEq; filter_upwards with y; change (r • y.1+Z, y.2) = f y+(Z, 0); rw [show f y = (r • y.1, y.2) from rfl]; simp
 change 0 < LinearMap.det (LinearMap.prodMap (r • (LinearMap.id : ℂ→ₗ[ℝ]ℂ)) (LinearMap.id : ℂ→ₗ[ℝ]ℂ)); rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one]; exact RadialScale.det_smul_id_pos r h
omit h
variable {B : TubeSlices.DefiningMap} {P : NormalRotation} {ε d : ℝ}

structure ContainedTorus (T : ComplexPlanePair→ℂ) (x : Bool→ℂ) (b : Port) (k : ℝ) :
    Prop extends PairedTorus T x where
    body_subset : b.body ⊆ z ⁻¹' ball (0 : ℂ) k
    zeroSet_subset : toFour '' zeroSet T ⊆ b.inside

variable {k : ℝ} {b : Port} (p : ContainedTorus T x b k)
include p
lemma intersection_mem (i : Bool) : x i ∈ ball (0 : ℂ) k := by
 have a :=
   p.zeroSet_subset (mem_image_of_mem _ (show (x i, 0) ∈ zeroSet T from p.zero_at_intersection i))
 exact (congrArg (·∈ ball (0 : ℂ) k) (z_toFour (x i, 0))) ▸ p.body_subset (b.inside_sub a)
omit p
structure Family (a : ℝ) (n : ℕ) where
 port : Fin n → Port
 definingMap : Fin n → ComplexPlanePair→ℂ
 intersection : DefiningMap.PairIndex n → ℂ
 contained (i : Fin n) : ContainedTorus (definingMap i) (fun s => intersection (i, s)) (port i) a
 disjoint : Pairwise (Disjoint on fun i => (port i).body)

namespace Family
variable {n : ℕ} (J : Family k n)

lemma intersection_mem (i) : J.intersection i ∈ ball 0 k :=
  DisjointTori.intersection_mem (J.contained i.1) i.2

lemma injective : Injective J.intersection := by
 rintro ⟨i, s⟩ ⟨a, v⟩ t
 let Z := toFour (J.intersection (i, s), 0); have q u w : toFour (J.intersection (u, w), (0 : ℂ)) ∈ (J.port u).body := (J.port _).inside_sub ((J.contained u).zeroSet_subset (mem_image_of_mem _ ((J.contained u).zero_at_intersection w)))
 obtain rfl : i = a := Classical.byContradiction (fun u => Set.disjoint_left.mp (J.disjoint u) (q i s) (by show Z ∈ _; unfold Z;rw [t]; exact q ..))
 cases s <;> cases v <;> first | rfl | exact ((J.contained i).distinct t).elim | exact ((J.contained i).distinct t.symm).elim

variable (F : ℂ≃ₘ[ℝ]ℂ) (h : DiskMotion.SupportedIn (ball 0 k) F) (v : 0 < k)

private def pushforward : Family k n where
 port i := mapPort _ (DiskMotion.orientationPreserving_liftFirst F h v) (J.port i)
 definingMap i := J.definingMap i ∘ (DiskMotion.liftFirst F).symm
 intersection i := F (J.intersection i)
 contained i := ⟨(J.contained i).toPairedTorus.pushforward F (DiskMotion.orientationPreserving F h v), (by rw [body_mapPort]; rintro _ ⟨z, t, rfl⟩; change CircleCoordinates.ComplexCoordinates.z _ ∈ ball 0 k; rw [fst_liftDiffeomorph]; exact (DiskMotion.map_mem_iff h).2 ((J.contained i).body_subset t)), zeroSet_subset_mapPort (DiskMotion.orientationPreserving_liftFirst F h v) (J.contained i).zeroSet_subset⟩
 disjoint:= by intro i j p; change Disjoint (mapPort _ _ _).body (mapPort _ _ _).body; rw [body_mapPort,body_mapPort]; exact disjoint_image_of_injective (liftDiffeomorph F).injective (J.disjoint p)

end Family

private abbrev centers (J : PairedLayout ε P B d) : Fin J.numPairs→ℂ := fun i => center (i, true)

variable (J : PairedLayout ε P B d)
local notation "κ"=> ScaledLayout.aperture ε
include J
private lemma point_mem_ball (i : DefiningMap.PairIndex J.numPairs) : center i ∈ ball (0 : ℂ) κ :=
  mem_ball_zero_iff.mpr (J.disk_lt_aperture (x := (center i, 0)) (i := i) rfl)

private def DisjointDisks (r : ℝ) : Prop :=
  Pairwise (Disjoint on fun i => closedBall (centers J i) (r*2)) ∧ ∀ i, closedBall (centers J i)
    (r*2) ⊆ ball 0 κ

private lemma exists_radius : ∃ r > 0, DisjointDisks J r := by
 have l (i j : Fin J.numPairs) :
     ∀ᶠ r in 𝓝 (0 : ℝ), i ≠ j → Disjoint (closedBall (centers J i) (r*2))
       (closedBall (centers J j) (r*2)) := by
    by_cases z : i ≠ j; swap; exact Eventually.of_forall fun t m => absurd m z
    have e:0<dist (centers J i) (centers J j):= dist_pos.mpr (fun t=> z (congrArg Prod.fst (DiskCenters.injective_center t))); have h: ContinuousAt (fun r:ℝ=>r*2+r*2) 0:= by fun_prop
    exact (h.eventually (gt_mem_nhds (show 0*2+0*2 < dist (centers J i)
            (centers J j) from by linarith))).mono
      (fun z u _ => Metric.closedBall_disjoint_closedBall u)
 have i(a : Fin J.numPairs) : ∀ᶠ r : ℝ in 𝓝 0, closedBall (centers J a) (r*2) ⊆ ball 0 κ := by
    filter_upwards [((show ContinuousAt (fun r : ℝ => r*2+dist (centers J a) 0) 0 from by fun_prop).eventually (gt_mem_nhds (by rw [zero_mul, zero_add]; simpa only [←dist_comm 0] using mem_ball.mp (point_mem_ball J (a, true)) : 0*2+dist (centers J a) 0 < κ)))] with w m using Metric.closedBall_subset_ball' m
 have e : ∀ᶠ r in 𝓝 0, DisjointDisks J r:=by filter_upwards [eventually_all.mpr (fun i=>eventually_all.mpr (l i)),eventually_all.mpr i] with w h p using ⟨fun i j p=>h i j p,p⟩
 exact ((show ∀ᶠ r : ℝ in 𝓝[>]0, 0 < r from self_mem_nhdsWithin).and
     (e.filter_mono nhdsWithin_le_nhds)).exists

private lemma nonempty_family : Nonempty (Family κ J.numPairs) := by
 obtain ⟨T, x, p⟩ := exists_boundedTorus; obtain ⟨b, l, t⟩ := p.exists_containingPort; obtain ⟨r, v, m⟩ := exists_radius J
 let f(i : Fin J.numPairs) := affineDiffeomorph (centers J i) v; let b(i) := mapPort _ (orientationPreserving_prod (centers J i) v) b
 let W (i : Fin J.numPairs) := closedBall (centers J i) (r * 2)
 have e i : (b i).body ⊆ z ⁻¹' W i := by
    change (mapPort _ _ _).body ⊆ _; rw [body_mapPort]; rintro _ ⟨x, a, rfl⟩; change z _ ∈ W i; rw [fst_liftDiffeomorph]; apply Metric.mem_closedBall.mpr; rw [affineDiffeomorph_apply, dist_eq_norm]; simp only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos v]; exact mul_le_mul_of_nonneg_left (t _ a) v.le
 refine ⟨⟨b, _, (fun i => f i.1 (x i.2)), fun i => ⟨p.toPairedTorus.pushforward (f i)
         (orientationPreserving _ v), (e _).trans (preimage_mono (m.2 i)),
         zeroSet_subset_mapPort (orientationPreserving_prod _ v) l⟩,
       fun i j h => ((m.1 h).preimage z).mono (e _) (e _)⟩⟩

lemma exists_matchingFamily : ∃ P : Family κ J.numPairs, P.intersection = DiskCenters.center := by
 obtain ⟨Q⟩ := nonempty_family J; have v : 0 < κ := div_pos J.toSmallWidth.innerRadius_pos J.toSmallWidth.outerRadius_pos
 obtain ⟨f, h, p⟩ := DiskMotion.move_configuration Q.intersection center Q.injective DiskCenters.injective_center (fun i => mem_ball_zero_iff.mp (Q.intersection_mem i)) (fun i => mem_ball_zero_iff.mp (point_mem_ball J i)) v; exact ⟨Q.pushforward f h v, p⟩

end DisjointTori

end

end OAI.Geometry.Skein.SectorModel.TorusFilling

namespace OAI.Geometry.Skein.SectorModel.TorusFilling

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open Skein SeparatingCut EulerShift
noncomputable section

open Real Complex Metric Reframing OAI.Topology.AlexanderSpanier TubeSlices
  CircleCoordinates.ComplexCoordinates TubePlacement Tangle
open SectorChart TubeSlices.DiskCenters DiskPairs
variable {T : ComplexPlanePair→ℂ} {x : Bool→ℂ}
namespace PairedTorus
local notation "P"=> Endomorphism NormalPlane
local notation "Δ" => TubePlacement.complexCoords.symm
variable (D : PairedTorus T x)

abbrev normalDerivative (T : ComplexPlanePair→ℂ) (x : Bool→ℂ) (i : Bool) :=
  fderiv ℝ (fun z => T (z, 0)) (x i)

private def normalEquiv (i : Bool) :=
  ContinuousLinearEquiv.ofBijective (normalDerivative T x i) (LinearMap.ker_eq_bot.mpr
      (bijective_of_det_ne_zero _ (D.det_ne_zero i)).1) (LinearMap.range_eq_top.mpr
      (bijective_of_det_ne_zero _ (D.det_ne_zero i)).2)

variable (c : Bool→ ℂ≃L[ℝ]NormalPlane) (e : (normalMatrix (c true)).det*(normalMatrix
      (c false)).det < 0)

private def conormal (i) := (PairedTorus.normalEquiv D i).trans Δ

lemma det_conormal (i) : (normalMatrix (D.conormal i)).det = (normalDerivative T x i).det :=
  LinearMap.det_conj (normalDerivative T x i).toLinearMap
    (TubePlacement.complexCoords.symm.toLinearEquiv)

private def frameChange (i) := ((D.conormal i).symm.trans (c i))

lemma det_frameChange_mul (i:Bool): (normalMatrix (c i)).det= (D.frameChange c i).toContinuousLinearMap.det * (normalDerivative T x i).det:=by rw [←det_conormal D]; rw [← det_comp]; congr; apply ContinuousLinearMap.ext; intro v; change (c i) _=(c i) _; exact congrArg _ ((D.conormal i).symm_apply_apply _).symm
-- Interpolate along squared displacement from the first color.
private def interpolationParameter (x : Bool→ℂ) (v : AmbientSpace) :=
  Complex.normSq (z v-x true) / Complex.normSq (x false - x true)
include e
private lemma exists_interpolatingFrames :
    ∃ f : AmbientSpace→ P, ContDiff ℝ ∞ f ∧ (∀ x, Bijective (f x)) ∧ ∀ x' : AmbientSpace, ∀ i,
      z x' = x i→f x' = (D.frameChange c i).toContinuousLinearMap := by
 have d :
     (D.frameChange c true).toContinuousLinearMap.det*(D.frameChange c
         false).toContinuousLinearMap.det > 0 := by
    rw [D.det_frameChange_mul c, D.det_frameChange_mul c] at e; by_contra! v; nlinarith only [e, mul_nonneg_of_nonpos_of_nonpos v (lt_of_lt_of_le D.oppositeSigns (by rfl)).le]
 obtain ⟨f, q, v, u, w⟩ := Reframing.exists_path_of_same_sign _ _ d
 have L : ContDiff ℝ ∞ (Complex.normSq : ℂ→ ℝ) :=
   (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
     (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
 refine ⟨f ∘ interpolationParameter x,q.comp ((L.comp (z.contDiff.sub contDiff_const)).div_const _),fun y=> v _,?_⟩; intro y i q; have j: x false≠ x true:= D.distinct.symm; cases i <;> simp only [Function.comp_apply,interpolationParameter,q] <;> first | (rw [sub_self]; simp [u]) | (rw [div_self (by simp [sub_ne_zero.mpr j] : Complex.normSq _≠0),w])
omit e
private def definingMap (T : ComplexPlanePair→ℂ) :=
  (TubePlacement.complexCoords.symm ∘ (T ∘ toFour.symm))
include D
private lemma regularLevel : Reframing.RegularLevel AmbientSpace (definingMap T) := by
 refine ⟨TubePlacement.complexCoords.symm.contDiff.comp (D.smooth.comp toFour.symm.contDiff),
     fun x u => ?_⟩
 let h : T (toFour.symm x) = 0 :=
   (map_eq_zero_iff TubePlacement.complexCoords.symm TubePlacement.complexCoords.symm.injective).mp
     u
 unfold definingMap; rw [fderiv_comp _ TubePlacement.complexCoords.symm.differentiableAt ((D.smooth.differentiable (by simp) _).comp _ toFour.symm.differentiableAt), fderiv_comp _ (D.smooth.differentiable (by simp) _) toFour.symm.differentiableAt, TubePlacement.complexCoords.symm.fderiv, toFour.symm.fderiv]; exact TubePlacement.complexCoords.symm.surjective.comp ((D.regular _ h).comp toFour.symm.surjective)
include e
lemma exists_framedSurface :
    ∃ t : Surface, t.support = toFour '' zeroSet T ∧ (∀ u, t.frame (toFour u) ≠ 0→T u = 0) ∧ ∀ i v,
      z v = x i→ ‖w v‖ ≤ 2→ t.frame v = (c i).toContinuousLinearMap.comp z := by
 obtain ⟨f, q, s, u⟩ := D.exists_interpolatingFrames c e; let J := Reframing.RegularLevel.reframe f (definingMap T); have W : Reframing.RegularLevel AmbientSpace J := D.regularLevel.regularLevel_reframe f q s ; let t := W.sheet (n := 2) (by simp [AmbientSpace, Euclidean])
 have U (p:ComplexPlanePair): (toFour p)∈ t.support ↔ T p=0:=by change J (toFour p)=0↔_; unfold J Reframing.RegularLevel.reframe definingMap; rw [map_eq_zero_iff _ (s _).1,Function.comp_apply,map_eq_zero_iff _ TubePlacement.complexCoords.symm.injective,Function.comp_apply, toFour.symm_apply_apply]
 refine ⟨t, ?_, fun x v => (U x).1 (by_contra fun p => v (t.frame_zero_off_support _ p)), ?_⟩
 · ext x; obtain ⟨x, rfl⟩ := toFour.surjective x; rw [U, toFour.injective.mem_set_image]; rfl
 intro i v j k; obtain ⟨v,rfl⟩:=toFour.surjective v; change t.frame _= _; rw [w_toFour] at k; have m:v.1=x i:=by rw [z_toFour] at j; exact j
 have h := (D.zeros_in_slab v k).2 ⟨i, m⟩; have H : T=ᶠ[𝓝 v] (fun z => T (z.1, 0)) := D.locally_constant_snd _ k h; rw [show t.frame _ = fderiv ℝ J (toFour v) from W.frame_sheet _ _ ((U v).2 h)]; rw [show J = _ from (rfl : J = RegularLevel.reframe f (definingMap T)), D.regularLevel.fderiv_reframe f q (toFour v) (?_), u _ i j]; swap
 · unfold definingMap; rw [Function.comp_apply, Function.comp_apply, toFour.symm_apply_apply, h, map_zero]
 unfold definingMap; let δ:= TubePlacement.complexCoords.symm.toContinuousLinearMap; let a:= (normalDerivative T x i); have v' : T ∘ toFour.symm =ᶠ[𝓝 (toFour v)] (fun p=> T (z p,0)):=by have l: Tendsto toFour.symm (𝓝 (toFour v)) (𝓝 v):=(by simpa only [ContinuousAt,toFour.symm_apply_apply] using toFour.symm.continuous.continuousAt (x:=toFour v)); exact H.comp_tendsto l
 have w' : fderiv ℝ (T ∘ toFour.symm) (toFour v) = a.comp z := by
   let s := fun z => T (z, (0 : ℂ)); rw [v'.fderiv_eq]; change fderiv ℝ (s ∘ z) (toFour v) = _; rw [fderiv_comp _ (show DifferentiableAt ℝ s _ from (D.smooth.comp (contDiff_id.prodMk contDiff_const) : ContDiff ℝ ∞ s).differentiable (by simp) _) (show DifferentiableAt ℝ z _ from z.differentiableAt), j, z.fderiv]
 rw [fderiv_comp _ (show DifferentiableAt ℝ TubePlacement.complexCoords.symm _ from TubePlacement.complexCoords.symm.differentiableAt) ((D.smooth.differentiable (by simp) _).comp _ toFour.symm.differentiableAt), w', TubePlacement.complexCoords.symm.fderiv]; apply ContinuousLinearMap.ext; intro v; change c i ((D.conormal i).symm (D.conormal i _)) = _; rw [ContinuousLinearEquiv.symm_apply_apply]; rfl

end PairedTorus
open DisjointTori
namespace DisjointTori
variable {B : TubeSlices.DefiningMap} {P : NormalRotation} {ε d : ℝ} {J : PairedLayout ε P B d}
variable {s : _} (h : PairedFrames J s) {k : Port} {i : Fin J.numPairs}
  (p : ContainedTorus T (fun t => center (i, t)) k (ScaledLayout.aperture ε))
include p
private lemma exists_filling : ∃ L : DiskPairs.Filling h i, L.port = k := by
 obtain ⟨t, u, -, v⟩ :=
   (PairedTorus.exists_framedSurface p.toPairedTorus (fun t => h.normal (i, t)) (h.oppositeSigns i))
 obtain ⟨f, a, e⟩ := p.torusEmbedding
 have m (x:ComplexPlanePair): toFour x∈ t.support ↔ T x=0:=by rw [u,toFour.injective.mem_set_image]; rfl
 let q: TorusFilling.Torus→AmbientSpace:= toFour ∘ f; have F : IsEmbedding q:= toFour.toHomeomorph.isEmbedding.comp a; have g : t.support=range q:=by rw [u,range_comp,e];
 have w' {x:AmbientSpace} (b:‖x‖≤1+ ε): ‖w x‖≤2:=by obtain ⟨x,rfl⟩:= toFour.surjective x; rw [w_toFour]; nlinarith [norm_toFour_sq x,norm_nonneg (toFour x),sq_nonneg ‖x.1‖,J.toSmallWidth.le_bound]
 refine ⟨⟨t, k, g ▸ isCompact_range F.continuous, g ▸ isConnected_range F.continuous,
       g ▸ hasEuler_range F (ProductSurface.euler_circleProd
         (Topology.NeighborhoodRetract.hasEuler_oneManifold Circle)),
       fun x l => mem_ball_zero_iff.mp (p.body_subset l), u ▸ p.zeroSet_subset, fun x h => ?_,
       fun u x a b => v u x a (w' b)⟩, rfl⟩
 obtain ⟨x, rfl⟩ := toFour.surjective x; have r := w' h; rw [w_toFour] at r; rw [z_toFour]; exact (m x).trans (p.zeros_in_slab x r)
omit p
-- Fully framed solution.
lemma nonempty_disjointFillings : Nonempty (DisjointFillings h) := by
 obtain ⟨p,e⟩:= exists_matchingFamily J; have v (i: Fin J.numPairs):ContainedTorus (p.definingMap i) (fun t=> center (i,t)) (p.port i) (ScaledLayout.aperture ε):= by rw [← e]; exact p.contained i
 choose B u using (fun i : Fin J.numPairs => exists_filling h (v i)); exact ⟨⟨B, by intro i j l; change Disjoint (B i).port.body (B j).port.body; rw [u, u]; exact p.disjoint l⟩⟩

end DisjointTori

end

end OAI.Geometry.Skein.SectorModel.TorusFilling
