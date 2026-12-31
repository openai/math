module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Light.Blackout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRealAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.FluxTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.RealFactor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolarMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacWitness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsLightSpot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.LightEuler
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.JOrder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Time

/-!
# Metric from the signal

Realization via a primitive for the Cartan flux. Because the signal vanishes
near the centre event, we can pull back the primitive by a collapse there:
this doesn't change its exterior derivative, and makes the metric *itself*
vanish on the smaller set.

This continues the linear localization of ADS aexit, here using the ambient
form strategy (`WCart`) at compact scale. We work in the past orientation
throughout. In the disk chart, for ordinary real data, `Ink.prints` is the
linear equation and Weyl identification; `Ink.wallOrder` gives cubic
vanishing at the wall. `lamps` gives such fields at launch scales, with prices,
blackout, and simultaneous mode aiming. We organize for linearity on a fixed
finite-dimensional space (the auxiliary knobs); intermediate choices needn't
be linear since we can do them for a basis.

Finally we translate to the straight-metric-pencil geometry and polar
coordinates (`page` is the actual perturbation in Canvas). We test the
canonical phase lift on the strict interior, enough here to read back
the intended Weyl signal in L². This gives the linear knobs themselves
and the three properties `LightBase`, `LightWall`, `LightSpot`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Light

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Auction
section

open Ultra Real _root_.Matrix _root_.Filter Cal WCart
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Real Weyl -/

def packR : CM 3 →L[ℝ] R4 ℝ :=
  let L : Mat 3 3 × Mat 3 3 →ₗ[ℝ] R4 ℝ :=
    { toFun := fun p => WCart.pack p.1 p.2
      map_add' := fun _ _ => pack_add ..
      map_smul' := fun _ _ => pack_smul .. }
  L.toContinuousLinearMap.comp bothParts

def castR : R4 ℝ →L[ℝ] R4 ℂ :=
  let L : R4 ℝ →ₗ[ℝ] R4 ℂ :=
    { toFun := fun t i j k l => t i j k l
      map_add' := fun _ _ => by funext; simp
      map_smul' := fun _ _ => by funext; simp }
  L.toContinuousLinearMap

private theorem cast_biv (a b : V3 ℝ) (c d : V3 ℂ)
    (h : ∀ i, c i = a i) (g : ∀ i, d i = b i) (i j : Fin 4) :
    biv c d i j = (biv a b i j : ℝ) := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [biv, h, g]
  split_ifs <;> simp

private theorem cast_pack (e b : Mat 3 3) :
    WCart.pack (e.map Complex.ofReal) (b.map Complex.ofReal) =
      castR (WCart.pack e b) := by
  funext i j k l
  apply cast_biv
  · intro p; exact cast_biv _ _ _ _ (fun _ => rfl) (fun _ => rfl) _ _
  · intro p; exact cast_biv _ _ _ _ (fun _ => rfl) (fun _ => by simp) _ _

theorem packR_eq (z) : packR z = WCart.pack (bothParts z).1 (bothParts z).2 := rfl

theorem castR_apply (w) (i j k l) : castR w i j k l = w i j k l := rfl

private theorem isW_of_cast {w} (h : IsW (castR w)) : IsW w where
  skew₁ i j k l := by
    have e := h.skew₁ i j k l; simp only [castR_apply] at e; exact_mod_cast e
  skew₂ i j k l := by
    have e := h.skew₂ i j k l; simp only [castR_apply] at e; exact_mod_cast e
  swap i j k l := by
    have e := h.swap i j k l; simp only [castR_apply] at e; exact_mod_cast e
  cyclic i j k l := by
    have e := h.cyclic i j k l; simp only [castR_apply] at e; exact_mod_cast e
  trace j l := by
    have e := h.trace j l; simp only [castR_apply] at e; exact_mod_cast e

theorem FieldFree.pack {u} (h : FieldFree u) (x) :
    TT.pack u x = castR (packR (u x)) := by
  rw [TT.pack, h.mirror, both, packR_eq, ← cast_pack]
  rw [show bothParts _ = (_, _) by rfl]
  congr 1
  · ext i j : 2; apply Complex.ext <;> simp [TT.bar]; ring
  · ext i j : 2; apply Complex.ext <;> simp [TT.bar]; ring

theorem FieldFree.freely [TT.Theory] {u} (h : FieldFree u) :
    RSec.Free (TT.pack u) where
  toWeakFree := TT.Theory.weak_pack h.wave
  per x _ := by
    rw [h.pack, h.pack]
    have proj := TT.Theory.projective h.wave
    have e : ESU.shift (2*π) x = ESU.shift π
        (ESU.opposite (ESU.shift π (ESU.opposite x))) := by
      simp [ESU.shift, ESU.opposite, two_mul, add_assoc]
      exact (congrArg Prod.snd (ESU.opposite_opposite x)).symm
    rw [e, proj, proj, neg_neg]

def realW (u : Pulse) (x) := packR (u (ESU.stereo.symm x))

theorem FieldFree.nice {u} (h : FieldFree u) (x) : niceR (realW u) x := by
  have h' : ContDiff ℝ ∞ (realW u) :=
    packR.contDiff.comp (cm_flat_iff.mp (h.wave.smooth.comp ESU.cd_stereo_symm))
  intro i j k l
  apply SmoothNear.of_contDiff
  exact contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp h' i) j) k) l

theorem FieldFree.alg [TT.Theory] {u} (h : FieldFree u) {x} (hx : 0 ≤ Collar.z x) :
    IsW (realW u x) := by
  apply isW_of_cast
  rw [realW, ← h.pack]
  apply h.freely.isW
  change 0 ≤ ESU.z _
  rw [ESU.z_stereo_symm]
  exact hx

section
local notation "inc" => algebraMap ℝ ℂ

private theorem cast_eta : Hyp.eta (F := ℂ) = Hyp.eta.map inc := by
  ext i j
  by_cases h : i = j
  · subst j
    fin_cases i <;> norm_num [Hyp.eta, Hyp.pair] <;>
      exact (map_one inc).symm
  · simp [Hyp.eta, h]

private theorem cast_push (x : V 4) (A : Mat 4 4) :
    WCart.push x (A.map inc) = (WCart.push x A).map inc := by
  unfold WCart.push FG.base
  rw [Ext.EE.Spot.inv_map_field, cast_eta]
  simp only [← Matrix.map_mul, Algebra.algebraMap_self, RingHom.id_apply]
  let Q := Hyp.eta (F := ℝ) * Hyp.dn x * (Collar.g x)⁻¹
  have e : (inc (Collar.z x) / 2) • Q.map inc -
      vecMulVec (Hyp.eta.map inc *ᵥ inc ∘ Hyp.n x) (inc ∘ Hyp.vsharp x) =
      ((Collar.z x / 2) • Q -
        vecMulVec (Hyp.eta *ᵥ Hyp.n x) (Hyp.vsharp x)).map inc := by
    ext; simp [vecMulVec, Matrix.mulVec, dotProduct]
  rw [e, show (Q.map inc)ᵀ = Qᵀ.map inc by rfl, ← Matrix.map_mul, ← Matrix.map_mul]
  ext i j; exact (_root_.map_sub inc _ _).symm

private theorem ric_zero (x : V 4) {E : Type} [Field E] [Algebra ℝ E] :
    ricBlock x (0 : Collar.M4 E) = 0 := by
  funext i j k l
  simp [ricBlock, sch, Ext.EE.pair]

private theorem cast_full (x : V 4) (w : R4 ℝ) (i j k l) :
    full x 0 (castR w) i j k l = inc (full x 0 w i j k l) := by
  simp [full, ric_zero, WCart.disk, WCart.pull, castR_apply]

theorem cast_flux (x : V 4) (w : R4 ℝ) (i j) :
    fluxAt x 0 (castR w) i j = (fluxAt x 0 w i j).map inc := by
  simp only [fluxAt, of_apply, cast_full]
  exact cast_push ..

end

/-! ## Real primitive -/

abbrev Leg := V 4 → Form1 ℝ

structure Ink (u : Pulse) (a : Leg) : Prop where
  niceW (x) : niceR (realW u) x
  alg {x} : 0 ≤ Collar.z x → IsW (realW u x)
  smooth : ContDiff ℝ ∞ a
  skew (x) : Skew1 (a x)
  derivative (x) : 0 ≤ Collar.z x → d1 a x = fluxAt x 0 (realW u x)
  vanish (x) : Collar.z x = 0 → a x = 0
  radial (x) : 0 ≤ Collar.z x → 9/10 < Collar.radius (Collar.tail x) →
    WCart.Radial a x

def realForm : Form1 ℂ →L[ℝ] Form1 ℝ :=
  let L : Form1 ℂ →ₗ[ℝ] Form1 ℝ :=
    { toFun := fun a i => (a i).map Complex.re
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  L.toContinuousLinearMap

private theorem D_realPart (f : V 4 → ℂ) {x} (h : DifferentiableAt ℝ f x)
    (i : Fin 4) : D i (fun x => (f x).re) x = (D i f x).re := by
  rw [D_real, D_real]
  change fderiv ℝ (Complex.reCLM ∘ f) _ _ = _
  rw [fderiv_comp _ Complex.reCLM.differentiableAt h, ContinuousLinearMap.fderiv]
  rfl

private theorem d1_real (b : V 4 → Form1 ℂ) {x} (h : DifferentiableAt ℝ b x) (i j) :
    d1 (realForm ∘ b) x i j = (d1 b x i j).map Complex.re := by
  ext k l
  have e p q := D_realPart (fun x => b x q k l) (by fun_prop) p
  simp only [d1, d0, Ext.EE.Spot.dm, of_apply, Matrix.sub_apply, map_apply, Complex.sub_re]
  exact congrArg₂ (· - ·) (e i j) (e j i)

theorem ink_primitive [TT.Theory] {u} (h : FieldFree u) {b} (hb : RSec.Primitive (TT.pack u) b) :
    Ink u (realForm ∘ b) where
  niceW := h.nice
  alg := h.alg
  smooth := realForm.contDiff.comp hb.smooth
  skew x i := by
    ext k l
    change (b x i l k).re = -(b x i k l).re
    have e := congrArg (fun M : Hyp.M5 ℂ => M k l) (hb.skew x i)
    change b x i l k = -(b x i k l) at e
    rw [e, Complex.neg_re]
  derivative x hx := by
    have d := hb.d (defZ_nonneg.mp hx)
    rw [flux, RSec.asDisk, h.pack] at d
    ext i j : 1
    rw [d1_real _ (hb.smooth.differentiable (by simp) x), d, Pi.zero_apply, cast_flux]
    ext; rfl
  vanish x hx := by rw [Function.comp_apply, hb.vanishes x hx, map_zero]
  radial x hx hr := by
    let v := Collar.put 0 (Collar.tail x)
    have e : eval1 (b x) v = 0 := hb.radial x (defZ_nonneg.mp hx) hr
    ext k l
    change (∑ i, v i • (b x i).map Complex.re) k l = 0
    have r := congrArg (fun M : Hyp.M5 ℂ => (M k l).re) e
    simpa [eval1, Matrix.sum_apply] using r

/-! ## Collapse -/

private theorem nice1_of_smooth {a : Leg} (ha : ContDiff ℝ ∞ a) (x) :
    nice1 a x := fun i =>
  niceM_real.mpr (.of_contDiff (contDiff_pi.mp ha i))

/-- Pullback in the spacetime index only, with values in a fixed
space of skew matrices. -/
def drag (φ : V 4 → V 4) (a : Leg) : Leg :=
  fun x i => ∑ j, D i (fun y => φ y j) x • a (φ x) j

section
variable {φ : V 4 → V 4} {a : Leg} {x : V 4}

private theorem nice_drag (hf : niceV φ x) (ha : nice1 a (φ x)) :
    nice1 (drag φ a) x := by
  intro i k l
  simp only [drag, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine nice_sum (fun j => ((hf j).diff i).mul ?_)
  exact (ha j k l).smoothNear.comp (niceV_real.mp hf)

private theorem drag_smooth (hf : ContDiff ℝ ∞ φ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (drag φ a) := by
  apply contDiff_pi.mpr
  intro i
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (niceM_real.mp (nice_drag (niceV_real.mpr (.of_contDiff hf))
    (nice1_of_smooth ha (φ x)) i)).contDiffAt

private theorem drag_skew (ha : Skew1 (a (φ x))) : Skew1 (drag φ a x) := by
  intro i
  unfold Skew drag
  rw [transpose_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [transpose_smul, ha j, smul_neg]

private theorem drag_closed (hf : niceV φ x) (ha : nice1 a (φ x))
    (hc : d1 a (φ x) = 0) : d1 (drag φ a) x = 0 := by
  ext i j k l
  let b p y := a y p k l
  let f p y := φ y p
  have hb p : nice (fun y => b p (φ y)) x :=
    (ha p k l).smoothNear.comp (niceV_real.mp hf)
  have e p q : D p (b q) (φ x) = D q (b p) (φ x) :=
    sub_eq_zero.mp (congrArg (fun z => z p q k l) hc)
  have calcD s t : D s (fun y => drag φ a y t k l) x =
      (∑ p, D s (D t (f p)) x * b p (φ x)) +
      ∑ p, ∑ q, D t (f p) x * (D s (f q) x * D q (b p) (φ x)) := by
    simp only [drag, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [D_sum (fun p => ((hf p).diff t).mul (hb p)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [D_mul ((hf p).diff t) (hb p), real_D_comp (ha p k l) hf, Finset.mul_sum]
    rfl
  apply sub_eq_zero.mpr
  refine (calcD i j).trans (Eq.trans ?_ (calcD j i).symm)
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => by rw [D_comm (hf p)]) ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by rw [e q p, mul_left_comm]

private theorem drag_id (h : φ =ᶠ[𝓝 x] id) : drag φ a x = a x := by
  have e i j : D i (fun y => φ y j) x = if i = j then 1 else 0 := by
    rw [← D_proj (x := x)]
    exact (D_congr (nice_proj j) (h.symm.mono fun _ he => congrFun he j) i).symm
  funext i
  simp [drag, e, h.self_of_nhds]

private theorem drag_zero (h : φ =ᶠ[𝓝 x] 0) : drag φ a x = 0 := by
  have e i j : D i (fun y => φ y j) x = 0 :=
    (D_congr (nice_const 0) (h.symm.mono fun _ he => congrFun he j) i).symm.trans (D_const ..)
  funext i
  simp [drag, e]

private theorem d1_drag_id (ha : nice1 a x) (h : φ =ᶠ[𝓝 x] id) :
    d1 (drag φ a) x = d1 a x := by
  symm
  ext i j k l
  have e p q := D_congr (ha p k l) (g := fun y => drag φ a y p k l)
    (h.eventually_nhds.mono fun _ he => congrArg (fun z : Form1 ℝ => z p k l) (drag_id he).symm) q
  exact congrArg₂ (· - ·) (e j i) (e i j)

end

theorem rad_split (x : V 4) :
    rad x ^ 2 = x 0 ^ 2 + rad (sp x) ^ 2 := by
  rw [rad_sq, rad_sq, dotProduct, Fin.sum_univ_succ, sq]
  rfl

theorem rad_sp (x : V 4) : rad (sp x) ≤ rad x := by
  nlinarith [rad_split x, rad_nonneg x]

theorem chi_disk (x : V 4) :
    ESU.chi (ESU.stereo.symm x) ≤ 2 * rad (sp x) := by
  rw [← ESU.rad_log (mem_polarToDisk_target x).2]
  change rad (sp (polarToDisk.symm x)) ≤ _
  have hy := mem_polarToDisk_target x
  have h := rad_polarToDisk (polarToDisk.map_target hy)
  rw [polarToDisk.right_inv hy] at h
  rw [h, mul_comm, ← div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  apply Real.le_tan (by exact div_nonneg (rad_nonneg _) (by norm_num))
  exact (div_lt_div_iff_of_pos_right (by norm_num)).mpr
    (mem_polarToDisk.mp (polarToDisk.map_target hy))

theorem radius_eq [Collar.Theory] (w : V 3) : Collar.radius w = rad w := by
  nlinarith [Collar.radius_sq w, rad_sq w, Collar.radius_nonneg w, rad_nonneg w]

theorem rtail [Collar.Theory] (x : V 4) :
    Collar.radius (Collar.tail x) = rad (sp x) := radius_eq _

theorem z_pos {x : V 4} (hx : rad (sp x) < 1) : 0 < Collar.z x := by
  change 0 < defZ x
  rw [defZ, sub_pos, sph.factor, ← rad_sq, lt_div_iff₀ (by positivity)]
  nlinarith [rad_nonneg (sp x)]

def crush (r : ℝ) (x : V 4) := (1 - bump r x) • x

private theorem crush_sm (r : ℝ) : ContDiff ℝ ∞ (crush r) :=
  (contDiff_const.sub (bump_contDiff _)).smul contDiff_id

section
variable {r : ℝ} {x : V 4}

private theorem crush_rad : rad (crush r x) ≤ rad x := by
  obtain ⟨h, g⟩ := bump_mem r x
  rw [crush, rad_smul, abs_of_nonneg (sub_nonneg.mpr g)]
  exact mul_le_of_le_one_left (rad_nonneg _) (by linarith)

private theorem crush_far (hp : 0 < r) (h : 2*r < rad x) :
    crush r =ᶠ[𝓝 x] id := by
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds h)] with y hy
  simp [crush, bump_zero hp hy.le]

theorem crush_dark (hp : 0 < r) (h : rad x < r) (a : Leg) :
    drag (crush r) a x = 0 := by
  apply drag_zero
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds h)] with y hy
  simp [crush, bump_one hp hy.le]

theorem Ink.drag [Collar.Theory] {u : Pulse} {a : Leg} (ink : Ink u a)
    (hp : 0 < r) (hs : 2*r ≤ 1/4)
    (dark : ∀ p : ESU, |p.1| + ESU.chi p ≤ 6*r → u p = 0) :
    Ink u (Light.drag (crush r) a) where
  niceW := ink.niceW
  alg := ink.alg
  smooth := drag_smooth (crush_sm _) ink.smooth
  skew x := drag_skew (ink.skew _)
  vanish x h := by
    have far : 2*r < rad x := by
      by_contra! hl
      exact (z_pos ((rad_sp x).trans_lt (by linarith))).ne' h
    rw [drag_id (crush_far hp far), ink.vanish x h]
  radial x hx hr := by
    have far : 2*r < rad x := by linarith [rtail x, rad_sp x]
    rw [WCart.Radial, drag_id (crush_far hp far)]
    exact ink.radial _ hx hr
  derivative x hx := by
    have n := nice1_of_smooth ink.smooth
    by_cases far : 2*r < rad x
    · rw [d1_drag_id (n x) (crush_far hp far), ink.derivative x hx]
    have e y (hy : rad y ≤ 2*r) : realW u y = 0 := by
      rw [realW, dark, map_zero]
      rw [show (ESU.stereo.symm y).1 = y 0 from by rw [ESU.stereo_symm]]
      have t : |y 0| ≤ rad y := (norm_le_pi_norm y 0).trans (norm_le_rad _)
      linarith [rad_sp y, chi_disk y]
    have near := le_of_not_gt far
    rw [e x near, fluxAt_zero]
    apply drag_closed (niceV_real.mpr (.of_contDiff (crush_sm _))) (n _)
    have hr : rad (crush r x) ≤ 2*r := crush_rad.trans near
    have hz := z_pos ((rad_sp _).trans_lt (hr.trans_lt (by linarith)))
    rw [ink.derivative _ hz.le, e _ hr, fluxAt_zero]

end

/-! ## Printing -/

namespace Ink

open FG

variable {u : Pulse} {a : Leg} (ink : Ink u a)

private theorem put_sm (t : ℝ) (w : V 3) :
    ContDiff ℝ ∞ (fun r : ℝ => Collar.put t (r • w)) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases
  · exact contDiff_const
  · simp [Collar.put]; fun_prop

include ink

theorem nice (x) : nice1 a x := nice1_of_smooth ink.smooth x

variable [Hyp.API]

private theorem skewSmooth (t w X) : ContDiff ℝ ∞ (skewConst a t w X) := by
  have n : ContDiff ℝ ∞ (Hyp.n (F := ℝ)) := contDiff_iff_contDiffAt.mpr fun x =>
    (niceV_real.mp (Hyp.nice_n x)).contDiffAt
  have f i : ContDiff ℝ ∞ (fun r : ℝ => a (Collar.put t (r • w)) i) :=
    (contDiff_pi.mp ink.smooth i).comp (put_sm _ _)
  unfold skewConst eval1
  simp only [Algebra.algebraMap_self]
  refine contDiff_const.dotProduct (contDiff_pi.mpr fun j => ?_)
  have m : ContDiff ℝ ∞ (fun r : ℝ => ∑ i, Collar.put (X 0) (r • Collar.tail X) i •
      a (Collar.put t (r • w)) i) :=
    ContDiff.sum fun i _ => (contDiff_pi.mp (put_sm _ _) i).smul (f i)
  exact ContDiff.dotProduct (contDiff_pi.mp m j) (n.comp (put_sm _ _))

theorem seedNice (x) : niceM (seed a) x := nice_seed (ink.nice x)

theorem printSmooth : ContDiff ℝ ∞ (seed a) :=
  contDiff_iff_contDiffAt.mpr fun x => (niceM_real.mp (ink.seedNice x)).contDiffAt

omit ink [Hyp.API] in
private theorem no_source (x : V 4) : SymSide (0 : Disk ℝ ℝ) x :=
  ⟨niceM_real.mpr (.of_contDiff contDiff_const), .of_forall (fun _ => isSymm_zero)⟩

variable [Collar.Theory] [FluxTheory]

omit ink [Hyp.API] [Collar.Theory] [FluxTheory] in
private theorem tail_cont : Continuous (fun x : V 4 => rad (sp x)) :=
  continuous_rad.comp continuous_sp

omit [Hyp.API] in
private theorem skew_deriv (t X) {w : V 3} (hw : w ⬝ᵥ w = 1)
    (r : ℝ) (hr : 9/10 < r) (hl : r < 1) :
    deriv (skewConst a t w X) r = 0 := by
  let x := Collar.put t (r • w)
  have hr' : 0 < r := by linarith
  have e : rad (sp x) = r := by
    rw [← rtail]
    simp [x, Collar.radius_smul, Collar.radius_unit hw, hr'.le]
  have z := z_pos (x := x) (by rwa [e])
  rw [← dot_real]
  apply skewConst_deriv hr' hl hw (ink.nice x) (ink.skew x)
  · rw [ink.derivative x z.le]
    exact (fluxAt_valid x 0 (ink.alg z.le)).2.1
  · have mem : rad (sp x) ∈ Set.Ioo (9/10) 1 := by rw [e]; exact ⟨hr, hl⟩
    change ∀ᶠ y in 𝓝 x, _
    filter_upwards [tail_cont.continuousAt.eventually (isOpen_Ioo.mem_nhds mem)] with y hy
    exact ink.radial y (z_pos hy.2).le (by rw [rtail]; exact hy.1)

private theorem skew_zero (t X) {w : V 3} (hw : w ⬝ᵥ w = 1)
    (r : ℝ) (hr : 9/10 < r) (hl : r < 1) :
    skewConst a t w X r = 0 := by
  have f := ink.skewSmooth t w X
  obtain ⟨q, hq, e⟩ := exists_hasDerivAt_eq_slope (skewConst a t w X)
    (deriv _) hl f.continuous.continuousOn fun _ _ =>
    (f.differentiable (by simp) _).hasDerivAt
  rw [ink.skew_deriv t X hw _ (hr.trans hq.1) hq.2, eq_comm, div_eq_zero_iff] at e
  have e' := sub_eq_zero.mp (e.resolve_right (sub_ne_zero.mpr hl.ne'))
  rw [← e']
  have hz : Collar.z (Collar.put t w) = 0 := z_eq_zero.mpr (by simpa using hw)
  simp [skewConst, ink.vanish _ hz, eval1]

private theorem radial_seed (x : V 4) (hx : 0 < Collar.z x)
    (hr : 9/10 < Collar.radius (Collar.tail x)) :
    FG.RadialVar (seed a) x := by
  let r := Collar.radius (Collar.tail x)
  let w := Collar.unit (Collar.tail x)
  have pos : 0 < r := lt_trans (by norm_num) hr
  have hw : w ⬝ᵥ w = 1 := by
    apply Collar.dot_unit
    intro e
    dsimp [r] at pos
    rw [e, radius_eq, rad_zero] at pos
    exact (lt_irrefl _ pos)
  have hl : r < 1 := by
    rw [show r = rad (sp x) from rtail x]
    exact mem_interior_disk.mp (defZ_pos.mp hx)
  have e : Collar.put (x 0) (r • w) = x := by
    rw [Collar.radius_smul_unit, Collar.put_tail]
  rw [← e]
  exact seed_radial pos hw (by rw [e]; exact ink.radial x hx.le hr)
    (fun X => ink.skew_zero _ X hw r hr hl)

omit [Hyp.API] [Collar.Theory] in
theorem prints {x : V 4} (hx : 0 ≤ Collar.z x) :
    WAction.dB Collar.z (FG.base ℝ) (seed a) x = 0 ∧
    curvature (seed a) x = Collar.z x • WCart.disk x (realW u x) := by
  simpa using seed_solves hx (ink.nice x) (no_source x) (ink.niceW x)
    (.of_forall ink.skew)
    (side_pos.mono fun _ hy => ink.alg hy.le)
    (side_pos.mono fun y hy => ink.derivative y hy.le)

variable [FG.Theory]

private theorem quiet (t) (w : V 3) (hw : w ⬝ᵥ w = 1) :
    Quiet (seed a) t w := by
  refine (quiet_seed hw (ink.nice _) (no_source _) (ink.niceW _)
    (.of_forall ink.skew)
    (side_pos.mono fun _ hy => ink.alg hy.le)
    (side_pos.mono fun y hy => ink.derivative y hy.le) ?_ ?_).1
  · exact Here.of_forall fun _ _ hv => ink.vanish _ (z_eq_zero.mpr (by simpa using hv))
  · have m : 9/10 < rad (sp (Collar.put t w)) := by
      rw [← rtail, Collar.tail_put, Collar.radius_unit hw]; norm_num
    have hr : ∀ᶠ y in side (Collar.put t w), 9/10 < rad (sp y) :=
      (tail_cont.continuousAt.eventually (lt_mem_nhds m)).filter_mono side_le
    filter_upwards [hr, side_pos] with y h hy
    exact ink.radial_seed y hy (by rwa [rtail])

theorem wallOrder (x : V 4) : OrderM 3 (seed a) x := by
  rw [← Collar.put_tail x]
  exact (Here.of_forall ink.quiet).order_quiet (ink.seedNice _)

end Ink

/-! ## Cost of the realization -/

private theorem eBound {b : Budget} {u : Hy Pulse} (hu : Ev (FieldFree u))
    (n : ℕ) (hn : ∀ y : Hy ESU, eNorm n u y ≲[b] 1) :
    eSup n (TT.pack u) ESU.half ≲[b] 1 := by
  let L := castR.comp packR
  obtain ⟨C, hC, hp, he⟩ := b.uniform (fun y : ESU => y ∈ ESU.half)
    (fun y => eNorm n u y) (fun _ => 1) (fun y _ => hn y)
  have e : Ev (0 ≤ eSup n (TT.pack u) ESU.half ∧
      eSup n (TT.pack u) ESU.half ≤ ‖L‖ * C) := by
    filter_upwards [hu, hp, he] with _ hu hp he
    refine ⟨frSup_nonneg, frSup_le (by positivity) fun y hy => ?_⟩
    rw [show TT.pack u = fun x => L (u x) from funext hu.pack]
    refine (ESU.isDFrame.frNorm_clm ((hu.wave.smooth y).of_le (order_infty n)) L).trans ?_
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) (norm_nonneg _)
    simpa using he y hy
  have hc : C ≲[b] 1 := b.bound_one.mpr hC
  aprice [e, hc]

private theorem firstInk [Echo.RealOps] [Echo.RealTheory] [TT.Theory]
    {b : Budget} {u : Hy Pulse} (hu : Ev (FieldFree u))
    (cost : ∀ n (y : Hy ESU), eNorm n u y ≲[b] 1) :
    ∃ a : Hy Leg, Ev (Ink u a) ∧ ∀ x, AllJetAt b 1 a x := by
  obtain ⟨C, -, prim⟩ := Echo.RealTheory.primitive
  obtain ⟨c, hc⟩ := ev_exists.mp (hu.mono fun h => prim _ h.freely)
  refine ⟨realForm ∘ c, ?_, fun x => AllJetAt.map realForm (fun n => ?_)⟩
  · filter_upwards [hu, hc] with _ h hb using ink_primitive h hb.1
  · refine JetAt.of_bound (B := C n * eSup (n+100) (TT.pack u) ESU.half) ?_ ?_
    · aprice [eBound hu _ (cost (n+100))]
    · exact hc.mono fun h => ⟨h.1.smooth.contDiffAt.of_le (order_infty _), h.2 _ _⟩

section

variable {b : Budget} {x : Hy (V 4)}

private theorem crush_jet {r : Hy ℝ} (hp : Ev (0 < r)) (hs : Ev (r ≤ 1))
    (hr : r⁻¹ ≲[b] 1) (hx : ‖x‖ ≲[b] 1) :
    AllJetAt b 1 (crush r) x := by
  have h : AllJetAt b 1 (bump r) x := by
    intro n
    obtain ⟨C, hC⟩ := bump_jet n
    refine JetAt.of_bound (B := r⁻¹^n * C) (by aprice [hr]) ?_
    filter_upwards [hp, hs] with _ hp hs using
      ⟨(bump_contDiff _).contDiffAt.of_le (order_infty _), hC _ hp hs _⟩
  have one : AllJetAt b 1 (fun _ => (1 : ℝ)) x := AllJetAt.const (by aprice [])
  exact ((one.sub h).smul (.id hx)).mono (by aprice [])

private theorem drag_jet {φ : Hy (V 4 → V 4)} {a : Hy Leg}
    (hf : AllJetAt b 1 φ x) (ha : AllJetAt b 1 a (φ x)) :
    AllJetAt b 1 (drag φ a) x := by
  apply AllJetAt.pi
  intro i
  simp only [drag, D_real]
  exact AllJetAt.sum (f := fun j y => fderiv ℝ (fun t => φ t j) y (Pi.single i 1) • a (φ y) j)
    fun j _ => (((hf.apply j).pd i).smul ((hf.comp_left ha).apply j)).mono (by aprice [])

private theorem mv_jet {m n : ℕ} {A : Hy (V 4 → Mat m n)} {v : Hy (V 4 → V n)}
    (hA : AllJetAt b 1 A x) (hv : AllJetAt b 1 v x) :
    AllJetAt b 1 (fun y => A y *ᵥ v y) x :=
  AllJetAt.pi fun i => AllJetAt.sum (A := 1) (s := Finset.univ)
    (f := fun j y => A y i j * v y j)
    fun j _ => (((hA.apply i).apply j).mul (hv.apply j)).mono (by aprice [])

private theorem seed_jet [Hyp.API] {a : Hy Leg} (ha : AllJetAt b 1 a x)
    (hx : Ev (‖x‖ ≤ 10)) :
    AllJetAt b 1 (seed a) x := by
  have hmem : Ev (x ∈ Metric.closedBall 0 10) := by simpa [Metric.mem_closedBall] using hx
  have n : AllJetAt b 1 Hyp.n x :=
    .of_compact (isCompact_closedBall _ _)
      (fun y _ => (niceV_real.mp (Hyp.nice_n y)).contDiffAt) hmem
  have d : AllJetAt b 1 (fun y => (Hyp.dn y)ᵀ) x :=
    .of_compact (isCompact_closedBall _ _)
      (fun y _ => (niceM_real.mp (Hyp.nice_dn y).transpose).contDiffAt) hmem
  have j i : AllJetAt b 1 (fun y => WCart.pitch y (a y i)) x :=
    mv_jet d (mv_jet (ha.apply i) n)
  exact AllJetAt.pi fun i => AllJetAt.pi fun k => ((j i).apply k).add ((j k).apply i)

end

/-! ## Linear combinations -/

section

private theorem alg_add {v w : R4 ℝ} (h : IsW v) (g : IsW w) : IsW (v + w) where
  skew₁ i j k l := by simp only [Pi.add_apply]; rw [h.skew₁ i, g.skew₁ i]; ring
  skew₂ i j k l := by simp only [Pi.add_apply]; rw [h.skew₂ i j k, g.skew₂ i j k]; ring
  swap i j k l := by simp only [Pi.add_apply]; rw [h.swap i, g.swap i]
  cyclic i j k l := by
    simp only [Pi.add_apply]
    linear_combination h.cyclic i j k l + g.cyclic i j k l
  trace j l := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    linear_combination h.trace j l + g.trace j l

private theorem alg_smul {v : R4 ℝ} (h : IsW v) (c : ℝ) : IsW (c • v) where
  skew₁ i j k l := by simp only [Pi.smul_apply]; rw [h.skew₁ i, smul_neg]
  skew₂ i j k l := by simp only [Pi.smul_apply]; rw [h.skew₂ i j k, smul_neg]
  swap i j k l := by simp only [Pi.smul_apply]; rw [h.swap i]
  cyclic i j k l := by simp only [Pi.smul_apply, ← smul_add, h.cyclic, smul_zero]
  trace j l := by
    simp only [Pi.smul_apply, ← Finset.smul_sum]
    rw [← smul_neg, ← smul_add, h.trace, smul_zero]

variable {u v : Pulse} {a b : Leg}

theorem Ink.zero : Ink 0 0 where
  niceW _ _ _ _ _ := by simp [realW]; exact nice_const _
  alg _ := by simp only [realW, Pi.zero_apply, map_zero]; constructor <;> simp
  smooth := contDiff_const
  skew _ _ := by simp [Skew]
  derivative _ _ := by
    ext; simp [realW, d1, d0, Ext.EE.Spot.dm, D_const]
  vanish _ _ := rfl
  radial _ _ _ := by simp [WCart.Radial, eval1]

theorem Ink.add (h : Ink u a) (g : Ink v b) : Ink (u+v) (a+b) where
  niceW x i j k l := by
    simp only [realW, Pi.add_apply, map_add]
    exact (h.niceW x i j k l).add (g.niceW x i j k l)
  alg hx := by rw [realW, Pi.add_apply, map_add]; exact alg_add (h.alg hx) (g.alg hx)
  smooth := h.smooth.add g.smooth
  skew x i := by
    unfold Skew
    rw [Pi.add_apply, Pi.add_apply, transpose_add, h.skew x, g.skew x, neg_add]
  derivative x hx := by
    have e := fluxAt_add x 0 0 (realW u x) (realW v x)
    rw [zero_add, ← h.derivative x hx, ← g.derivative x hx] at e
    rw [realW, Pi.add_apply, map_add]
    refine Eq.trans ?_ e.symm
    ext i j k l
    simp only [d1, d0, Ext.EE.Spot.dm, Pi.add_apply, Matrix.add_apply, Matrix.sub_apply, of_apply]
    rw [D_add (h.nice x j k l) (g.nice x j k l), D_add (h.nice x i k l) (g.nice x i k l)]
    abel
  vanish x hx := by simp [h.vanish x hx, g.vanish x hx]
  radial x hx hr := by
    simp only [WCart.Radial, eval1, Pi.add_apply, smul_add, Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (h.radial x hx hr) (g.radial x hx hr)).trans (zero_add _)

theorem Ink.smul (h : Ink u a) (c : ℝ) : Ink (c • u) (c • a) where
  niceW x i j k l := by
    simp only [realW, Pi.smul_apply, map_smul]
    exact (nice_const c).mul (h.niceW x i j k l)
  alg hx := by rw [realW, Pi.smul_apply, map_smul]; exact alg_smul (h.alg hx) c
  smooth := contDiff_const.smul h.smooth
  skew x i := by
    unfold Skew
    rw [Pi.smul_apply, Pi.smul_apply, transpose_smul, h.skew x, smul_neg]
  derivative x hx := by
    have e := fluxAt_smul x c 0 (realW u x)
    rw [smul_zero, ← h.derivative x hx] at e
    rw [realW, Pi.smul_apply, map_smul]
    refine Eq.trans ?_ e.symm
    ext i j k l
    simp only [d1, d0, Ext.EE.Spot.dm, Pi.smul_apply, Matrix.smul_apply, Matrix.sub_apply,
      of_apply, smul_eq_mul]
    rw [D_mul (nice_const c) (h.nice x j k l), D_mul (nice_const c) (h.nice x i k l)]
    simp [D_const, mul_sub]
  vanish x hx := by simp [h.vanish x hx]
  radial x hx hr := by
    have e := h.radial x hx hr
    unfold WCart.Radial eval1 at *
    simp only [Pi.smul_apply]
    rw [show (0 : Hyp.M5 ℝ) = c • _ from (smul_zero c).symm, ← e, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ c _

end

def seedMap : Leg →ₗ[ℝ] FG.Disk ℝ ℝ where
  toFun := seed
  map_add' _ _ := funext fun _ => seedAt_add ..
  map_smul' _ _ := funext fun _ => seedAt_smul ..

/-! ## Realization -/

open Soft
open scoped Price

variable [Request] [Design]

@[local price_def] def innerRadius [Moment] : ℝ := r0 ^ (0.9 : ℝ)

variable [Scene] [Years.Dial] [Beacons]

abbrev Lamp := Slice × Pulse × Leg

/-- Compatibility and prices for one realized signal. The printed field is
`seed a` for the last component `a`. -/
structure Emboss (p : Hy ℝ) (q : Hy Axle) (s : Hy Lamp) : Prop where
  slice : Ev (TT.slice r0 s.2.1 = s.1)
  aim : Aimed p s.1 q
  ink : Ev (Ink s.2.1 s.2.2)
  inner : Ev (∀ x, rad x < innerRadius → seed s.2.2 x = 0)
  cost (x : Hy (V 4)) : Ev (‖x‖ ≤ 10) → AllJetAt b0 p (seed s.2.2) x

attribute [local price_def] radius

theorem emboss [Sparse] [BeaconsOK]
    [Echo.RealOps] [Echo.RealTheory] [TT.Theory] [Collar.Theory] [Hyp.API]
    (a : Axle) : ∃ s, Emboss 1 a s := by
  obtain ⟨f, u, s⟩ := find_signal a
  obtain ⟨c, hc, cc⟩ := firstInk s.free s.cost
  have pos : Ev (0 < innerRadius) := by price []
  refine ⟨(f, u, drag (crush innerRadius) c), s.slice, s.aimed, ?_, ?_, ?_⟩
  · have h : Ev (2 * innerRadius ≤ 1/4 ∧
        6 * innerRadius + |r0| < radius / 2) := by price []
    filter_upwards [pos, h, s.zero, hc] with _ pos h zero hc
    refine hc.drag pos h.1 fun p hp => zero p ?_
    change |p.1-r0| + ESU.chi p < _
    linarith [abs_sub (p.1) r0]
  · filter_upwards [pos] with _ pos x hx
    rw [seed, crush_dark pos hx, seedAt_zero]
  · intro x hx
    exact seed_jet (drag_jet
      (crush_jet pos (by price []) (by price []) (by aprice [hx])) (cc _)) hx

theorem Emboss.zero {p} : Emboss p 0 0 where
  slice := .of_forall rfl
  aim := .zero
  ink := .of_forall Ink.zero
  inner := .of_forall (fun x _ => seedAt_zero x)
  cost x _ := by
    change AllJetAt _ _ (seedMap 0) _
    simp only [map_zero]
    exact .zero

variable {p p' : Hy ℝ} {q q' : Hy Axle} {s s' : Hy Lamp}

theorem Emboss.add (h : Emboss p q s) (g : Emboss p q' s') :
    Emboss p (q+q') (s+s') where
  slice := by
    filter_upwards [h.slice, g.slice] with _ h g using congrArg₂ (· + ·) h g
  aim := h.aim.add g.aim
  ink := by
    filter_upwards [h.ink, g.ink] with _ h g using h.add g
  inner := by
    filter_upwards [h.inner, g.inner] with _ h g x hx
    exact (seedAt_add ..).trans ((congrArg₂ (· + ·) (h x hx) (g x hx)).trans (zero_add _))
  cost x hx := by
    change AllJetAt _ _ (seedMap (_ + _)) _
    simp only [map_add]
    exact (h.cost x hx).add (g.cost x hx)

theorem Emboss.smul (h : Emboss p q s) (c : Hy ℝ) (hc : c * p ≲ p') :
    Emboss p' (c • q) (c • s) where
  slice := h.slice.mono fun he => congrArg (c • ·) he
  aim := h.aim.smul c hc
  ink := h.ink.mono fun h => h.smul c
  inner := h.inner.mono fun h x hx =>
    (seedAt_smul ..).trans ((congrArg (c • ·) (h x hx)).trans (smul_zero _))
  cost x hx := by
    change AllJetAt _ _ (seedMap (c • _)) _
    simp only [map_smul]
    exact (AllJetAt.smul (A := c) (.const (by aprice [])) (h.cost x hx)).mono (by aprice [hc])

theorem lamps [Sparse] [BeaconsOK]
    [Echo.RealOps] [Echo.RealTheory] [TT.Theory] [Collar.Theory] [Hyp.API] :
    ∃ L : Hy (Axle →ₗ[ℝ] Lamp), ∀ q : Hy Axle, Emboss ‖q‖ q (L q) := by
  classical
  let b := Module.finBasis ℝ Axle
  choose a ha using fun i => emboss (b i)
  refine ⟨b.constr ℝ (fun i => a i), fun q => ?_⟩
  have sum (S : Finset _) :
      Emboss ‖q‖ (∑ i ∈ S, b.repr q i • b i) (∑ i ∈ S, b.repr q i • a i) := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .zero
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      refine Emboss.add ((ha i).smul _ ?_) ih
      let c := (b.coord i).toContinuousLinearMap
      have h : Ev (|b.repr q i| ≤ ‖c‖ * ‖q‖) := .of_forall (c.le_opNorm _)
      aprice [h]
  have e := sum Finset.univ
  simp only [b.sum_repr] at e
  simp only [Module.Basis.constr_apply_fintype, Module.Basis.equivFun_apply]
  exact e

end

section

open Ultra Real _root_.Matrix _root_.Filter Cal WCart Soft Soft.Geo Ext
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Disk pencil -/

section
open Ext.EE Ext.EE.Spot

local notation "phys" => WAction.phys defZ

variable {x : V 4} {u : Pulse} {a : Leg}

def errPhys (g : Tensor) (x : V 4) :=
  Spot.ricci g x + (3 : ℝ) • g x

def stroke (a : Leg) (t : ℝ) := phys bg + t • phys (seed a)

def stain (a : Leg) (t : ℝ) (x : V 4) := (defZ x ^ 2)⁻¹ • errPhys (stroke a t) x

private theorem stroke_zero (a : Leg) : stroke a 0 = phys bg := by simp [stroke]

private theorem stroke_eq (a : Leg) (t) :
    Skin.disk.physical (bg + t • seed a) = stroke a t := by
  funext y
  simp only [Skin.physical, Pi.add_apply, Pi.smul_apply]
  rw [smul_add, smul_comm _ t]
  rfl

private theorem stroke_deriv (a : Leg) (x : V 4) :
    HasDerivAt (fun t => stroke a t x) (phys (seed a) x) 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const
    (phys (seed a) x)).const_add (phys bg x)

private theorem stroke_dot (a : Leg) :
    (fun y => dotM (fun s => stroke a s y) 0) = phys (seed a) := by
  funext y
  have h : ContDiff ℝ ∞ (fun s => stroke a s y) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  rw [dotM_real (niceAtM_real.mpr (.of_contDiff h))]
  exact (stroke_deriv _ _).deriv

variable [Collar.Theory]

private theorem hz (x) : nice defZ x := Collar.nice_z x

private theorem bg_metric (x) : IsMetricAt bg x :=
  FG.metric_base (E := ℝ) (x := x)

private theorem bg_phys (hx : 0 < defZ x) : IsMetricAt (phys bg) x :=
  WAction.metric_phys (hz x) hx.ne' (bg_metric _)

private theorem stroke_det (a : Leg) (hx : 0 < defZ x) :
    (stroke a 0 x).det ≠ 0 := by
  rw [stroke_zero]
  exact (bg_phys hx).det_ne

variable [Geo.Theory]

private theorem err_empty (hx : 0 < defZ x) : errPhys (phys bg) x = 0 := by
  have h := Skin.disk.fits_bg (x := x) (Set.mem_univ _)
  have e := h.euler.self_of_nhds hx
  rw [errPhys, ricci_real (bg_phys hx).nice (bg_phys hx).det_ne]
  exact e.trans (smul_zero _)

theorem stain_zero (a : Leg) (hx : 0 < defZ x) : stain a 0 x = 0 := by
  rw [stain, stroke_zero, err_empty hx, smul_zero]

variable [Hyp.API] (ink : Ink u a)
include ink

omit [Geo.Theory] in
private theorem Ink.stroke_nice (hx : 0 < defZ x) (t) :
    niceJointM (stroke a) t x := by
  rw [niceJointM_real]
  have b := niceM_real.mp (bg_phys hx).nice
  have v := niceM_real.mp (WAction.nice_phys (hz x) hx.ne' (ink.seedNice x))
  filter_upwards [continuous_snd.continuousAt.eventually (show ∀ᶠ y in 𝓝 (t,x).2,
      _ from b), continuous_snd.continuousAt.eventually v] with q b v
  exact (b.comp q contDiffAt_snd).add (contDiffAt_fst.smul (v.comp q contDiffAt_snd))

theorem Ink.diskPencil (hx : 0 < defZ x) :
    Skin.disk.Pencil bg (seed a) (stain a) x where
  mem := Set.mem_univ _
  smooth := (niceM_real.mp (bg_metric _).nice).contDiffAt
  var := ink.printSmooth.contDiffAt
  near := Skin.disk.near_bg (Set.mem_univ _)
  symm := .of_forall (fun y _ => ⟨(bg_metric y).isSymm, seed_symm ..⟩)
  resid := by
    have g := ink.stroke_nice hx 0
    have r := niceJoint_ricci g (stroke_det a hx)
    have z : ContDiffAt ℝ ∞ (fun q : ℝ × V 4 => defZ q.2) (0,x) :=
      (hz x).smoothNear.contDiffAt.comp ((0:ℝ),x) contDiffAt_snd
    exact ((z.pow 2).inv (pow_ne_zero _ hx.ne')).smul
      ((niceJointM_real.mp r).contDiffAt.add
        ((contDiffAt_const (c := (3 : ℝ))).smul (niceJointM_real.mp g).contDiffAt))
  euler := by
    have h := (niceJointM_real.mp (ink.stroke_nice hx 0)).contDiffAt.continuousAt
    have hc : ContinuousAt (fun q : ℝ × V 4 => (stroke a q.1 q.2).det) (0,x) :=
      continuous_id.matrix_det.continuousAt.comp h
    filter_upwards [hc.eventually_ne (stroke_det a hx)] with q hq hy
    rw [Skin.Euler, stroke_eq, ← ricci_real (ink.stroke_nice hy q.1).space hq, stain]
    exact (smul_inv_smul₀ (pow_ne_zero _ hy.ne') _).symm

variable [WAction.Theory] [FluxTheory]

private theorem Ink.linErr (hx : 0 < defZ x) :
    Spot.linRicci (phys bg) (phys (seed a)) x + (3 : ℝ) • phys (seed a) x = 0 := by
  have hd := Fintype.card_fin 4
  have h : WAction.dB defZ bg (seed a) x = 0 := (ink.prints hx.le).1
  rw [(WAction.Theory.interior hd (hz x) (bg_metric x) hx.ne').phys_dB (ink.seedNice _),
    smul_eq_zero] at h
  have e := h.resolve_left (pow_ne_zero _ hx.ne')
  have met := (bg_phys hx).isMetric
  have vac : Spot.ricci (phys bg) x = (-3 : ℝ) • phys bg x := by
    rw [neg_smul, ← add_eq_zero_iff_eq_neg]
    exact err_empty hx
  rw [Spot.linEinstein, met.linEinstein_vac hd vac, met.rev_zero_iff hd,
    neg_smul, sub_neg_eq_add] at e
  exact e

theorem Ink.deriv_stain (hx : 0 < defZ x) :
    HasDerivAt (fun t => stain a t x) 0 0 := by
  have g := ink.stroke_nice hx 0
  have d := stroke_det a hx
  have r := (niceJoint_ricci g d).time
  have e := ((niceAtM_real.mp r).contDiffAt.differentiableAt (by simp)).hasDerivAt
  rw [← dotM_real r, dot_ricci g d, stroke_dot, stroke_zero] at e
  have e' := e.add ((stroke_deriv a x).const_smul (3 : ℝ))
  rw [ink.linErr hx] at e'
  simpa only [smul_zero] using! e'.const_smul ((defZ x ^ 2)⁻¹)

theorem Ink.disk_eye [Witness] (hx : 0 < defZ x) :
    (Skin.disk.lin bg (seed a) (Skin.disk.showP x)).F = eye (u (Skin.disk.showP x)) := by
  rw [eye_eq]
  apply Witness.disk (ink.diskPencil hx) hx (stain_zero a hx) (ink.deriv_stain hx)
  exact (ink.prints hx.le).2

end

/-! ## Polar transfer -/

def page (a : Leg) : Tensor :=
  Skin.polar.read .disk (seed a)

def knuckle (x : V 4) : Mat 4 4 →L[ℝ] Mat 4 4 :=
  let L : Mat 4 4 →ₗ[ℝ] Mat 4 4 :=
    { toFun := fun g => SmoothBranching.pull g (jacmat polarToDisk x)
      map_add' := by intros; simp [SmoothBranching.pull, Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp [SmoothBranching.pull] }
  L.toContinuousLinearMap

theorem page_knuckle (a) (x) : page a x = knuckle x (seedMap a (polarToDisk x)) := rfl

def pageMap : Leg →ₗ[ℝ] Tensor where
  toFun := page
  map_add' a b := by funext; simp [page_knuckle]
  map_smul' r a := by funext; simp [page_knuckle]

section
variable {x : V 4} {u : Pulse} {a : Leg}

private theorem source (hx : rad (sp x) ≤ π/2) : x ∈ polarToDisk.source :=
  mem_polarToDisk.mpr (hx.trans_lt (half_lt_self pi_pos))

private theorem jac_cd (hx : x ∈ polarToDisk.source) :
    ContDiffAt ℝ ∞ (jacmat polarToDisk) x :=
  (contDiffAt_polarToDisk (k := ∞) hx).jacmat (by simp)

theorem Ink.page_cd [Hyp.API] (ink : Ink u a) (hx : x ∈ polarToDisk.source) :
    ContDiffAt ℝ ∞ (page a) x := by
  have s := ink.printSmooth.contDiffAt.comp x (contDiffAt_polarToDisk hx)
  have j := jac_cd hx
  exact (j.matrix_transpose.matrix_mul s).matrix_mul j

theorem Ink.tensor [Hyp.API] (ink : Ink u a) (hx : x ∈ polarToDisk.source) :
    IsTensor (page a) x where
  smooth := by
    filter_upwards [polarToDisk.open_source.mem_nhds hx] with y h using ink.page_cd h
  symm := .of_forall (fun y => (seed_symm _ _).pull _)

private theorem physical_germ (hx : x ∈ polarToDisk.source) (g : Tensor) :
    Canvas.phys 1 (Canvas.emptyMetric + g) =ᶠ[𝓝 x]
      Skin.polar.physical (Skin.polar.read .disk bg + g) := by
  filter_upwards [polarToDisk.open_source.mem_nhds hx] with y hy
  rw [Canvas.phys, Pi.add_apply, ← pullback_polarToDisk hy]
  rfl

variable [Geo.Theory] [Collar.Theory] [Hyp.API] [WAction.Theory] [FluxTheory]

theorem Ink.deriv_err (ink : Ink u a) (hx : rad (sp x) < π/2) :
    HasDerivAt (fun t : ℝ => err (Canvas.emptyMetric + t • page a) x) 0 0 := by
  have hs := source hx.le
  have hcos := cos_pos_of_mem_Ioo
    (show rad (sp x) ∈ Set.Ioo (-(π/2)) (π/2) from
      ⟨(neg_neg_of_pos pi_div_two_pos).trans_le (rad_nonneg _), hx⟩)
  have hz : 0 < Skin.polar.z x := by simpa [Skin.z, Canvas.factor] using hcos
  have hd : 0 < defZ (polarToDisk x) := by rwa [defZ_polarToDisk hs]
  have p := Skin.polar.pencil_read .disk (x := x)
    (mem_polarToDisk.mp hs) (ink.diskPencil hd)
  have d := ((knuckle x).hasFDerivAt.comp_hasDerivAt _ (ink.deriv_stain hd)).const_smul
    (Skin.polar.z x ^ 2)
  rw [map_zero, smul_zero] at d
  apply d.congr_of_eventuallyEq
  have t : ContinuousAt (fun t : ℝ => (t,x)) 0 := by fun_prop
  filter_upwards [t.eventually p.euler] with t hp
  rw [err, Coord.ricci_congr (physical_germ hs _), (physical_germ hs _).eq_of_nhds]
  exact hp hz

theorem Ink.page_eye [Atlas] [Witness] (ink : Ink u a) {p : ESU} (hp : 0 < ESU.z p) :
    (Skin.polar.lin Skin.polar.bg (page a) p).F = eye (u p) := by
  have hp' : ESU.z p ≠ -1 := by linarith
  have c := Skin.disk.at_back hp'
  have hz : 0 < defZ (Skin.disk.back p) := hp.trans_eq c.z.symm
  have e := ink.disk_eye hz
  rw [c.showP] at e
  rw [← e]
  unfold Skin.lin dlift
  refine congrArg (fun f : ℝ → Action.Phase => (deriv f 0).F) ?_
  funext t
  apply Theory.lift_congr
  have op : IsOpen {q | ESU.z q ≠ -1} := Skin.disk.source ▸ Skin.disk.chart.open_source
  filter_upwards [op.mem_nhds hp'] with q hq
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    Skin.polar.framed_bg hq, page, Skin.polar.framed_read _ _ hq]
  rw [← Skin.disk.framed_bg hq]
  rfl

variable [FG.Theory]

omit [Geo.Theory] [WAction.Theory] in
theorem Ink.page_wall (ink : Ink u a) (hx : rad (sp x) = π/2) :
    jnorm 2 (page a) x = 0 := by
  have hs := source hx.le
  have cd := contDiffAt_polarToDisk (k := ∞) hs
  have v : JOrder 1 (defZ ∘ polarToDisk) x := by
    apply JOrder.of_val ((hz _).smoothNear.contDiffAt.comp x cd)
    rw [Function.comp_apply, defZ_polarToDisk hs, hx, cos_pi_div_two]
  let f y := knuckle y (FG.stripM 3 (seed a) (polarToDisk y))
  have s := ink.wallOrder (polarToDisk x)
  have g : ContDiffAt ℝ ∞ f x := by
    have j := jac_cd hs
    have u := (niceM_real.mp s.strip).contDiffAt.comp x cd
    exact (j.matrix_transpose.matrix_mul u).matrix_mul j
  have o : JOrder 3 (page a) x := by
    apply ((v.pow 3).smul (.of_cd g)).congr
    filter_upwards [cd.continuousAt.eventually s.eqn] with y hy
    change knuckle y (seed a (polarToDisk y)) = _
    rw [hy, map_smul]
    rfl
  exact o.jnorm_eq (by decide)

theorem Ink.pencil (ink : Ink u a) (hx : rad (sp x) ≤ π/2) :
    Pencil (page a) x :=
  ⟨ink.tensor (source hx), ink.page_wall, ink.deriv_err⟩

end

/-! ## Price and blackout -/

private theorem tan_bound {x : V 4} (hx : rad (sp x) ≤ π/2) :
    rad (sp (polarToDisk x)) ≤ rad (sp x) := by
  rw [polarToDisk_formula, sp_tx, rad_smul]
  apply mul_le_of_le_one_left (rad_nonneg _)
  have g := rad_nonneg (sp x)
  have h : 0 ≤ cos (rad (sp x)) :=
    cos_nonneg_of_mem_Icc ⟨(neg_neg_of_pos pi_div_two_pos).le.trans g, hx⟩
  rw [abs_mul, abs_inv, abs_of_nonneg (add_nonneg zero_le_one h)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by linarith))).trans (abs_sinc_le_one _)

private theorem rad_le (x : V 4) : rad x ≤ |x 0| + rad (sp x) := by
  nlinarith [rad_split x, rad_nonneg (sp x), sq_abs (x 0), abs_nonneg (x 0)]

private theorem disk_le {x : V 4} (hx : rad (sp x) ≤ π/2) :
    rad (polarToDisk x) ≤ |x 0| + rad (sp x) :=
  (rad_le _).trans (add_le_add (by rw [polarToDisk_formula, tx_zero]) (tan_bound hx))

private theorem mmul_price {b : Budget} {P Q : Hy ℝ} {f g : Hy Tensor} {x : Hy (V 4)}
    (hf : AllJetAt b P f x) (hg : AllJetAt b Q g x) :
    AllJetAt b (P * Q) (fun y => f y * g y) x :=
  AllJetAt.pi fun i => AllJetAt.pi fun j =>
    AllJetAt.sum (f := fun k y => f y i k * g y k j) (s := Finset.univ)
      fun k _ => ((hf.apply i).apply k).mul ((hg.apply k).apply j)

open scoped Price

variable [Request] [Design] [Scene] [Years.Dial] [Beacons] [Sparse]

theorem Emboss.page_price {p q s} (h : Emboss p q s) (x : Hy (V 4))
    (hx : Ev (x ∈ lightRegion)) : AllJetAt b0 p (page s.2.2) x := by
  let K := Metric.closedBall (0 : V 4) 10 ∩ {x | rad (sp x) ≤ π/2}
  have hc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le (continuous_rad.comp continuous_sp) continuous_const)
  have small : Ev (100 * r0 ≤ 1) := by price []
  have mem : Ev (x ∈ K ∧ ‖polarToDisk x‖ ≤ 10) := by
    filter_upwards [small, hx] with _ small hx
    have d : |x 0| + rad (sp x) ≤ 10 := by linarith [hx.1, hx.2, pi_le_four]
    refine ⟨⟨?_, hx.2⟩, (norm_le_rad _).trans ((disk_le hx.2).trans d)⟩
    exact mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans ((rad_le _).trans d))
  have f : AllJetAt b0 1 polarToDisk x :=
    .of_compact hc (fun y hy => contDiffAt_polarToDisk (source hy.2)) mem.left
  have g := f.comp_left (h.cost _ mem.right)
  have j : AllJetAt b0 1 (jacmat polarToDisk) x :=
    .of_compact hc (fun y hy => jac_cd (source hy.2)) mem.left
  have jt : AllJetAt b0 1 (fun y => (jacmat polarToDisk y)ᵀ) x :=
    .of_compact hc (fun y hy => (jac_cd (source hy.2)).matrix_transpose) mem.left
  exact (mmul_price (mmul_price jt g) j).mono (by aprice [])

theorem Emboss.page_inner {p q s} (h : Emboss p q s) :
    Ev (∀ x ∈ lightRegion, rad (sp x) ≤ 10 ^ 4 * r0 →
      page s.2.2 =ᶠ[𝓝 x] 0) := by
  have e : Ev (100*r0 + 10^4*r0 < innerRadius) := by unfold innerRadius; price []
  filter_upwards [e, h.inner] with _ e hi x hx hr
  have d : rad (polarToDisk x) < innerRadius :=
    (disk_le hx.2).trans_lt ((add_le_add hx.1 hr).trans_lt e)
  have c := continuous_rad.continuousAt.comp (polarToDisk.continuousAt (source hx.2))
  filter_upwards [c.eventually (gt_mem_nhds d)] with y hy
  change knuckle y (seed s.2.2 (polarToDisk y)) = 0
  rw [hi _ hy, map_zero]

/-! ## The knobs -/

variable [BeaconsOK] [Echo.RealOps] [Echo.RealTheory]
  [TT.Theory] [Collar.Theory] [Hyp.API]

/-- A choice of signals and primitives. -/
def chosen : Hy (Axle →ₗ[ℝ] Lamp) := lamps.choose

theorem chosen_spec (a : Hy Axle) : Emboss ‖a‖ a (chosen a) :=
  lamps.choose_spec a

@[instance_reducible] def provideLight : Motives := ⟨fun a => pageMap (chosen a).2.2⟩

attribute [local instance] provideLight

theorem provideBase : LightBase where
  add := by
    apply Ev.of_forall
    intro _ a b
    change pageMap (chosen _).2.2 = _
    rw [map_add, Prod.snd_add, Prod.snd_add, map_add]
    rfl
  smul := by
    apply Ev.of_forall
    intro _ r a
    change pageMap (chosen _).2.2 = _
    rw [map_smul, Prod.smul_snd, Prod.smul_snd, map_smul]
    rfl
  smooth := by
    refine ev_forall.mpr fun a => ?_
    filter_upwards [(chosen_spec a).ink] with _ ink x hx
    exact (ink.tensor (source hx.2)).smooth
  inner := ev_forall.mpr fun a => (chosen_spec a).page_inner
  price a := (chosen_spec a).page_price _

variable [Geo.Theory] [WAction.Theory] [FluxTheory]

theorem provideWall [FG.Theory] : LightWall where
  pencil := by
    refine ev_forall.mpr fun a => ?_
    filter_upwards [(chosen_spec a).ink] with _ ink x _ hx
    exact ink.pencil hx

variable [Atlas] [Witness]

theorem shown (a : Hy Axle) :
    Ev (shows (chosen a).1 (fun q => (Skin.polar.lin Skin.polar.bg (light a) (r0, q)).F)) := by
  filter_upwards [(chosen_spec a).ink, (chosen_spec a).slice] with _ ink e
  rw [← e]
  exact fun q hq => ink.page_eye (p := (r0,q)) hq

theorem provideSpot : LightSpot where
  close := ev_forall.mpr fun a => ((chosen_spec a).aim.quality (shown a)).left
  tail := ev_forall.mpr fun a => ((chosen_spec a).aim.quality (shown a)).right

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Launch.WC.Light.provideLight
  SmoothBranching.ADS.Launch.WC.Light.provideBase
  SmoothBranching.ADS.Launch.WC.Light.provideWall
  SmoothBranching.ADS.Launch.WC.Light.provideSpot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Light
