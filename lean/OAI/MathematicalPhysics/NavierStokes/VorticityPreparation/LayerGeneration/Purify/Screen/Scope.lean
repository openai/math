module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.LinearAlgebraOfOpticalDepths
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Glass
public import OAI.Analysis.VectorCalculus.Adjugate
public import OAI.Analysis.Calculus.JetBounds.Derivative
public import OAI.Analysis.VectorCalculus.DifferentialOperators
public import OAI.Analysis.VectorCalculus.DifferentialForms
import OAI.Analysis.VectorCalculus.Pullback
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.FlatCoordinates

/-! # Calculus of the purifier work patch

* `Screen.D`: Jacobian of placement w.r.t. *cell* coordinates.
* `lower`, `lift`: from cell to stretched (a.k.a. physical-approximation)
  coordinates and back.
* `Screen.R`: Jacobian w.r.t. stretched coordinates (so order 1 both ways).
* `Shot`: uniform jets in the stretched coordinates.

`Regular` gives smoothness of placement and fixes its volume element;
`View` gives `Shot` bounds for `R` and its inverse. Derive stretched jet
bounds on the diffusivity frame `Y` (`shot_Y`) and compositions with
placement (`shot_comp`); also pass from stretched to unstretched jets,
and pay for unstretched derivatives at the stretched scales. At a given
time, using no further hypotheses here.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric Filter _root_.MeasureTheory
open scoped Topology ContDiff FastVector

namespace VorticityPreparation.LayerGeneration.Purify.Screen

open LocalizedVorticity.Lens

/-- Convert cell variations to stretched variations; inverse of `lift`. -/
def lower (h : ℝ) (q : Depth) := h • q.normalize

variable {h : ℝ} {q : Depth}

lemma lower_mul (hh : 0 < h) (hq : q.Ordered) :
    lower h q * lift h q = 1 := by
  apply ContinuousLinearMap.ext; intro x
  rw [mul_apply_eq_comp, lower, lift, smul_apply, smul_apply, map_smul, hq.normalize_stretch_apply,
    smul_smul, mul_inv_cancel₀ hh.ne', one_smul]; rfl

lemma lift_mul (hh : 0 < h) (hq : q.Ordered) :
    lift h q * lower h q = 1 := by
  apply ContinuousLinearMap.ext; intro x
  rw [mul_apply_eq_comp, lift, lower, smul_apply, smul_apply, map_smul, hq.stretch_normalize_apply,
    smul_smul, inv_mul_cancel₀ hh.ne', one_smul]; rfl

lemma lower_lift (hh : 0 < h) (hq : q.Ordered) (v) :
    lower h q (lift h q v) = v := by rw [← mul_apply_eq_comp, lower_mul hh hq]; rfl

lemma lift_lower (hh : 0 < h) (hq : q.Ordered) (v) :
    lift h q (lower h q v) = v := by rw [← mul_apply_eq_comp, lift_mul hh hq]; rfl

lemma norm_lower (hh : 0 < h) (hq : q.Ordered) :
    ‖lower h q‖ ≤ h * q.m := by
  rw [lower, norm_smul, Real.norm_of_nonneg hh.le]
  exact mul_le_mul_of_nonneg_left hq.norm_normalize hh.le

lemma norm_lift (hh : 0 < h) (hq : q.Ordered) :
    ‖lift h q‖ ≤ (h * q.d)⁻¹ := by
  rw [lift, norm_smul, Real.norm_of_nonneg (by positivity), mul_inv]
  exact mul_le_mul_of_nonneg_left hq.norm_stretch (by positivity)

lemma lower_aim (i) :
    lower h q (aim q.axes i) = (h * q.scale i) • unitVec i := by
  rw [lower, aim, smul_apply, q.normalize_eq, LinearIsometryEquiv.symm_apply_apply,
    matDiag_unitVec, smul_smul]

lemma lift_aim (i) :
    lift h q (unitVec i) = (h * q.scale i)⁻¹ • aim q.axes i := by
  rw [lift, smul_apply, q.stretch_unitVec, smul_smul, mul_inv, aim]

lemma lift_det_ne (hh : 0 < h) (hq : q.Ordered) : (lift h q).det ≠ 0 := by
  intro he
  have hd := mat_det_mul (lower h q) (lift h q)
  rw [lower_mul hh hq, he, mul_zero, mat_det_one] at hd
  exact one_ne_zero hd

lemma inverse_D (hh : 0 < h) (hq : q.Ordered) {S : Screen} {F : Motion} {t}
    (X) : (S.D F t X).inverse = lift h q * (S.R h q F t X).inverse := by
  rw [R, mat_inverse_mul_rev, ← mul_assoc, mat_mul_inverse (lift_det_ne hh hq), one_mul]

variable {p : TierBudgets} {S : Screen}

/-- Smooth placement on a cell domain, with fixed reference volume element. -/
structure Regular (S : Screen) (h : ℝ) : Prop where
  pos : 0 < h
  domain : IsOpen S.dom
  smooth : ContDiffOn ℝ ∞ S.label S.dom
  det {X} (hX : X ∈ S.dom) : (fderiv ℝ S.label X).det = h ^ 3

lemma regular_cart_aux (hh : 0 < h) {U : Set R3} (hU : IsOpen U) :
    Regular ⟨U, (h • ·)⟩ h where
  pos := hh
  domain := hU
  smooth := contDiffOn_id.const_smul _
  det {X} _ := by
    have hd : HasFDerivAt (fun x => h • x) (h • (1 : Mat 3 3)) X :=
      (h • (1 : Mat 3 3)).hasFDerivAt
    rw [show (mk U _).label = (fun x => h • x) from rfl, hd.fderiv,
      mat_det_smul, mat_det_one, mul_one]

lemma regular_cart (p : TierBudgets) (hh : 0 < h) : (cart p h).Regular h :=
  regular_cart_aux hh isOpen_ball

namespace Regular

variable (r : S.Regular h) (F : Motion) (t : ℝ)
include r

lemma smooth_place : ContDiffOn ℝ ∞ (S.place F t) S.dom :=
  (F.smooth_at t).comp_contDiffOn r.smooth

lemma diff_label : DifferentiableOn ℝ S.label S.dom :=
  r.smooth.differentiableOn (by simp)

lemma D_eq {X} (hX : X ∈ S.dom) :
    S.D F t X = F.D t (S.label X) * fderiv ℝ S.label X :=
  fderiv_comp _ (F.diff _ _) (r.diff_label.differentiableAt (r.domain.mem_nhds hX))

lemma det_D {X} (hX : X ∈ S.dom) : (S.D F t X).det = h ^ 3 := by
  rw [r.D_eq F t hX, mat_det_mul, F.det_D, r.det hX, one_mul]

lemma det_ne {X} (hX : X ∈ S.dom) : (S.D F t X).det ≠ 0 := by
  rw [r.det_D F t hX]; exact pow_ne_zero _ r.pos.ne'

lemma pullTwo_eq (f : R3 → R3) {X} (hX : X ∈ S.dom) :
    pullTwo (S.place F t) f X =
      h ^ 3 • (S.D F t X).inverse (f (S.place F t X)) := by
  have hj : jacobian (S.place F t) X = S.D F t X := jacobian_eq_fderiv ..
  rw [pullTwo, hj, ofRealMat_real, adjug_eq_inverse (r.det_ne F t hX),
    r.det_D F t hX, smul_apply]

lemma divg_pull {X} (hX : X ∈ S.dom) {v : R3 → R3}
    (hv : DifferentiableAt ℝ v (S.place F t X)) :
    coordDivergence (fun x => (S.D F t x).inverse (v (S.place F t x))) X =
      coordDivergence v (S.place F t X) := by
  have ha : h ^ 3 ≠ 0 := pow_ne_zero _ r.pos.ne'
  have he : (fun x => (S.D F t x).inverse (v (S.place F t x))) =ᶠ[𝓝 X]
      fun x => (h ^ 3)⁻¹ • pullTwo (S.place F t) v x := by
    filter_upwards [r.domain.mem_nhds hX] with y hy
    rw [r.pullTwo_eq F t _ hy, inv_smul_smul₀ ha]
  have hd := (r.smooth_place F t).contDiffAt (r.domain.mem_nhds hX)
  rw [coordDivergence_op.congr he, coordDivergence_op.const_smul,
    coordDivergence_pullTwo (hd.of_le (by decide)) hv, jacobian_eq_fderiv, ← D, r.det_D F t hX]
  exact inv_smul_smul₀ ha _

lemma joint_place : ContDiffOn ℝ ∞ (Function.uncurry (S.place F)) (univ ×ˢ S.dom) :=
  F.smooth.comp_contDiffOn (f := fun x : ℝ × R3 => (x.1, S.label x.2))
    (contDiffOn_fst.prodMk (r.smooth.comp contDiffOn_snd (fun _ hx => hx.2)))

lemma joint_D : ContDiffOn ℝ ∞ (Function.uncurry (S.D F)) (univ ×ˢ S.dom) := by
  have hf : ContDiffOn ℝ ∞ (fun x : ℝ × R3 => F.D x.1 (S.label x.2))
      (univ ×ˢ S.dom) :=
    F.smooth_D.comp_contDiffOn (f := fun x : ℝ × R3 => (x.1, S.label x.2))
      (contDiffOn_fst.prodMk (r.smooth.comp contDiffOn_snd (fun _ hx => hx.2)))
  exact (hf.clm_comp ((r.smooth.fderiv_of_isOpen r.domain
    (by simp)).comp contDiffOn_snd (fun _ hx => hx.2))).congr
      (fun _ hx => r.D_eq F _ hx.2)

lemma joint_inv :
    ContDiffOn ℝ ∞ (fun x : ℝ × R3 => (S.D F x.1 x.2).inverse) (univ ×ˢ S.dom) := by
  intro x hx
  exact (contDiffAt_inverse (r.det_ne F x.1 hx.2)).comp_contDiffWithinAt x (r.joint_D F x hx)

lemma joint_Y (p : TierBudgets) : ContDiffOn ℝ ∞ (Function.uncurry (S.Y p F)) (univ ×ˢ S.dom) :=
  (r.joint_inv F).const_smul _

lemma det_R {X} (hX : X ∈ S.dom) (hq : q.Ordered) :
    (S.R h q F t X).det = q.axes.toLinearMap.det := by
  rw [R, mat_det_mul, r.det_D F t hX, lift, mat_det_smul, hq.det_stretch_axes,
    inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ r.pos.ne'), one_mul]

lemma det_R_ne {X} (hX : X ∈ S.dom) (hq : q.Ordered) :
    (S.R h q F t X).det ≠ 0 := by
  rw [R, mat_det_mul]
  exact mul_ne_zero (r.det_ne F t hX) (lift_det_ne r.pos hq)

end Regular

namespace View

variable {F : Motion} {t : ℝ} (v : S.View p h F t q)
include v

lemma norm_R {X} (hX : X ∈ S.dom) : ‖S.R h q F t X‖ ≤ geo p := by
  simpa only [map_zero, add_zero] using (v.jac X hX 0).norm_le

lemma norm_inv_R {X} (hX : X ∈ S.dom) : ‖(S.R h q F t X).inverse‖ ≤ geo p := by
  simpa only [map_zero, add_zero] using (v.inv X hX 0).norm_le

variable (hh : 0 < h)
include hh

lemma D_eq (X) : S.D F t X = S.R h q F t X * lower h q := by
  rw [R, mul_assoc, lift_mul hh v.ordered, mul_one]

lemma Y_eq (X) :
    S.Y p F t X = p.V⁻¹ • (lift h q * (S.R h q F t X).inverse) := by
  rw [Y, inverse_D hh v.ordered]

lemma norm_D {X} (hX : X ∈ S.dom) : ‖S.D F t X‖ ≤ geo p * (h * q.m) := by
  rw [v.D_eq hh]
  exact (norm_mul_le ..).trans (mul_le_mul (v.norm_R hX) (norm_lower hh v.ordered)
    (norm_nonneg _) (p.pos _).le)

lemma norm_inv_D {X} (hX : X ∈ S.dom) :
    ‖(S.D F t X).inverse‖ ≤ (h * q.d)⁻¹ * geo p := by
  rw [inverse_D hh v.ordered]
  exact (norm_mul_le ..).trans (mul_le_mul (norm_lift hh v.ordered) (v.norm_inv_R hX)
    (norm_nonneg _) (inv_nonneg.mpr (mul_pos hh v.ordered.pos).le))

lemma norm_Y {X} (hX : X ∈ S.dom) :
    ‖S.Y p F t X‖ ≤ bleach p h q * geo p := by
  rw [Y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (p.pos _).le),
    bleach, mul_assoc, mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (v.norm_inv_D hh hX) (inv_nonneg.mpr (p.pos _).le)

end View

/-! ### Jets in stretched coordinates -/

section
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f : R3 → E} {X : R3} {r s A B : ℝ}

/-- All jets, in stretched axes. -/
def Shot (h : ℝ) (q : Depth) (r : ℝ) (f : R3 → E) (X : R3) (A : ℝ) :=
  ∀ k, JetBoundAt k 2 r (fun w => f (X + lift h q w)) 0 A

/-- Jacobian from stretched coordinates. -/
def dev (h : ℝ) (q : Depth) (f : R3 → E) (X : R3) :=
  (fderiv ℝ f X).comp (lift h q)

lemma dev_add (hh : 0 < h) (hq : q.Ordered) (w) :
    dev h q f (X + lift h q w) = fderiv ℝ (fun u => f (X + lift h q u)) w :=
  (VortexLayer.fderiv_on_axis (mat_isInvertible.mpr (lift_det_ne hh hq)) ..).symm

lemma dev_lower (hh : 0 < h) (hq : q.Ordered) :
    (dev h q f X).comp (lower h q) = fderiv ℝ f X := by
  ext v
  simp [dev, lift_lower hh hq]

namespace Shot

variable (a : Shot h q r f X A)
include a

lemma mono (hs : s ≤ r) (hB : A ≤ B) : Shot h q s f X B :=
  fun k => ((a k).shrink hs).weaken hB

lemma norm_le : ‖f X‖ ≤ A := by simpa using (a 0).norm_le
lemma nonneg : 0 ≤ A := (a 0).nonneg

lemma map (L : E →L[ℝ] G) : Shot h q r (fun y => L (f y)) X (‖L‖ * A) :=
  fun k => (a k).map L

lemma dev_bound (hh : 0 < h) (hq : q.Ordered) (hr : 0 < r) : ‖dev h q f X‖ ≤ A / r := by
  have hd := (a 1).fderiv_le hr le_rfl
  rwa [← dev_add hh hq, map_zero, add_zero] at hd

lemma dev_shot (hh : 0 < h) (hq : q.Ordered) (hr : 0 < r) :
    Shot h q (r / 4) (dev h q f) X (A / (r / 4)) := by
  intro k
  simp_rw [dev_add hh hq]
  rw [show A / (r / 4) = 4 * A / r by ring]
  exact (a (k + 1)).fderiv_quarter hr

/-- Re-read the jets in coordinates `z` with cell-space embedding `x + L z`. -/
lemma pull (hh : 0 < h) (hq : q.Ordered)
    (k) (L : G →L[ℝ] R3) (x) (y) (hy : x + L y = X)
    (hs : ‖(lower h q).comp L‖ * s ≤ r) :
    JetBoundAt k 2 s (fun z => f (x + L z)) y A := by
  subst X
  have a' := a k
  rw [show (0 : R3) = -(lower h q) (L y) + ((lower h q).comp L) y by simp] at a'
  refine (a'.pull _ hs).congr ?_
  exact Eventually.of_forall fun z => by simp [lift_lower hh hq, add_assoc]

lemma unstretched (hh : 0 < h) (hq : q.Ordered)
    (k) (hs : ‖lower h q‖ * s ≤ r) :
    JetBoundAt k 2 s f X A := by
  simpa only [ContinuousLinearMap.id_apply, zero_add] using
    a.pull hh hq k (ContinuousLinearMap.id ℝ R3) 0 X (by simp) hs

lemma diff (hh : 0 < h) (hq : q.Ordered) (hr : 0 ≤ r) : DifferentiableAt ℝ f X :=
  (a.unstretched hh hq 1 (s := 0) (by simpa)).smooth.differentiableAt (by simp)

lemma slope (hh : 0 < h) (hq : q.Ordered) (hr : 0 < r) (v) :
    ‖fderiv ℝ f X v‖ ≤ A / r * ‖lower h q v‖ := by
  rw [← dev_lower hh hq, ContinuousLinearMap.comp_apply]
  exact ((dev h q f X).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (a.dev_bound hh hq hr) (norm_nonneg _))

lemma smul (c : ℝ) : Shot h q r (fun y => c • f y) X (‖c‖ * A) :=
  fun _ => (a _).const_smul c

lemma congr {g : R3 → E} (he : g =ᶠ[𝓝 X] f) : Shot h q r g X A := by
  have hc : Tendsto (fun z => X + lift h q z) (𝓝 0) (𝓝 X) := by
    have hh : Continuous (fun z => X + lift h q z) := continuous_const.add (lift h q).continuous
    simpa using hh.tendsto 0
  exact fun k => (a k).congr (hc.eventually he)

end Shot

lemma Shot.compose {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {f : R3 → E →L[ℝ] G} (a : Shot h q r f X A) (L : G →L[ℝ] G') :
    Shot h q r (fun y => L.comp (f y)) X (‖L‖ * A) :=
  (a.map (ContinuousLinearMap.compL ℝ E G G' L)).mono le_rfl
    (mul_le_mul_of_nonneg_right
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun _ => L.opNorm_comp_le _))
      a.nonneg)

lemma Shot.fderiv (a : Shot h q r f X A) (hh : 0 < h) (hq : q.Ordered)
    (hr : 0 < r) :
    Shot h q (r / 4) (fderiv ℝ f) X (‖lower h q‖ * (A / (r / 4))) := by
  let L := (ContinuousLinearMap.compL ℝ R3 R3 E).flip (lower h q)
  have hL : ‖L‖ ≤ ‖lower h q‖ := by
    refine L.opNorm_le_bound (norm_nonneg _) fun g => ?_
    rw [mul_comm]
    exact g.opNorm_comp_le _
  have d := a.dev_shot hh hq hr
  refine ((d.map L).mono le_rfl (mul_le_mul_of_nonneg_right hL d.nonneg)).congr
    (.of_forall fun _ => (dev_lower hh hq).symm)

/-- Lipschitz estimate in stretched coordinates (while in a convex cell domain). -/
lemma shot_lip {s : Set R3} (g : ∀ z ∈ s, Shot h q r f z A)
    (hh : 0 < h) (hq : q.Ordered) (hr : 0 < r)
    (a : Convex ℝ s) {x y} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x - f y‖ ≤ A / r * ‖lower h q (x - y)‖ :=
  Depth.preconditioned (lift_lower hh hq) a
    (fun _ hz => (g _ hz).diff hh hq hr.le)
    (fun _ hz => (g _ hz).dev_bound hh hq hr) hx hy

end

namespace View

variable {F : Motion} {t : ℝ} (v : S.View p h F t q) {X : R3}
include v

lemma shot (hX : X ∈ S.dom) : Shot h q (geo p)⁻¹ (S.R h q F t) X (geo p) :=
  v.jac X hX

lemma shot_inv (hX : X ∈ S.dom) :
    Shot h q (geo p)⁻¹ (fun x => (S.R h q F t x).inverse) X (geo p) :=
  v.inv X hX

lemma shot_Y (hh : 0 < h) (hX : X ∈ S.dom) :
    Shot h q (geo p)⁻¹ (S.Y p F t) X (bleach p h q * geo p) := by
  refine (((v.shot_inv hX).compose (lift h q) |>.smul p.V⁻¹).mono le_rfl ?_).congr
    (Eventually.of_forall (v.Y_eq hh))
  unfold bleach
  payfund [norm_lift hh v.ordered, hh, v.ordered.pos]

lemma hjet_place (hh : 0 < h) (hX : X ∈ S.dom) (k) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ (geo p)⁻¹) :
    jetSeminorm k 2 u (fun z => S.place F t (X + lift h q z)) 0 ≤ u * geo p := by
  cases k with
  | zero => rw [jetSeminorm_zero_order]; exact mul_nonneg hu (p.pos _).le
  | succ k =>
    have hd : Shot h q (geo p)⁻¹ (dev h q (S.place F t)) X (geo p) :=
      v.shot hX
    refine jetSeminorm_le_fderiv.trans ?_
    rw [max_eq_right hu]
    have hj := (hd k).shrink hu'
    simp only [dev_add hh v.ordered] at hj
    exact mul_le_mul_of_nonneg_left hj.le hu

/-- Lift coefficient jets along the stretched chart. -/
lemma shot_comp (r : S.Regular h) (hX : X ∈ S.dom) {u s : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ (geo p)⁻¹) (hs : u * geo p ≤ s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : R3 → E} {A}
    (hf : ∀ k, JetBoundAt k 2 s f (S.place F t X) A) :
    Shot h q u (fun z => f (S.place F t z)) X A := by
  intro k
  have hx : X + lift h q 0 ∈ S.dom := by simpa
  have hd := (r.smooth_place F t).contDiffAt (r.domain.mem_nhds hx)
  apply JetBoundAt.comp' (s := s)
  · simpa only [map_zero, add_zero] using hf k
  · exact (hd.of_le (show (k : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)).comp
      (f := fun z => X + lift h q z) 0
      (contDiffAt_const.add (lift h q).contDiff.contDiffAt)
  · exact (v.hjet_place r.pos hX k hu hu').trans hs

end View

end VorticityPreparation.LayerGeneration.Purify.Screen

end

end OAI.MathematicalPhysics.NavierStokes
