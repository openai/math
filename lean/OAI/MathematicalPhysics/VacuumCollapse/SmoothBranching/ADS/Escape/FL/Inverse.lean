module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.FL.Repair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Implicit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlowC
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.RootAPI

/-!
# Corrected null momentum

ADS.

* `Chart`, `back`: a positively homogeneous, near-identity momentum
  map and an inverse; tangent estimates.
* `Geometry.lin_diff`: extraction of our transport target from the
  momentum force (up to changing coefficients).
* `lift`: the momentum shift built from a transport solution.
* `Launch`: such a solution with the estimates, at a test point
  and test momentum in a standard annulus.
* `Launch.cost`: controlling the error.
* `Program`: a solution working for all tests; leads to
  `Corrected`, including polynomial jet bounds.
* Finally `PhaseAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.FL

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix Ultra.Grow

open RM Ultra Years Set Filter MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Homogeneous inverse -/

abbrev Color := Both → Sp

def second (F : Color) (y : E) (ζ : Sp) :=
  fderiv ℝ F (y,ζ) ∘L ContinuousLinearMap.inr ℝ E Sp

structure Light (F : Color) (y : E) (ζ : Sp) : Prop where
  cd : ContDiffAt ℝ ∞ F (y,ζ)
  val : ‖F (y,ζ)‖ ≤ ‖ζ‖ / 4
  norm : ‖second F y ζ‖ ≤ 1/2
  inv : (ContinuousLinearMap.id ℝ Sp + second F y ζ).IsInvertible

def scales (F : Color) : Prop :=
  ∀ y ∈ innerPlus, ∀ ζ : Sp, ∀ r : ℝ, 0 < r → F (y,r•ζ) = r•F (y,ζ)

structure Chart (F : Color) : Prop where
  scales : scales F
  light : ∀ y ∈ innerPlus, ∀ ζ, ζ ≠ 0 → Light F y ζ

def back (F : Color) : Color :=
  fun p ↦ Classical.epsilon fun ζ ↦ ζ + F (p.1,ζ) = p.2

def residual (F : Color) (p : Both × Sp) : Sp :=
  p.2 + F (p.1.1, p.2) - p.1.2

section

variable {F : Color} {y : E} {ξ ζ : Sp} {r : ℝ}

theorem stay (hy : y ∈ innerPlus) : ∀ᶠ p : Both in 𝓝 (y,ζ), p.1 ∈ innerPlus :=
  continuous_fst.continuousAt.eventually (innerPlus_open.mem_nhds hy)

theorem tan_scale {p v : Both} {b : Sp} (h : HasTan p v F b) (c : ℝ) :
    HasTan p v (fun x ↦ c • F x) (c • b) := by
  simpa only [zero_smul, zero_add] using (HasTan.const _ _ c).smul h

theorem scales.df (h : scales F) (hy : y ∈ innerPlus) (hr : 0 < r)
    (ha : ContDiffAt ℝ ∞ F (y,ζ)) (hb : ContDiffAt ℝ ∞ F (y,r•ζ)) (u v) :
    fderiv ℝ F (y,r•ζ) (u,r•v) = r • fderiv ℝ F (y,ζ) (u,v) := by
  have a := HasTan.id (y,ζ) (u,v)
  exact WGeo.Ray.tan_eq
    ((a.fst.prod (tan_scale a.snd r)).comp (.of_diff (hb.differentiableAt (by decide))))
    (tan_scale (.of_diff (ha.differentiableAt (by decide))) r)
    ((stay hy).mono fun p hp ↦ h p.1 hp p.2 r hr)

theorem Light.scale (h : Light F y ζ) (hs : scales F) (hy : y ∈ innerPlus) (hr : 0 < r) :
    Light F y (r•ζ) := by
  have cd : ContDiffAt ℝ ∞ F (y,r•ζ) := by
    let S (p : Both) := (p.1, r⁻¹ • p.2)
    have cdS : ContDiffAt ℝ ∞ S (y,r•ζ) := by unfold S; fun_prop
    have a : ContDiffAt ℝ ∞ F (S (y,r•ζ)) := by
      simpa only [S, inv_smul_smul₀ hr.ne'] using h.cd
    apply ((a.comp _ cdS).const_smul r).congr_of_eventuallyEq
    filter_upwards [stay hy] with p hp
    simpa only [smul_inv_smul₀ hr.ne'] using! hs p.1 hp (r⁻¹ • p.2) r hr
  have e : second F y (r•ζ) = second F y ζ := by
    apply ContinuousLinearMap.ext
    intro v
    apply (smul_right_inj hr.ne').mp
    rw [← map_smul]
    exact hs.df hy hr h.cd cd 0 v
  refine ⟨cd, ?_, e.symm ▸ h.norm, e.symm ▸ h.inv⟩
  rw [hs y hy ζ r hr, norm_smul, norm_smul, mul_div_assoc]
  gcongr
  exact h.val

theorem from_unit {P : Sp → Prop} (scale : ∀ z, ‖z‖ = 1 → ∀ r : ℝ, 0 < r → P (r•z))
    (z : Sp) (hz : z ≠ 0) : P z := by
  have n := norm_pos_iff.mpr hz
  have u : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ n.ne']
  simpa only [smul_inv_smul₀ n.ne'] using scale _ u ‖z‖ n

theorem unit_ne (h : ‖ζ‖ = 1) : ζ ≠ 0 := norm_pos_iff.mp (by rw [h]; exact zero_lt_one)

namespace Chart

variable (h : Chart F)
include h

theorem val (hy : y ∈ innerPlus) (ζ) : ‖F (y,ζ)‖ ≤ ‖ζ‖ / 4 := by
  by_cases hz : ζ ≠ 0
  · exact (h.light y hy ζ hz).val
  push Not at hz
  subst ζ
  have e := congrArg norm (h.scales y hy 0 2 (by norm_num))
  rw [smul_zero, norm_smul, Real.norm_of_nonneg (by norm_num)] at e
  rw [norm_zero]
  linarith

theorem lip_aux (hy : y ∈ innerPlus) {v w : Sp} (hw : ‖w-v‖ < ‖v‖) :
    ‖F (y,w) - F (y,v)‖ ≤ 1/2 * ‖w-v‖ := by
  have d (x : Sp) (hx : x ∈ Metric.ball v ‖v‖) :
      HasFDerivAt (fun z ↦ F (y,z)) (second F y x) x ∧ ‖second F y x‖ ≤ 1/2 := by
    have hn : x ≠ 0 := by rintro rfl; simp at hx
    have a := h.light _ hy x hn
    exact ⟨(a.cd.differentiableAt (by decide)).hasFDerivAt.comp x
      ((hasFDerivAt_const y x).prodMk (hasFDerivAt_id x)), a.norm⟩
  apply (convex_ball v ‖v‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx ↦ (d x hx).1.hasFDerivWithinAt) (fun x hx ↦ (d x hx).2)
    (Metric.mem_ball_self ((norm_nonneg _).trans_lt hw))
  rwa [Metric.mem_ball, dist_eq_norm]

theorem lip (hy : y ∈ innerPlus) (w v) : ‖F (y,w) - F (y,v)‖ ≤ 1/2 * ‖w-v‖ := by
  rcases lt_or_ge ‖w-v‖ ‖v‖ with a|a
  · exact h.lip_aux hy a
  rcases lt_or_ge ‖v-w‖ ‖w‖ with b|b
  · rw [norm_sub_rev, norm_sub_rev w]
    exact h.lip_aux hy b
  rw [norm_sub_rev] at b
  apply (norm_sub_le ..).trans
  linarith [h.val hy w, h.val hy v]

theorem forward (hy : y ∈ innerPlus) (ξ) :
    back F (y,ξ) + F (y,back F (y,ξ)) = ξ := by
  have a : ApproximatesLinearOn (fun z ↦ z + F (y,z))
      (ContinuousLinearEquiv.refl ℝ Sp).toContinuousLinearMap univ (1/2) := by
    intro z _ v _
    change ‖_ - (z-v)‖ ≤ _
    push_cast
    convert h.lip hy z v using 2
    abel
  exact Classical.epsilon_spec
    (a.surjective (.inr (by simp; exact inv_lt_one_of_one_lt₀ (by norm_num))) ξ)

theorem stable (hy : y ∈ innerPlus) (ξ z) :
    ‖back F (y,ξ) - z‖ ≤ 2*‖z + F (y,z) - ξ‖ := by
  let u := back F (y,ξ)
  have b : ‖u - z‖ ≤ ‖F (y,u) - F (y,z)‖ + ‖z + F (y,z) - ξ‖ := by
    rw [norm_sub_rev]
    convert norm_add_le (F (y,u) - F (y,z)) (z + F (y,z) - ξ) using 2
    have : u + F (y,u) = ξ := h.forward hy ξ
    rw [← this]; abel
  change ‖u - z‖ ≤ _
  linarith [h.lip hy u z]

theorem size (hy : y ∈ innerPlus) (ξ) :
    ‖ξ‖ ≤ 2*‖back F (y,ξ)‖ ∧ ‖back F (y,ξ)‖ ≤ 2*‖ξ‖ := by
  let u := back F (y,ξ)
  have e : ξ - u = F (y,u) := sub_eq_iff_eq_add'.mpr (h.forward hy ξ).symm
  have v : |‖ξ‖-‖u‖| ≤ ‖u‖ / 4 := calc
    _ ≤ ‖ξ-u‖ := abs_norm_sub_norm_le ..
    _ ≤ _ := by rw [e]; exact h.val hy u
  change _ ≤ 2*‖u‖ ∧ ‖u‖ ≤ _
  rw [abs_le] at v
  constructor <;> linarith

theorem ne (hy : y ∈ innerPlus) (hξ : ξ ≠ 0) : back F (y,ξ) ≠ 0 := by
  apply norm_pos_iff.mp
  linarith [(h.size hy ξ).1, norm_pos_iff.mpr hξ]

theorem scale : FL.scales (back F) := by
  intro y hy ξ r hr
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply (h.stable hy _ _).trans
  rw [h.scales y hy _ r hr, ← smul_add, h.forward hy ξ, sub_self, norm_zero, mul_zero]

theorem solves (hy : y ∈ innerPlus) (ξ) : ∀ᶠ p in 𝓝 (y,ξ), residual F (p,back F p) = 0 :=
  (stay hy).mono fun p hp ↦ sub_eq_zero.mpr (h.forward hp p.2)

theorem jac (hy : y ∈ innerPlus) (ξ) (hζ : ζ ≠ 0) :
    fderiv ℝ (residual F) ((y,ξ),ζ) ∘L ContinuousLinearMap.inr ℝ Both Sp =
      ContinuousLinearMap.id ℝ Sp + second F y ζ := by
  apply ContinuousLinearMap.ext
  intro v
  have a := HasTan.id ((y,ξ),ζ) ((0,0),v)
  have b := (h.light y hy ζ hζ).cd.differentiableAt (by decide)
  have c := (a.fst.fst.prod a.snd).comp (.of_diff b)
  exact ((a.snd.add c).sub a.fst.snd).eq.trans (sub_zero _)

theorem smooth (hy : y ∈ innerPlus) (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (back F) (y,ξ) := by
  let z := back F (y,ξ)
  have hz := h.ne hy hξ
  have a := h.light y hy z hz
  have c : ContDiffAt ℝ ∞ (residual F) ((y,ξ),z) :=
    (contDiffAt_snd.add (a.cd.comp (f := fun p ↦ (p.1.1,p.2)) ((y,ξ),z)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd))).sub
      contDiffAt_fst.snd
  refine (implicit_reg (s := back F) c (by decide) ?_ ?_ (h.solves hy ξ)).1
  · rw [h.jac hy ξ hz]
    exact a.inv
  have t : Tendsto (fun p ↦ 2*‖residual F (p,z)‖) (𝓝 (y,ξ)) (𝓝 0) := by
    have e : residual F ((y,ξ),z) = 0 := (h.solves hy ξ).self_of_nhds
    have u : Tendsto (fun p ↦ residual F (p,z)) (𝓝 (y,ξ)) (𝓝 (residual F ((y,ξ),z))) :=
      c.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
    simpa only [e, norm_zero, mul_zero] using u.norm.const_mul 2
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ t
  exact (stay hy).mono fun p hp ↦ h.stable hp p.2 z

theorem tangent (hy : y ∈ innerPlus) (hξ : ξ ≠ 0) (u : E) (v : Sp) :
    ‖fderiv ℝ (back F) (y,ξ) (u,v)‖ ≤
      2*‖v - fderiv ℝ F (y,back F (y,ξ)) (u,0)‖ := by
  let z := back F (y,ξ)
  let w := fderiv ℝ (back F) (y,ξ) (u,v)
  have b : HasTan (y,ξ) (u,v) (back F) w :=
    .of_diff ((h.smooth hy hξ).differentiableAt (by decide))
  have a := h.light y hy z (h.ne hy hξ)
  have id := HasTan.id (y,ξ) (u,v)
  have c := (id.fst.prod b).comp (.of_diff (a.cd.differentiableAt (by decide)))
  have e : w + fderiv ℝ F (y,z) (u,w) = v :=
    WGeo.Ray.tan_eq (b.add c) id.snd ((stay hy).mono fun p hp ↦ h.forward hp p.2)
  have eq : v - fderiv ℝ F (y,z) (u,0) = w + second F y z w := by
    rw [← e, add_sub_assoc, ← map_sub, show (u,w)-(u,0) = (0,w) from by simp]
    rfl
  have d : ‖second F y z w‖ ≤ 1/2*‖w‖ :=
    ((second F y z).le_opNorm w).trans (by gcongr; exact a.norm)
  change ‖w‖ ≤ 2*‖v - fderiv ℝ F (y,z) (u,0)‖
  rw [eq]
  have t := norm_sub_le (w + second F y z w) (second F y z w)
  rw [add_sub_cancel_right] at t
  linarith

end Chart

def force (g : SpaceTime) (s : Sense) (y : E) (ξ : Sp) : Sp :=
  fun i ↦ -pd i.succ (fun z => s.val * hroot (g z) s ξ) y

variable (g : SpaceTime) (s : Sense)

theorem force_scale (hr : 0 < r) (y ξ) :
    force g s y (r•ξ) = r • force g s y ξ := by
  have e : (fun z ↦ s.val * hroot (g z) s (r•ξ)) =
      r • (fun z ↦ s.val * hroot (g z) s ξ) := by
    funext z
    simp only [WGeo.Ray.hroot_smul _ _ hr.le, Pi.smul_apply, smul_eq_mul]
    ring
  unfold force
  rw [e]
  unfold pd
  rw [fderiv_const_smul_field]
  ext i
  rw [Pi.smul_apply, Pi.smul_apply, smul_neg]
  rfl

theorem Chart.drift_scale (h : Chart F) (hy : y ∈ innerPlus) (hξ : ξ ≠ 0) (hr : 0 < r) :
    drift g s (back F) y (r•ξ) = r • drift g s (back F) y ξ := by
  change fderiv ℝ _ _ (_, force g s y (r•ξ)) = _
  rw [force_scale g s hr, WGeo.Ray.rootRay_smul _ _ hr]
  exact h.scale.df hy hr (h.smooth hy hξ)
    (h.smooth hy (smul_ne_zero hr.ne' hξ)) _ _

end

/-! ## Extending off the sphere -/

open WGeo.Ray

def length (s : Sense) (ζ : Sp) := s.val * rad ζ
def fac (s : Sense) (ζ : Sp) := length s ζ / 2
def ang (s : Sense) (ζ : Sp) := (length s ζ)⁻¹ • ζ

abbrev Pair4 := Mat4 × Sp

def ray (s : Sense) (p : Pair4) := rootRay p.1 s p.2
def root (s : Sense) (p : Pair4) := s.val * hroot p.1 s p.2
def lin (s : Sense) := fderiv ℝ (root s)

section

variable (s : Sense) {ζ ξ : Sp}

theorem length_ne (h : ζ ≠ 0) : length s ζ ≠ 0 :=
  mul_ne_zero (val_ne s) (rad_pos_iff.mpr h).ne'

theorem length_cd (h : ζ ≠ 0) : ContDiffAt ℝ ∞ (length s) ζ :=
  contDiffAt_const.mul (contDiffAt_rad h)

theorem fac_cd (h : ζ ≠ 0) : ContDiffAt ℝ ∞ (fac s) ζ :=
  (length_cd s h).div_const _

theorem ang_cd (h : ζ ≠ 0) : ContDiffAt ℝ ∞ (ang s) ζ :=
  ((length_cd s h).inv (length_ne s h)).smul contDiffAt_id

theorem rad_ang (h : ζ ≠ 0) : rad (ang s ζ) = 1 := by
  have a := rad_pos_iff.mpr h
  rw [ang, rad_smul, abs_inv, length, abs_mul, Sense.abs_val, one_mul,
    abs_of_pos a, inv_mul_cancel₀ a.ne']

theorem length_scale {r : ℝ} (hr : 0 < r) (ζ) :
    length s (r•ζ) = r * length s ζ := by
  rw [length, rad_smul, abs_of_pos hr, length, mul_left_comm]

theorem ang_scale {r : ℝ} (hr : 0 < r) (ζ) : ang s (r•ζ) = ang s ζ := by
  rw [ang, length_scale s hr, mul_inv_rev, ← smul_smul, inv_smul_smul₀ hr.ne']
  rfl

theorem ray_cd (h : ζ ≠ 0) : ContDiffAt ℝ ∞ (ray s) (ESU.eta,ζ) :=
  RootOpen.cd_rootRay (x := (ESU.eta,ζ)) eta_reg.base s contDiffAt_fst contDiffAt_snd h

theorem root_cd (h : ζ ≠ 0) : ContDiffAt ℝ ∞ (root s) (ESU.eta,ζ) :=
  eta_reg.base.cd_signed s h

theorem lin_cd (h : ζ ≠ 0) : ContDiffAt ℝ ∞ (lin s) (ESU.eta,ζ) :=
  (root_cd s h).fderiv_right (by simp)

theorem vec_eta (h : ζ ≠ 0) :
    rootVec ESU.eta s ζ = length s ζ • plus (ang s ζ) := by
  rw [rootVec_eta, plus, ← tx_vec, ← vecT_smul, ang, smul_inv_smul₀ (length_ne s h)]
  simp [length]

theorem ray_eta (h : ζ ≠ 0) : ray s (ESU.eta,ζ) = plus (ang s ζ) := by
  have t : rootVec ESU.eta s ζ 0 = length s ζ := by rw [rootVec_eta, vecT_zero]; rfl
  change rootRay _ _ _ = _
  rw [rootRay_eq, t, vec_eta s h, inv_smul_smul₀ (length_ne s h)]

variable {g : SpaceTime} {y : E}

theorem Geometry.grad_symm (h : Geometry g) (hy : y ∈ mid) (i) :
    (grad g y i)ᵀ = grad g y i := by
  have a : HasTan y (Pi.single i 1) g (grad g y i) :=
    .of_diff ((h.smooth _ (mid_sub hy)).differentiableAt (by decide))
  exact tan_eq a.transpose a (by
    filter_upwards [mid_open.mem_nhds hy] with z hz using h.symm z (mid_sub hz))

theorem Geometry.lin_eta (h : Geometry g) (hy : y ∈ mid) (hz : ζ ≠ 0) (i) :
    lin s (ESU.eta,ζ) (grad g y i,0) =
      -(fac s ζ * valAt y (target (perturb g) (ang s ζ) i)) := by
  have e : lin s (ESU.eta,ζ) (grad g y i,0) = _ :=
    eta_reg.fderiv_signed s hz (h.grad_symm hy i) 0
  have t : rootVec ESU.eta s ζ 0 = length s ζ := by rw [rootVec_eta, vecT_zero]; rfl
  have n := length_ne s hz
  rw [e, zero_dotProduct, zero_sub, h.val_target hy]
  simp only [readReal]
  rw [t, vec_eta s hz, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, fac]
  change -((length s ζ * (length s ζ * testGrad (ang s ζ) i (grad g y))) / _) = _
  field_simp

theorem Geometry.lin_diff (h : Geometry g) (hy : y ∈ mid) (hz : ζ ≠ 0)
    (hd : DifferentiableAt ℝ (root s) (g y,ξ)) (i) :
    force g s y ξ i - fac s ζ * valAt y (target (perturb g) (ang s ζ) i.succ) =
      (lin s (ESU.eta,ζ) - lin s (g y,ξ)) (grad g y i.succ,0) := by
  have a : HasTan y (Pi.single i.succ 1) g (grad g y i.succ) :=
    .of_diff ((h.smooth _ (mid_sub hy)).differentiableAt (by decide))
  have e : force g s y ξ i = - lin s (g y,ξ) (grad g y i.succ,0) :=
    congrArg Neg.neg (((a.prod (.const _ _ ξ)).comp (.of_diff hd)).eq)
  rw [e, sub_apply, h.lin_eta s hy hz]
  abel

end

abbrev Patch := Fin 3 → Raw

def lift (s : Sense) (U : Patch) : Color :=
  fun p i ↦ fac s p.2 * readFn (U i) (p.1,ang s p.2)

section

variable (s : Sense) {U : Patch} {ζ : Sp}

theorem lift_scale (U : Patch) : scales (lift s U) := by
  intro y _ z r hr
  ext i
  simp only [lift, fac, length_scale s hr, ang_scale s hr, Pi.smul_apply, smul_eq_mul]
  ring

def Patched (U : Patch) := ∀ i, ContDiff ℝ ∞ (readFn (U i))

theorem Patched.cd (h : Patched U) (hz : ζ ≠ 0) (y) :
    ContDiffAt ℝ ∞ (lift s U) (y,ζ) := by
  have c : ContDiffAt ℝ ∞ (fun p : Both ↦ ang s p.2) (y,ζ) :=
    (ang_cd s hz).comp (y,ζ) (f := Prod.snd) contDiffAt_snd
  have d : ContDiffAt ℝ ∞ (fun p : Both ↦ fac s p.2) (y,ζ) :=
    (fac_cd s hz).comp (y,ζ) (f := Prod.snd) contDiffAt_snd
  exact contDiffAt_pi.mpr fun i ↦ d.mul ((h i).comp_contDiffAt _ (contDiffAt_fst.prodMk c))

theorem Patched.df (h : Patched U) (hz : ζ ≠ 0) (y u v i) :
    fderiv ℝ (lift s U) (y,ζ) (u,v) i =
      fderiv ℝ (fac s) ζ v * readFn (U i) (y,ang s ζ) +
      fac s ζ * fderiv ℝ (readFn (U i)) (y,ang s ζ) (u,fderiv ℝ (ang s) ζ v) := by
  have id := HasTan.id (y,ζ) (u,v)
  have cf := id.snd.comp (.of_diff ((fac_cd s hz).differentiableAt (by decide)))
  have ca := id.snd.comp (.of_diff ((ang_cd s hz).differentiableAt (by decide)))
  have t := cf.mul ((id.fst.prod ca).comp (.of_diff ((h i).differentiable (by decide) _)))
  let P : Sp →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact tan_eq (.clm P (.of_diff ((h.cd s hz y).differentiableAt (by decide)))) t
    EventuallyEq.rfl

theorem Patched.horizontal (h : Patched U) (hz : ζ ≠ 0) (y u i) :
    fderiv ℝ (lift s U) (y,ζ) (u,0) i =
      fac s ζ * fderiv ℝ (readFn (U i)) (y,ang s ζ) (u,0) := by
  rw [h.df s hz, map_zero, zero_mul, zero_add, map_zero]

theorem Patched.launched (h : Patched U) (hz : ζ ≠ 0) (y u i) (t : Fn) :
    fac s ζ * valAt y t - fderiv ℝ (lift s U) (y,ζ) (u,0) i =
      fac s ζ * valAt y (t - DP u • U i (ang s ζ)) := by
  rw [h.horizontal s hz, dy_read ((h i).differentiable (by decide)), map_sub, mul_sub]

end

/-! ## Standard-size annulus -/

def Ann (ζ : Hy Sp) := ‖ζ‖ ≐ 1

namespace Ann

variable {ζ : Hy Sp} (h : Ann ζ)
include h

theorem size : ‖ζ‖ ≐ 1 := h

theorem ne : Ev (ζ ≠ 0) := by
  have : Ev (0 < ‖ζ‖) := by ugrow [h.size]
  exact this.mono fun a ↦ norm_pos_iff.mp a

theorem near : ∃ z ≠ 0, Near (𝓝 z) ζ := by
  obtain ⟨c,hc⟩ := bound_one_iff.mp h.size.1
  obtain ⟨z,hz⟩ := exists_near_of_norm_le (hc.mono fun a ↦ (le_abs_self _).trans a)
  refine ⟨z, ?_, hz⟩
  rintro rfl
  have v := near_nhds_iff.mp hz
  simp only [dist_zero_right] at v
  exact v h.size.2

theorem factor (s : Sense) {b : Budget} : AllJetAt b 1 (fac s) ζ := by
  obtain ⟨z,hz,a⟩ := h.near
  exact .of_near (fac_cd s hz) a

theorem angle (s : Sense) {b : Budget} : AllJetAt b 1 (ang s) ζ := by
  obtain ⟨z,hz,a⟩ := h.near
  exact .of_near (ang_cd s hz) a

end Ann

theorem bound_sp {b : Budget} {z : Hy Sp} {w : Hy ℝ}
    (h : ∀ i, z i ≲[b] w) : ‖z‖ ≲[b] w := by
  have a : (∑ i, ‖z i‖) ≲[b] w := bound_fin (fun i ↦ by ugrow [h i]) _
  have v : Ev (‖z‖ ≤ ∑ i, ‖z i‖) :=
    .of_forall ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
      Finset.single_le_sum (f := fun j ↦ ‖z j‖) (by intros; positivity) (Finset.mem_univ i))
  ugrow [v,a]

theorem close_bound {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : G → H} {x : G} (hf : ContDiffAt ℝ ∞ f x) {u v : Hy G}
    (hu : Near (𝓝 x) u) (hv : Near (𝓝 x) v) :
    ‖f u - f v‖ ≲ ‖u-v‖ := by
  obtain ⟨c,t,ht,a⟩ := (hf.of_le (by decide)).exists_lipschitzOnWith
  have h : Ev (‖f u - f v‖ ≤ c*‖u-v‖) := by
    simp only [← dist_eq_norm]
    exact ((hu.mem ht).and (hv.mem ht)).mono fun h ↦ a.dist_le_mul _ h.1 _ h.2
  ugrow [h]

variable [Request] [Design] [Scene]

theorem Healthy.dy {Λ A : Hy ℝ} {p : Hy Both} {f : Hy Raw} (h : Healthy Λ A p f)
    (v : Hy E) :
    fderiv ℝ (readFn f) p (v,0) ≲[faint] ‖v‖ * (tolerance * √Λ * A) := by
  simp only [split_y]
  refine bound_fin (fun i ↦ ?_) _
  have e : Ev (fderiv ℝ (readFn f) p (baseY i) = valAt p.1 (P i • f p.2)) := by
    filter_upwards [h.smooth] with _ hc
    rw [baseY, dy_read (hc.differentiable (by decide)), DP_basis]
  have b : Ev (|v i| ≤ ‖v‖) := .of_forall (norm_le_pi_norm v i)
  ugrow [b,e,h.grad i]

theorem Healthy.de {Λ A : Hy ℝ} {p : Hy Both} {f : Hy Raw} (h : Healthy Λ A p f)
    (v : Hy Sp) :
    fderiv ℝ (readFn f) p (0,v) ≲[faint] ‖v‖ * (tolerance * N ^ kap) := by
  simp only [split_e]
  refine bound_fin (fun i ↦ ?_) _
  have b : Ev (|v i| ≤ ‖v‖) := .of_forall (norm_le_pi_norm v i)
  ugrow [b,h.angle i]

structure Launch (s : Sense) (U : Hy Patch) (Λ : Hy ℝ) (g : Hy SpaceTime)
    (X : Hy (ℝ → Sp)) (f : Hy TimeFn) (y : Hy E) (A : Hy ℝ) (ζ : Hy Sp) : Prop
    extends Spot Λ g X f y A where
  ann : Ann ζ
  fixes (i : Fin 3) : Fixes Λ A (y,ang s ζ) (U i) (target (perturb g) (ang s ζ) i.succ)

variable {s : Sense} {U : Hy Patch} {Λ : Hy ℝ} {g : Hy SpaceTime}
    {X : Hy (ℝ → Sp)} {f : Hy TimeFn} {y : Hy E} {A : Hy ℝ} {ζ ξ : Hy Sp}

namespace Launch

variable (h : Launch s U Λ g X f y A ζ)
include h

theorem loc : ‖y‖ ≲ 1 := by
  have : Ev (‖y‖ < 0.000011) := h.plus_mem
  ugrow [this]

theorem jets : AllJetAt coarse 1 (lift s U) (y,ζ) := by
  have a : AllJetAt coarse 1 (fun p ↦ p) (y,ζ) := .id (by vgrow [h.loc,h.ann.size])
  have r := a.snd.comp_left (h.ann.factor s)
  have e := a.snd.comp_left (h.ann.angle s)
  exact .pi fun i ↦ (r.mul ((a.fst.prodMk e).comp_left (h.fixes i).jets)).mono (by ugrow [])

theorem patched : Ev (Patched U) := by
  unfold Ev Patched
  exact eventually_all.mpr fun i ↦ (h.fixes i).smooth

theorem small : ‖lift s U (y,ζ)‖ ≲[faint] tolerance := by
  apply bound_sp
  intro i
  simp only [lift]
  ugrow [(h.ann.factor (b := faint) s).val, (h.fixes i).small]

theorem value : ‖lift s U (y,ζ)‖ ≲[faint] tolerance / √Λ * A := by
  apply bound_sp
  intro i
  simp only [lift]
  ugrow [(h.ann.factor (b := faint) s).val, (h.fixes i).value]

theorem vert (v : Hy Sp) :
    ‖second (lift s U) y ζ v‖ ≲[faint] tolerance * N ^ kap * ‖v‖ := by
  have r := h.ann.factor (b := faint) s
  have a := h.ann.angle (b := faint) s
  have b : ‖fderiv ℝ (fac s) ζ v‖ ≲[faint] ‖v‖ := by vgrow [r.fderiv.val]
  have c : ‖fderiv ℝ (ang s) ζ v‖ ≲[faint] ‖v‖ := by vgrow [a.fderiv.val]
  apply bound_sp
  intro i
  change fderiv ℝ (lift s U) (y,ζ) (0,v) i ≲[faint] _
  have e := (h.patched.and h.ann.ne).mono fun z ↦ z.1.df s z.2 y 0 v i
  ugrow [e,r.val,b,c, (h.fixes i).small, (h.fixes i).de (fderiv ℝ (ang s) ζ v), kap_fast]

theorem horiz (v : Hy E) :
    ‖fderiv ℝ (lift s U) (y,ζ) (v,0)‖ ≲[faint] ‖v‖ * (tolerance * √Λ * A) := by
  apply bound_sp
  intro i
  have e := (h.patched.and h.ann.ne).mono fun z ↦ z.1.horizontal s z.2 y v i
  ugrow [e,(h.ann.factor (b := faint) s).val,(h.fixes i).dy v]

end Launch

theorem err_pos : Ev (0 < error) :=
  .of_forall (Real.rpow_pos_of_pos N_pos _)

theorem err_fast : error ≺[faint] 1 := by unfold error; ugrow [kap_fast,NPos]

theorem tol_err : tolerance ≺[faint] error := by
  unfold tolerance error
  ugrow [kap_fast,NPos]

theorem vert_err : tolerance * N ^ kap ≺[faint] error := by
  unfold tolerance error
  ugrow [kap_fast,NPos]

namespace Launch

variable (h : Launch s U Λ g X f y A ζ)
include h

theorem vert_op : ‖second (lift s U) y ζ‖ ≺ 1 := by
  have a : Ev (∀ v, ‖second (lift s U) y ζ v‖ ≤ error * ‖v‖) :=
    ev_forall.mpr fun v ↦ by ugrow [h.vert v, vert_err, err_pos]
  have b := (a.and err_pos).mono fun z ↦ (second (lift s U) y ζ).opNorm_le_bound z.2.le z.1
  ugrow [b,err_fast]

theorem unit : UnitOn coarse (ContinuousLinearMap.id ℝ Sp + second (lift s U) y ζ) := by
  have n : Near (𝓝 (ContinuousLinearMap.id ℝ Sp))
      (ContinuousLinearMap.id ℝ Sp + second (lift s U) y ζ) := by
    rw [near_nhds_iff]
    simpa using h.vert_op
  exact .of_near ⟨ContinuousLinearEquiv.refl ℝ Sp,rfl⟩ n

theorem light : Ev (Light (lift s U) y ζ) := by
  have a : Ev (‖lift s U (y,ζ)‖ ≤ ‖ζ‖ / 4) := by ugrow [h.small,tol_fast,h.ann.size]
  have b : Ev (‖second (lift s U) y ζ‖ ≤ 1/2) := by ugrow [h.vert_op]
  filter_upwards [h.ann.ne,h.patched,a,b,h.unit.isInvertible] with _ hn hp ha hb hi
  exact ⟨hp.cd s hn _, ha, hb, hi⟩

/-- Flat transport error, using the cancellation. -/
theorem flat (i : Fin 3) :
    fac s ζ * valAt y (target (perturb g) (ang s ζ) i.succ) -
      fderiv ℝ (lift s U) (y,ζ) (ray s (ESU.eta,ζ),0) i ≲[faint] tolerance * A^2 := by
  have e : Ev (fac s ζ * valAt y (target (perturb g) (ang s ζ) i.succ) -
      fderiv ℝ (lift s U) (y,ζ) (ray s (ESU.eta,ζ),0) i =
      fac s ζ * valAt y (target (perturb g) (ang s ζ) i.succ -
        DP (plus (ang s ζ)) • U i (ang s ζ))) := by
    filter_upwards [h.ann.ne, h.patched] with _ hz hp
    rw [ray_eta s hz, hp.launched s hz]
  ugrow [e,(h.fixes i).fee,(h.ann.factor (b := faint) s).val]

theorem comparisons (he : Ev (ξ - ζ = lift s U (y,ζ))) :
    Ev (DifferentiableAt ℝ (root s) (g y,ξ)) ∧
    ‖ray s (g y,ξ) - ray s (ESU.eta,ζ)‖ ≲[faint] tolerance / √Λ * A ∧
    ‖lin s (ESU.eta,ζ) - lin s (g y,ξ)‖ ≲[faint] tolerance / √Λ * A := by
  obtain ⟨z,hz,hn⟩ := h.ann.near
  have a := (Near.const ESU.eta).prodMk hn
  have t : Near (𝓝 z) ξ := by
    apply hn.trans_dist
    rw [near_zero_iff]
    have e : Ev (dist ζ ξ = ‖ξ - ζ‖) :=
      .of_forall (by intro; rw [dist_comm, dist_eq_norm])
    vgrow [e,he,h.small,tol_fast]
  have u : Near (𝓝 ESU.eta) (g y) := by
    rw [near_nhds_iff]
    simp only [dist_eq_norm]
    ugrow [h.tiny,tol_fast]
  have b := u.prodMk t
  have d : ‖(g y,ξ) - (ESU.eta,ζ)‖ ≲[faint] tolerance / √Λ * A := by
    change ‖(g y - ESU.eta,ξ - ζ)‖ ≲[faint] _
    vgrow [h.val,he,h.value]
  refine ⟨b.ev (by
    filter_upwards [((root_cd s hz).of_le (show 1 ≤ (∞) from by decide)).eventually
      (by decide)] with _ hc using hc.differentiableAt one_ne_zero), ?_, ?_⟩
  · ugrow [d,close_bound (ray_cd s hz) b a]
  · have e : Ev (‖lin s (ESU.eta,ζ) - lin s (g y,ξ)‖ =
        ‖lin s (g y,ξ) - lin s (ESU.eta,ζ)‖) := .of_forall (norm_sub_rev ..)
    ugrow [e,d,close_bound (lin_cd s hz) b a]

theorem force_err (he : Ev (ξ - ζ = lift s U (y,ζ))) (i : Fin 3) :
    force g s y ξ i - fac s ζ * valAt y (target (perturb g) (ang s ζ) i.succ)
      ≲[faint] tolerance * A^2 := by
  obtain ⟨hd,-,hl⟩ := h.comparisons he
  have e := (((h.geometry.and h.mid_mem).and h.ann.ne).and hd).mono
    fun z ↦ z.1.1.1.lin_diff s z.1.1.2 z.1.2 z.2 i
  have n : ‖(grad g y i.succ, (0 : Sp))‖ ≲[faint] tolerance * √Λ * A := by
    vgrow [h.first]
  have v : ‖(lin s (ESU.eta,ζ) - lin s (g y,ξ)) (grad g y i.succ,0)‖
      ≲[faint] tolerance * A^2 := by vgrow [n,hl,tol_fast]
  ugrow [v,e]

end Launch

theorem scalar_step {a b c d : Hy ℝ}
    (h : a - b ≲[faint] d) (k : b - c ≲[faint] d) : a - c ≲[faint] d := by
  simpa using h.add k

/-- Error in the equation for the momentum difference, still using `ζ`
as independent variable. The linear `∂g` cancels; the `(g-η)∂g`,
angular change, and transport velocity change are estimated crudely
by the tube peaks or their averages. -/
theorem Launch.cost (h : Launch s U Λ g X f y A ζ) (he : Ev (ξ - ζ = lift s U (y,ζ))) :
    ‖force g s y ξ - fderiv ℝ (lift s U) (y,ζ) (ray s (g y,ξ),0)‖
      ≲[faint] tolerance * A^2 := by
  have t : ‖force g s y ξ - fderiv ℝ (lift s U) (y,ζ) (ray s (ESU.eta,ζ),0)‖
      ≲[faint] tolerance * A^2 :=
    bound_sp fun i ↦ scalar_step (h.force_err he i) (h.flat i)
  have r : ‖fderiv ℝ (lift s U) (y,ζ) (ray s (g y,ξ) - ray s (ESU.eta,ζ),0)‖
      ≲[faint] tolerance * A^2 := by
    ugrow [h.horiz (ray s (g y,ξ) - ray s (ESU.eta,ζ)),(h.comparisons he).2.1,tol_fast]
  have e : Ev (force g s y ξ - fderiv ℝ (lift s U) (y,ζ) (ray s (g y,ξ),0) =
      (force g s y ξ - fderiv ℝ (lift s U) (y,ζ) (ray s (ESU.eta,ζ),0)) -
        fderiv ℝ (lift s U) (y,ζ) (ray s (g y,ξ) - ray s (ESU.eta,ζ),0)) :=
    .of_forall (by intro; rw [sub_sub, ← map_add]; simp)
  vgrow [e,t,r]

/-! ## The corrected momentum -/

structure Program (Λ : Hy ℝ) (g : Hy SpaceTime) (U : Hy Patch) : Prop extends Licensed Λ g where
  launch (s : Sense) {X : Hy (ℝ → Sp)} {f : Hy TimeFn} {y : Hy E} {A : Hy ℝ} {ζ : Hy Sp} :
    Spot Λ g X f y A → Ann ζ → Launch s U Λ g X f y A ζ

omit [Request] [Design] [Scene] in
theorem extend_ann {P : Hy (Sp → Prop)}
    (ha : ∀ z : Hy Sp, Ann z → Ev (P z))
    (hs : Ev (∀ z : Sp, z ≠ 0 → P z → ∀ r : ℝ, 0 < r → P (r•z))) :
    Ev (∀ z : Sp, z ≠ 0 → P z) := by
  have u : Ev (∀ z, ‖z‖ = 1 → P z) :=
    ev_forall.mpr fun z ↦ ev_imp.mpr fun hz ↦ ha z (by unfold Ann; ugrow [hz])
  exact (u.and hs).mono fun h ↦ from_unit fun z hz ↦ h.2 z (unit_ne hz) (h.1 z hz)

namespace Program

variable (p : Program Λ g U) (s : Sense)
include p

theorem chart : Ev (Chart (lift s U)) := by
  have h : Ev (∀ y ∈ innerPlus, ∀ ζ, ζ ≠ 0 → Light (lift s U) y ζ) := by
    refine ev_forall.mpr fun y ↦ ev_imp.mpr fun hy ↦ ?_
    obtain ⟨_,_,_,a⟩ := p.spot hy
    exact extend_ann (fun z hz ↦ (p.launch s a hz).light)
      (hy.mono fun b z _ h r hr ↦ h.scale (lift_scale s U) b hr)
  exact h.mono fun b ↦ ⟨lift_scale s U, b⟩

theorem ann (hy : Ev (y ∈ innerPlus)) (hξ : Ann ξ) : Ann (back (lift s U) (y,ξ)) := by
  have a := ((p.chart s).and hy).mono fun h ↦ h.1.size h.2 ξ
  unfold Ann
  ugrow [hξ.size,a]

theorem eqn (hy : Ev (y ∈ innerPlus)) (ξ : Hy Sp) :
    Ev (ξ - back (lift s U) (y,ξ) = lift s U (y,back (lift s U) (y,ξ))) :=
  ((p.chart s).and hy).mono fun h ↦ sub_eq_iff_eq_add'.mpr (h.1.forward h.2 ξ).symm

theorem jets (hy : Ev (y ∈ innerPlus)) (hξ : Ann ξ) :
    AllJetAt coarse 1 (back (lift s U)) (y,ξ) := by
  obtain ⟨_,_,_,a⟩ := p.spot hy
  have h := p.launch s a (p.ann s hy hξ)
  let z : Hy Sp := back (lift s U) (y,ξ)
  have j : AllJetAt coarse 1 (residual (lift s U)) ((y,ξ),z) := by
    have i : AllJetAt coarse 1 (fun v ↦ v) ((y,ξ),z) := .id (by vgrow [h.loc,hξ.size,h.ann.size])
    exact (i.snd.add ((i.fst.fst.prodMk i.snd).comp_left h.jets)).sub i.fst.snd
  intro n
  have t : JetAt coarse (n+1) 1 (fun w ↦ back (lift s U) w - z) (y,ξ) := by
    refine JetAt.implicit (g := back (lift s U)) (j (n+1)) (by omega) ?_ ?_ ?_
    · apply h.unit.congr
      filter_upwards [p.chart s,hy,h.ann.ne] with _ c b d using (c.jac b ξ d).symm
    · filter_upwards [p.chart s,hy,hξ.ne] with _ c b d using (c.smooth b d).continuousAt
    · exact ((p.chart s).and hy).mono fun b ↦ b.1.solves b.2 ξ
  have u : ‖z‖ ≲[coarse] 1 := by ugrow [h.ann.size]
  simpa only [sub_add_cancel] using
    (t.add (.const u)).of_le (.of_forall (Nat.le_succ n))

theorem close : Ev (∀ y ∈ innerPlus, ∀ ξ : Sp, ξ ≠ 0 →
    ‖back (lift s U) (y,ξ) - ξ‖ ≤ error * ‖ξ‖) := by
  refine ev_forall.mpr fun y ↦ ev_imp.mpr fun hy ↦ extend_ann ?_ ?_
  · intro ξ hξ
    obtain ⟨_,_,_,a⟩ := p.spot hy
    have h := p.launch s a (p.ann s hy hξ)
    have e : Ev (‖back (lift s U) (y,ξ) - ξ‖ = ‖lift s U (y,back (lift s U) (y,ξ))‖) :=
      (p.eqn s hy ξ).mono fun he ↦ by rw [norm_sub_rev, he]
    ugrow [e,h.small,tol_err,hξ.size,err_pos]
  · filter_upwards [p.chart s,hy] with _ c b ξ _ h r hr
    rw [c.scale _ b _ r hr, ← smul_sub, norm_smul, norm_smul, mul_left_comm error]
    gcongr

theorem fee_pt (a : Spot Λ g X f y A) :
    Ev (∀ ξ : Sp, ξ ≠ 0 → ‖drift g s (back (lift s U)) y ξ‖ ≤
      (error^2 * pool Λ f (y 0)) * ‖ξ‖) := by
  refine extend_ann ?_ ?_
  · intro ξ hξ
    have h := p.launch s a (p.ann s a.plus_mem hξ)
    have b : ‖drift g s (back (lift s U)) y ξ‖ ≲[faint] tolerance * A^2 := by
      have t : Ev (‖drift g s (back (lift s U)) y ξ‖ ≤
          2*‖force g s y ξ -
            fderiv ℝ (lift s U) (y,back (lift s U) (y,ξ)) (ray s (g y,ξ),0)‖) := by
        filter_upwards [p.chart s,a.plus_mem,hξ.ne] with _ c d n using c.tangent d n _ _
      ugrow [t,h.cost (p.eqn s a.plus_mem ξ)]
    have v : tolerance ≺[faint] error^2 := by unfold tolerance error; ugrow [kap_fast,NPos]
    ugrow [b,v,a.sq_eq,hξ.size]
  · filter_upwards [p.chart s,a.plus_mem] with _ c b ξ n h r hr
    rw [c.drift_scale g s b n hr, norm_smul, norm_smul, mul_left_comm _ ‖r‖]
    gcongr

theorem fee :
    Ev (∀ X, Walk X →
      ∃ b : ℝ → ℝ, Integrable b volume ∧ (∫ t, |b t|) ≤ error ∧
        ∀ᵐ t : ℝ, ∀ y ∈ tunnel X, y 0 = t →
          ∀ ξ : Sp, ξ ≠ 0 → ‖drift g s (back (lift s U)) y ξ‖ ≤ b t * ‖ξ‖) := by
  refine ev_forall.mpr fun X ↦ ev_imp.mpr fun hw ↦ ?_
  obtain ⟨f,h⟩ := p.frame hw
  have pt : Ev (∀ y ∈ focus X, ∀ ξ : Sp, ξ ≠ 0 → ‖drift g s (back (lift s U)) y ξ‖ ≤
      (error^2 * pool Λ f (y 0)) * ‖ξ‖) :=
    ev_forall.mpr fun _ ↦ ev_imp.mpr fun hy ↦ p.fee_pt s ⟨h,hy,Ev.of_forall rfl⟩
  have m : Ev (error^2 * (∫ t, pool Λ f t) ≤ error) := by ugrow [err_pos,err_fast,h.mass]
  filter_upwards [h.acct,m,pt] with _ a b c
  refine ⟨fun t ↦ error^2 * pool Λ f t, a.int.const_mul _, ?_, ?_⟩
  · have e (t) : |error^2 * pool Λ f t| = error^2 * pool Λ f t :=
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (a.nn t))
    simpa only [e,integral_const_mul]
  · apply Eventually.of_forall
    rintro _ y hy rfl
    exact c y ⟨inner_sub hy.1,hy.2⟩

theorem corrected : Corrected g s (back (lift s U)) where
  output := by
    filter_upwards [p.chart s,p.close s,p.fee s] with _ a b c
    exact {
      smooth := fun _ h _ n ↦ a.smooth (inner_sub h) n
      scaling := fun _ h ξ _ ↦ a.scale _ (inner_sub h) ξ
      close := fun _ h ↦ b _ (inner_sub h)
      fee := c
    }
  jet _ hy _ hξ j := (p.jets s (hy.mono fun h ↦ inner_sub h) hξ j).iter (.of_forall le_rfl)

end Program

theorem program {n : ℕ} (W : Wavelet n) (hn : Enough n) (h : Licensed Λ g) :
    Program Λ g (fun i ↦ solve W Λ g i.succ) where
  toLicensed := h
  launch s {_ _ y _ ζ} a b := by
    have pose : Pose Λ g _ _ (y,ang s ζ) _ :=
      ⟨a,b.ne.mono fun z ↦ rad_ang s z⟩
    exact ⟨a,b,fun i ↦ pose.solve_fixes W i.succ hn⟩

theorem phaseAPI : PhaseAPI := by
  obtain ⟨n,h₂,hn⟩ := enough_exists
  obtain ⟨W⟩ := exists_wavelet n h₂
  exact ⟨fun Λ g s ↦ back (lift s (fun i ↦ solve W Λ g i.succ)),
    fun _ _ h s ↦ (program W hn h).corrected s⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Escape.FL.phaseAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.FL
