module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Quadratic.LaplacianAndCurlIdentities
public import OAI.Analysis.Calculus.JetBounds.CompositionDifference
public import OAI.Analysis.Calculus.JetBounds.Integral
public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
public import OAI.Tactic.TinyLinarith.SmallLinearGoals
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Register
public import OAI.Analysis.Calculus.JetBounds.LieDerivativeBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import OAI.Analysis.NormEstimates.Triangle

/-! # The planar dipole

We look only at interactions between well-separated packets. The
rotation-averaged drift, on each slice, will have kernel proportional
to the planar Biot-Savart kernel. We calculate its leading order
effect. See Paper I "The planar dipole coefficient".

We use a disk of integration larger than packet support.
This also avoids estimating Gaussian tails; for positivity it is enough
that the truncated dipole moment has a strictly positive component.
The pitch here is denoted by `P`, allowed to be larger than `N`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric Filter Topology _root_.MeasureTheory
open scoped ContDiff

namespace VorticityPreparation.Quadratic
open scoped FastVector

abbrev spanN (N : ℝ) := N ^ (0.08 : ℝ)

def disk (N : ℝ) := closedBall (0 : R2) (spanN N)

def area : ℝ := volume.real (ball (0 : R2) 1)

lemma area_nonneg : 0 ≤ area := measureReal_nonneg

lemma area_eq {r : ℝ} (hr : 0 ≤ r) (x : R2) :
    volume.real (closedBall x r) = area * r ^ 2 := by
  rw [Measure.addHaar_real_closedBall _ _ hr, mul_comm]
  simp [area]

lemma compact_disk (N) : IsCompact (disk N) := isCompact_closedBall ..

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : R2 → E → F}

lemma smooth_disk (N) (h : ContDiff ℝ ∞ (fun y : R2 × E => f y.1 y.2)) :
    ContDiff ℝ ∞ (fun x => ∫ y in disk N, f y x) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    SpatialContDiffOn.integral_contDiffAt
      (hf := (cxOn_of_contDiff h)) _ le_rfl (compact_disk _) univ_mem

lemma integrable_disk {f : R2 × E → F} (N x) (h : ContDiff ℝ ∞ f) :
    IntegrableOn (fun y => f (y, x)) (disk N) :=
  (h.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
    (compact_disk _)

lemma jet_disk {N σ r M : ℝ} (hN : 0 ≤ N) {k : ℕ} (x : E)
    (h : ContDiff ℝ ∞ (fun y : R2 × E => f y.1 y.2))
    (hb : ∀ y ∈ disk N, JetBoundAt k σ r (f y) x M) :
    JetBoundAt k σ r (fun x => ∫ y in disk N, f y x) x (area * spanN N ^ 2 * M) := by
  rw [← area_eq (Real.rpow_nonneg hN _) 0]
  exact SpatialContDiffOn.jetAt_integral_const (hf := (cxOn_of_contDiff (h.of_le (nat_le_infty k)))) _
    (compact_disk _) univ_mem hb
end

lemma hor_bound : ‖hor‖ ≤ 1 := opNorm_le_one_iff.mpr norm_hor

lemma up_bound : ‖up‖ ≤ 1 := opNorm_le_one_iff.mpr fun x => (norm_up x).le

/-- Planar rotation through π/2. -/
def perp : R2 →L[ℝ] R2 := LinearMap.toContinuousLinearMap
  { toFun x := !₂[-x 1, x 0]
    map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
    map_smul' a x := by ext i; fin_cases i <;> simp }

@[simp] lemma perp_zero (x) : perp x 0 = -x 1 := rfl
@[simp] lemma perp_one (x) : perp x 1 = x 0 := rfl
@[simp] lemma norm_perp (x) : ‖perp x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, add_comm]

lemma perp_bound : ‖perp‖ ≤ 1 :=
  opNorm_le_one_iff.mpr fun x => (norm_perp x).le

/-- Taking the vertical component of vorticity on a slice. -/
def vorticity (W : R3 → R3) (y : R2) (x : R3) : ℝ :=
  W (pt (x 2) y) 2

private abbrev proj : R3 →L[ℝ] ℝ := EuclideanSpace.proj 2

lemma smooth_vorticity {W} (h : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (Function.uncurry (vorticity W)) :=
  proj.contDiff.comp (h.comp ((up.contDiff.comp contDiff_fst).add
    ((proj.contDiff.comp contDiff_snd).smul contDiff_const)))

lemma jet_vorticity {k : ℕ} {W : R3 → R3} {σ r M : ℝ}
    {x : R3} {y : R2} (h : JetBoundAt k σ r W (pt (x 2) y) M) :
    JetBoundAt k σ r (vorticity W y) x M := by
  have hp : ‖proj‖ ≤ 1 := norm_euc_proj_le _
  let f := proj.smulRight (unitVec 2 : R3)
  have hf : ‖f‖ ≤ 1 := by simpa [f] using hp
  have h0 : JetBoundAt k σ r W (up y + f x) M := h
  exact (h0.pull_of_le_one f hf).coord 2

/-- Dimensionless horizontal argument, normalized around unit
distance; the source lies at distance P to the left. -/
def ray (P : ℝ) (y : R2) (x : R3) : R2 :=
  unitVec 0 + P⁻¹ • (hor x - y)

lemma smooth_ray (P) : ContDiff ℝ ∞ (Function.uncurry (ray P)) :=
  contDiff_const.add ((contDiff_const (c := P⁻¹)).fun_smul
    ((hor.contDiff.comp contDiff_snd).sub contDiff_fst))

/-- Smooth kernel cutoff term, to be inactive in far-field calculations. -/
def collar (w : R2) : ℝ := Real.smoothTransition (1 / 4 - ‖w‖ ^ 2)

lemma collar_nonneg (w) : 0 ≤ collar w := Real.smoothTransition.nonneg _

lemma collar_pos : 0 < collar 0 := Real.smoothTransition.pos_of_pos (by norm_num)

lemma collar_eq {w} (h : 1 / 2 ≤ ‖w‖) : collar w = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr (by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; gcongr))

lemma smooth_collar : ContDiff ℝ ∞ collar :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

/-- The round kernel (without normalization) -/
def K (w : R2) : R3 :=
  (‖w‖ ^ 2 + collar w)⁻¹ • up (perp w)

lemma smooth_K : ContDiff ℝ ∞ K := by
  have hp (w) : 0 < ‖w‖ ^ 2 + collar w := by
    by_cases hw : w = 0
    · simpa [hw] using collar_pos
    exact add_pos_of_pos_of_nonneg (by positivity) (collar_nonneg _)
  exact (((contDiff_norm_sq ℝ).add smooth_collar).inv (fun w => (hp w).ne')).smul
    (up.contDiff.comp perp.contDiff)

/-- Slice velocity on the receiver from a source to the left. -/
def far (N P : ℝ) (W : R3 → R3) (x : R3) : R3 :=
  ∫ y in disk N, vorticity W y x • P⁻¹ • K (ray P y x)

lemma smooth_far_kernel {W} (h : ContDiff ℝ ∞ W) (P a : ℝ) :
    ContDiff ℝ ∞ (fun z : R2 × R3 => vorticity W z.1 z.2 • a • K (ray P z.1 z.2)) :=
  (smooth_vorticity h).smul ((contDiff_const (c := a)).smul (smooth_K.comp (smooth_ray P)))

lemma smooth_far {W} (h : ContDiff ℝ ∞ W) (N P) :
    ContDiff ℝ ∞ (far N P W) :=
  smooth_disk _ (smooth_far_kernel h P P⁻¹)

lemma K_eq {w} (h : 1 / 2 ≤ ‖w‖) :
    K w = (‖w‖ ^ 2)⁻¹ • up (perp w) := by rw [K, collar_eq h, add_zero]

private lemma K_at : K (unitVec 0) = unitVec 1 := by
  rw [K_eq (by rw [norm_unitVec]; norm_num), norm_unitVec, one_pow, inv_one, one_smul]
  ext i; fin_cases i <;> simp [up]

private lemma K_deriv (v : R2) :
    fderiv ℝ K (unitVec 0) v = !₂[-v 1, -v 0, 0] := by
  let e : R2 := unitVec 0
  have h := ((hasStrictFDerivAt_norm_sq e).hasFDerivAt).smul
    (smooth_K.differentiable (by simp) e).hasFDerivAt
  have h' : HasFDerivAt (fun w => ‖w‖ ^ 2 • K w) (up.comp perp) e := by
    apply (up.comp perp).hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually
      (lt_mem_nhds (show 1 / 2 < ‖e‖ by norm_num [e]))] with w hw
    rw [K_eq hw.le, smul_smul, mul_inv_cancel₀
      (pow_ne_zero _ ((by norm_num : (0 : ℝ) < 1 / 2).trans hw).ne'), one_smul]
    rfl
  have hv := DFunLike.congr_fun (h.unique h') v
  simp [e, K_at] at hv
  rw [eq_sub_of_add_eq hv, ← dot_eq_inner, dot_unitVec_left]
  ext i
  fin_cases i <;> simp [up]
  ring

def lead (P : ℝ) (y : R2) (x : R3) : R3 :=
  P • K (unitVec 0) + fderiv ℝ K (unitVec 0) (hor x - y)

lemma smooth_lead (P) : ContDiff ℝ ∞ (Function.uncurry (lead P)) :=
  contDiff_const.add ((fderiv ℝ K (unitVec 0)).contDiff.comp
    ((hor.contDiff.comp contDiff_snd).sub contDiff_fst))

lemma lead_eq (P y x) : lead P y x =
    !₂[y 1 - x 1, P + (y 0 - x 0), 0] := by
  rw [lead, K_at, K_deriv]
  ext i
  fin_cases i <;> simp [hor]

/-- Formal leading term for `P² far`. Includes the contribution
of the constant term, which will vanish by symmetry. -/
def moment (N P : ℝ) (W : R3 → R3) (x : R3) :=
  ∫ y in disk N, vorticity W y x • lead P y x

private lemma smooth_moment_kernel {W} (h : ContDiff ℝ ∞ W) (P) :
    ContDiff ℝ ∞ (fun z : R2 × R3 => vorticity W z.1 z.2 • lead P z.1 z.2) :=
  (smooth_vorticity h).smul (smooth_lead P)

lemma smooth_moment {W} (h : ContDiff ℝ ∞ W) (N P) :
    ContDiff ℝ ∞ (moment N P W) :=
  smooth_disk _ (smooth_moment_kernel h P)

abbrev fee (N : ℝ) := N ^ (0.001 : ℝ)

structure Funds (N : ℝ) : Prop where
  big : 1 ≤ N ∧ 100 ≤ fee N
  vol : area ≤ fee N
  kernel : JetBoundOn 5 1 1 K (closedBall 0 2) (fee N)
  slope : ‖fderiv ℝ K (unitVec 0)‖ ≤ fee N

lemma fee_top : Tendsto fee atTop atTop :=
  tendsto_rpow_atTop (by norm_num)

lemma fee_large (C : ℝ) : ∀ᶠ N in atTop, C ≤ fee N :=
  fee_top.eventually (eventually_ge_atTop C)

lemma funds : ∀ᶠ N in atTop, Funds N := by
  obtain ⟨A, hA⟩ : BoundedContDiffOn 5 K (closedBall 0 2) := bcOn_of_compact
    (isCompact_closedBall ..) (fun _ _ => (smooth_K.of_le (nat_le_infty _)).contDiffAt)
  filter_upwards [eventually_ge_atTop 1, fee_large 100, fee_large area, fee_large A,
    fee_large ‖fderiv ℝ K (unitVec 0)‖] with N h1 h2 h3 h4 h5
  exact ⟨⟨h1, h2⟩, h3, hA.weaken h4, h5⟩

structure Pitch (N P : ℝ) : Prop extends Funds N where
  range : N ≤ P ∧ P ≤ N ^ 3

namespace Pitch
variable {N P : ℝ} (h : Pitch N P)
  {y : R2} {x : R3}

private lemma diff_jet {k : ℕ} {σ : ℝ} (hy : y ∈ disk N) (hx : ‖x‖ ≤ 2 * spanN N)
    (hN : 1 ≤ N) :
    JetBoundAt k σ 1 (fun x => hor x - y) x (8 * spanN N) := by
  exact ((JetBoundAt.clm hor).sub (.const y)).weaken (by
    pay [hx, mem_closedBall_zero_iff.mp hy, hN, hor_bound, norm_hor x])

include h

lemma pos : 0 < P := by pay [h.range, h.big]

lemma near {k : ℕ} {σ} (hy : y ∈ disk N) (hx : ‖x‖ ≤ 2 * spanN N) :
    JetBoundAt k σ 1 (fun x => ray P y x - unitVec 0) x
      (P⁻¹ * (8 * spanN N)) := by
  simpa only [ray, add_sub_cancel_left, Real.norm_of_nonneg (inv_pos.mpr h.pos).le]
    using (diff_jet (k := k) (σ := σ) hy hx h.big.1).const_smul P⁻¹

lemma ray_jet {k : ℕ} {σ} (hy : y ∈ disk N) (hx : ‖x‖ ≤ 2 * spanN N) :
    JetBoundAt k σ 1 (ray P y) x 2 := by
  have := (h.near (k := k) (σ := σ) hy hx).add (.const (unitVec 0))
  simp only [sub_add_cancel, norm_unitVec] at this
  exact this.weaken (by pay [h.range, h.big])

lemma far_from_origin (hy : y ∈ disk N) (hx : ‖x‖ ≤ 2 * spanN N) :
    3 / 4 ≤ ‖ray P y x‖ := by
  have h1 : ‖ray P y x - unitVec 0‖ ≤ 1 / 4 :=
    (h.near (k := 0) (σ := 1) hy hx).norm_le.trans (by pay [h.range, h.big])
  have h2 := norm_sub_norm_le (unitVec 0) (ray P y x)
  rw [norm_unitVec, norm_sub_rev] at h2
  tiny_linarith only [h1, h2]

/-- Taylor expansion with small remainder even in x-jets. -/
lemma remainder (hy : y ∈ disk N) (hx : ‖x‖ ≤ 2 * spanN N) :
    JetBoundAt 3 1 1 (fun x => P • K (ray P y x) - lead P y x) x
      (N ^ (-0.75 : ℝ)) := by
  have hb := h.ray_jet (k := 3) (σ := 1) hy hx
  have hs := (convex_closedBall (0 : R2) 2).segment_subset
    (show unitVec 0 ∈ _ from mem_closedBall_zero_iff.mpr (by rw [norm_unitVec]; norm_num))
    (mem_closedBall_zero_iff.mpr hb.norm_le)
  have hg : JetBoundOn (3 + 2) 1 1 K _ (fee N) := fun _ hz => h.kernel _ (hs hz)
  have hm := hg.comp_rem_unit (a := fun _ => unitVec 0) (b := ray P y)
    le_rfl contDiffAt_const hb.smooth
    (by simp) (jetSeminorm_le_jetNorm.trans hb.le) (h.near hy hx).le
  refine (((hm.const_smul P).weaken (by pay [h.big, h.range])).congr
    (Eventually.of_forall fun x => ?_))
  dsimp only
  rw [lead, ← sub_sub, smul_sub, smul_sub, ray, add_sub_cancel_left,
    map_smul, smul_smul, mul_inv_cancel₀ h.pos.ne', one_smul]

private lemma lead_jet (hy : y ∈ disk N) (hx : ‖x‖ ≤ 2 * spanN N) :
    JetBoundAt 3 1 1 (lead P y) x (N ^ (3.2 : ℝ)) := by
  exact ((JetBoundAt.const _).add ((diff_jet hy hx h.big.1).map _)).weaken (by
    rw [K_at, norm_smul, norm_unitVec]
    pay [h.big, h.range, h.slope])

variable {T W : R3 → R3}

lemma moment_jet (hT : ContDiff ℝ ∞ T)
    (ht : JetBoundOn 3 1 1 T univ (fee N)) (hx : ‖x‖ ≤ 2 * spanN N) :
    JetBoundAt 3 1 1 (moment N P T) x (N ^ 4) :=
  (jet_disk (by pay [h.big]) x
    (smooth_moment_kernel hT P)
    (fun _ hy => (jet_vorticity (ht _ (mem_univ _))).smul
      (h.lead_jet hy hx))).weaken (by pay [h.big, h.vol, area_nonneg])

lemma expansion (hT : ContDiff ℝ ∞ T) (hW : ContDiff ℝ ∞ W)
    (hw : JetBoundOn 3 1 1 W univ (fee N))
    (hd : JetBoundOn 3 1 1 (W - T) univ (N ^ (-9 : ℝ)))
    (hx : ‖x‖ ≤ 2 * spanN N) :
    JetBoundAt 3 1 1 (P ^ 2 • far N P W - moment N P T) x
      (N ^ (-0.5 : ℝ)) := by
  have h1 := smooth_far_kernel hW P P
  have h2 := smooth_moment_kernel hT P
  have he :
      P ^ 2 • far N P W - moment N P T =
      fun x => ∫ y in disk N,
        vorticity W y x • P • K (ray P y x) -
        vorticity T y x • lead P y x := by
    funext x
    rw [Pi.sub_apply, Pi.smul_apply, far, moment, integral_sub, ← integral_smul]
    · simp_rw [smul_comm (P ^ 2) (vorticity W _ _), smul_smul (P ^ 2), sq,
        mul_inv_cancel_right₀ h.pos.ne']
    · exact integrable_disk N x h1
    · exact integrable_disk N x h2
  rw [he]
  refine (jet_disk (M := N ^ (-0.71 : ℝ)) (by pay [h.big]) x (h1.sub h2)
    ?_).weaken (by pay [h.big, h.vol, area_nonneg])
  intro y hy
  have a := (jet_vorticity (y := y) (hw _ (mem_univ _))).smul
    (h.remainder hy hx)
  have b := (jet_vorticity (y := y) (hd _ (mem_univ _))).smul
    (h.lead_jet hy hx)
  refine (((a.add b).weaken (by pay [h.big])).congr (Eventually.of_forall fun z => ?_))
  dsimp only
  rw [show vorticity (W - T) y z = vorticity W y z - vorticity T y z from rfl,
    smul_sub, sub_smul, sub_add_sub_cancel]

end Pitch
end VorticityPreparation.Quadratic

/-! ## Profiles for quadratic response

Which properties of the register and readout will enter the
calculation? Besides smoothness, size and localization, we
need the specific planar dipole test to give a nondegenerate read.
We work with real profiles through most of the calculation,
maintaining the reality of both calibrated coefficients.
-/

namespace VorticityPreparation
open scoped FastVector

section
variable {d k : ℕ} {𝕜 : Type} [RCLike 𝕜] {σ r : ℝ}

theorem JetAt.lie_error {u v u' v' : V d → V d 𝕜} {x A B ε₁ ε₂}
    (hu : JetBoundAt (k + 1) σ r u x A) (hv' : JetBoundAt (k + 1) σ r v' x B)
    (h₁ : JetBoundAt (k + 1) σ r (u - u') x ε₁)
    (h₂ : JetBoundAt (k + 1) σ r (v - v') x ε₂) (hr : 0 < r) :
    JetBoundAt k σ r (lieBracket u v -
      lieBracket u' v') x
      (2 * d * pdCost k σ r * A * ε₂ + 2 * d * pdCost k σ r * ε₁ * B) := by
  refine ((hu.lieBracket h₂ hr).add (h₁.lieBracket hv' hr)).congr ?_
  have ev {f M} (h : JetBoundAt (k + 1) σ r (f : V d → V d 𝕜) x M) :
      ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
    have hs : ContDiffAt ℝ 1 f x := (h.order (show 1 ≤ k + 1 by omega)).smooth
    exact (hs.eventually (by simp)).mono fun _ g => g.differentiableAt one_ne_zero
  filter_upwards [ev hu, ev hv', ev h₁, ev h₂] with y a b c e
  have du' : DifferentiableAt ℝ u' y := by simpa using a.sub c
  have dv : DifferentiableAt ℝ v y := by simpa using e.add b
  rw [lieBracket_op.sub_left_pi a du', lieBracket_op.sub_right_pi _ dv b,
    sub_add_sub_cancel]
  rfl

end
end VorticityPreparation

namespace VorticityPreparation.LocalizedVorticity.Quad
open Quadratic
open scoped FastVector

@[scoped trop_rule pay]
lemma pdCost_eq (k : ℕ) (r : ℝ) : pdCost k 1 r = (k + 1 : ℝ) / r := by
  simp [pdCost]

/-- Pointwise inclusion. -/
def asC : (R3 → R3) →ₗ[ℝ] (R3 → C3) where
  toFun f x := ofRealVec ℂ (f x)
  map_add' f g := funext fun x => map_add _ (f x) (g x)
  map_smul' c f := funext fun x => map_smul _ c (f x)

lemma asC_apply (f : R3 → R3) (x) : asC f x = ofRealVec ℂ (f x) := rfl

@[simp] lemma norm_asC (f : R3 → R3) (x) : ‖asC f x‖ = ‖f x‖ := by
  simp [asC_apply]

lemma asC_lie (f g) : asC (lieBracket f g) = lieBracket (asC f) (asC g) :=
  funext fun _ => (lieBracket_ofRealVec _ _ _ _).symm

lemma asC_smooth {k f} (h : ContDiff ℝ k f) : ContDiff ℝ k (asC f) :=
  (ofRealVec ℂ).contDiff.comp h

lemma asC_jet {k σ r f x A} (h : JetBoundAt k σ r f x A) : JetBoundAt k σ r (asC f) x A :=
  h.map_of_le_one _ norm_ofRealVec_le_one

/-- Real-read functional. -/
def tone (w : Register) : (R3 → R3) →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp ((w.read.restrictScalars ℝ).comp asC)

lemma tone_apply (w f) : tone w f = (w.read (asC f)).re := rfl

section
variable {w : Register} {N : ℝ}

lemma read_asC (hw : w.Good N) (f) :
    w.read (asC f) = (tone w f : ℂ) := by
  rw [tone_apply]
  symm
  apply Complex.conj_eq_iff_re.mp
  rw [← hw.read_conj]
  exact congrArg w.read (funext fun x => conjVec_ofRealVec (f x))

lemma tone_bound (hw : w.Good N) {f} {M : ℝ} (h : ∀ x, ‖f x‖ ≤ M) :
    |tone w f| ≤ readCost * M :=
  (Complex.abs_re_le_norm _).trans (hw.read_bd fun x => (norm_asC _ _).le.trans (h x))

end

structure Shape (N : ℝ) (W : R3 → R3) : Prop where
  smooth : ContDiff ℝ ∞ W
  sol : coordDivergence W = 0
  jet : JetBoundOn 6 1 1 W univ (fee N)
  support : tsupport W ⊆ closedBall 0 (spanN N)

/-- The interaction profile on an isolated receiver.
`lieBracket W b` equals `-lieBracket b W`. -/
def response (N P : ℝ) (W : R3 → R3) := lieBracket W (far N P W)

/-- The register reads the real profile, and the interaction
has strictly positive read with polynomial size estimates. -/
structure Chart (N P : ℝ) (W : R3 → R3) (w : Register) : Prop
    extends Shape N W where
  pitch : Pitch N P
  good : w.Good N
  cost : 0 ≤ readCost ∧ readCost ≤ fee N
  profile : asC W = w.profile
  velocity : JetBoundOn 3 1 1 (far N P W) (closedBall 0 (2 * spanN N)) (N ^ 5)
  rise : tone w (response N P W) ∈ Icc (N ^ (-10 : ℝ)) (N ^ 10)

lemma Chart.read_profile {N P W w} (h : Chart N P W w) : tone w W = 1 := by
  rw [tone_apply, h.profile, h.good.read_profile, Complex.one_re]

end VorticityPreparation.LocalizedVorticity.Quad

end

end OAI.MathematicalPhysics.NavierStokes
