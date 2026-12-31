module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Glass.ViscosityDetectorWithOneIngress
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Capstan
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.Analysis.PotentialTheory.BiotSavart.Periodic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.VectorCalculus.Complex
import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac

/-!
# Shell pickup, chamber version

The spatial probe of the viscosity detector, at ordinary parameters.

* `sample`: test a velocity *report* on a side-radius shell.
* `coupon`: test a vorticity *emission*, reading the same thing.

They address two sides of chamber data, connected by a
Biot–Savart kernel difference. Pulling the probe back along this
operator produces **exactly** an admissible test for the Glass heat
detector, namely a coupon with constant curl near the core.

Compare Paper IV GR: probing the dipole component. We use a
vorticity test linear near the core up to gradient, made globally
by pulling back a shell velocity test. This works without defining
any dipole coefficient explicitly.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace StableCascade.ShellMeasurement

open Analysis.AsymptoticField MemoryGeometry _root_.MeasureTheory Filter Set Metric
open LocalizedVorticity (VF)
open scoped ContDiff Topology FastNormed FastVector

/-! ## A truncated linear function -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (F : R3 →L[ℝ] E) {R : ℝ} {x : R3}

private def window : ContDiffBump (0 : R3) :=
  ⟨1/2, 1, by norm_num, by norm_num⟩

private def test (x : R3) : E := window x • F x

private def eta (R : ℝ) (x : R3) : E := R • test F (R⁻¹ • x)

private lemma smooth_test : ContDiff ℝ ∞ (test F) := by
  have h := window.contDiff (n := ⊤)
  unfold test
  fun_prop

private lemma smooth_eta (R : ℝ) : ContDiff ℝ ∞ (eta F R) :=
  ((smooth_test F).comp (contDiff_id.const_smul R⁻¹)).const_smul R

private lemma supp_eta (hR : 0 < R) : tsupport (eta F R) ⊆ closedBall 0 R := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  contrapose! hx
  rw [Function.notMem_support]
  have hout : window.rOut ≤ dist (R⁻¹ • x) 0 := by
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, le_inv_mul_iff₀ hR,
      show window.rOut = 1 from rfl, mul_one]
    exact hx.le
  rw [eta, test, window.zero_of_le_dist hout, zero_smul, smul_zero]

private lemma jet_eta (k : ℕ) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → JetBoundOn k 1 1 (eta F R) univ (C * R) := by
  have hc : HasCompactSupport (test F) :=
    (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) (by
      rw [show test F = eta F 1 from funext fun x => by rw [eta, inv_one, one_smul, one_smul]]
      exact supp_eta F one_pos)
  obtain ⟨C, h⟩ := contDiff_bc ((smooth_test F).of_le (nat_le_infty k)) hc
  refine ⟨C, fun R hR x _ => ?_⟩
  rw [show C * R = ‖R‖ * C by rw [Real.norm_of_nonneg (zero_le_one.trans hR), mul_comm]]
  exact ((h _ trivial).precomp_smul (inv_nonneg.mpr (zero_le_one.trans hR))
    (by simpa using inv_le_one_of_one_le₀ hR)).const_smul R

private lemma eta_inner (hR : 0 < R) (hx : ‖x‖ < R/2) :
    eta F R =ᶠ[𝓝 x] F := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  have h : R⁻¹ • y ∈ closedBall (0 : R3) window.rIn := by
    rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv,
      Real.norm_of_nonneg hR.le, inv_mul_le_iff₀ hR]
    simpa only [window, mul_one_div] using hy.le
  rw [eta, test, window.one_of_mem_closedBall h, one_smul, map_smul, smul_inv_smul₀ hR.ne']

end

/-! ## Probe and its adjoint -/

private def arm : R3 →L[ℝ] R3 := crossCLM ℝ ((2 : ℝ)⁻¹ • unitVec 0)

private def axis : R3 →L[ℝ] ℝ := EuclideanSpace.proj 0

private lemma arm_curl (x) : curl arm x = unitVec 0 := by
  have h := curl_position ((2 : ℝ)⁻¹ • (unitVec 0 : R3)) x
  simp only [ofRealVec_real] at h
  exact h.trans (smul_inv_smul₀ (by norm_num) _)

private lemma axis_grad (x) : grad axis x = unitVec 0 := by
  simp only [grad, partialDeriv, ContinuousLinearMap.fderiv]
  ext i
  fin_cases i <;> simp [axis, unitVec_apply]

/-- Velocity probe density. Cut a linear impulse test at side radius,
take curl (constant in the core), then cancel it in the core by
a cut gradient (without changing the coupon). -/
def pocket (a : Root) := curl (eta arm a.ρ) - grad (eta axis a.ρ)

@[expose] section

/-- Spatial reading of a velocity report. -/
def sample (a : Root) (f : R3 → R3) : ℝ :=
  ∫ y in perBox a.L, dot (pocket a y) (f y)

/-- Glass test 1-form, in real and complex notation. -/
def foil (a : Root) : R3 → R3 :=
  periodize a.L (biotSavart a.L (pocket a) - biotSavart (a.proxyRad .early) (pocket a))

abbrev coupon (a : Root) : LocalizedVorticity.VF := fun y => ofRealVec ℂ (foil a y)

/-- Package available at a finite power table. -/
structure Sale (a : Root) : Prop where
  coupon (s : Capstan) : LocalizedVorticity.Glass.Coupon (s.caps a .early) (coupon a)
  foil_per : IsPer a.L (foil a)
  real {w : R3 → R3} (hw : Continuous w) :
    sample a (biotSavart a.L w - biotSavart (a.proxyRad .early) w) =
      ∫ y in perBox a.L, dot (foil a y) (w y)
  read (s : Capstan) (J : ℝ → LocalizedVorticity.VF) (g t : ℝ) (hw : Continuous (J t))
      {v : R3 → R3} (hv : (s.caps a .early).proxyOf J t = fun y => ofRealVec ℂ (v y)) :
    LocalizedVorticity.Glass.readout a.L g (ShellMeasurement.coupon a) J t = (g : ℂ) * sample a v

end

private lemma reg₁ (a : Root) : ContDiff ℝ ∞ (curl (eta arm a.ρ)) :=
  contDiff_curl (smooth_eta _ _) (by simp)

private lemma reg₂ (a : Root) : ContDiff ℝ ∞ (grad (eta axis a.ρ)) :=
  contDiff_grad (smooth_eta _ _) (by simp)

/-- Size hierarchy for the raw pair of kernels. -/
structure Ready (a : Root) : Prop where
  one : 4 ≤ a.ρ
  big : a.ρ ≤ a.L / 64
  room : 3 * a.outer .early ≤ a.ρ / 4
  min : 0 < a.proxyRad .early
  max : a.proxyRad .early ≤ 1
  cost : a.L ^ 10 ≤ a.V

lemma eventually_ready [Scale] [p : Params] [Separated p] : Ev i, Ready (Root.system i) := by
  filter_upwards [eventually_funded] with i hi
  constructor <;> bank []

lemma pocket_smooth (a : Root) : ContDiff ℝ ∞ (pocket a) :=
  (reg₁ a).sub (reg₂ a)

/-! ## Footprint, finite range -/

private abbrev roll (a : Root) := biotSavart a.L
    (pocket a) - biotSavart (a.proxyRad .early) (pocket a)

namespace Ready

variable {a : Root} (h : Ready a)
include h

lemma pos : 0 < a.ρ := lt_of_lt_of_le (by norm_num) h.one

private lemma L_one : 1 ≤ a.L := by linarith [h.big, h.one]

lemma L : 0 < a.L := one_pos.trans_le h.L_one

private lemma shorter : 2 * a.L / 5 < a.L / 2 := by linarith [h.L]

private lemma curl_supp :
    Function.support (curl (eta arm a.ρ)) ⊆ closedBall 0 a.ρ :=
  (subset_tsupport _).trans (curl_op.tsupport_subset.trans (supp_eta _ h.pos))

private lemma supp : Function.support (pocket a) ⊆ closedBall 0 a.ρ :=
  (Function.support_sub ..).trans (union_subset h.curl_supp
    ((subset_tsupport _).trans (grad_op.tsupport_subset.trans (supp_eta _ h.pos))))

private lemma hollow {x} (hx : ‖x‖ < a.ρ / 2) : pocket a x = 0 := by
  rw [pocket, Pi.sub_apply, curl_op.congr (eta_inner _ h.pos hx), arm_curl,
    grad_op.congr (eta_inner _ h.pos hx), axis_grad, sub_self]

lemma shell ⦃x⦄ (hx : pocket a x ≠ 0) : ‖x‖ ∈ Icc (a.ρ / 2) a.ρ :=
  ⟨le_of_not_gt fun hy => hx (h.hollow hy), mem_closedBall_zero_iff.mp (h.supp hx)⟩

private lemma pocket_support : Function.support (pocket a) ⊆ closedBall 0 (a.L/64) :=
  h.supp.trans (closedBall_subset_closedBall h.big)

variable [KernelTheory] {x : R3}

private lemma roll_support : Function.support (roll a) ⊆ closedBall 0 (2 * a.L / 5) :=
  (Function.support_sub ..).trans (union_subset
    (supp_biotSavart h.L le_rfl h.pocket_support)
    (supp_biotSavart h.min (h.max.trans h.L_one) h.pocket_support))

private lemma foil_eq (hx : x ∈ perBox a.L) : foil a x = roll a x :=
  periodize_of_mem h.L h.shorter h.roll_support hx

private lemma foil_smooth : ContDiff ℝ ∞ (foil a) :=
  contDiff_periodize h.L h.shorter h.roll_support
    ((contDiff_biotSavart (pocket_smooth a) (.inl h.L)).sub
      (contDiff_biotSavart (pocket_smooth a) (.inl h.min)))

/-! ## Curl criterion -/

/-- Locally we have the exact whole-space Biot–Savart of a curl:
the short-range subtraction sees nothing, while the long-range kernel
ignores the gradient and has enough range to collect all the curl. -/
private lemma local_eq (hx : ‖x‖ ≤ a.ρ / 3) :
    foil a x = biotSavart 0 (curl (eta arm a.ρ)) x := by
  have hb : x ∈ perBox a.L := by
    apply ball_subset_perBox
    rw [mem_ball_zero_iff]
    linarith [h.big, h.L]
  have hs : biotSavart (a.proxyRad .early) (pocket a) x = 0 := by
    refine biotSavart_vanish h.min (fun y hy => h.hollow ?_)
    linarith [h.max, h.one, mem_closedBall.mp hy, norm_sub_norm_le y x, dist_eq_norm y x]
  rw [h.foil_eq hb, roll, Pi.sub_apply, hs, sub_zero, pocket,
    biotSavart_sub (reg₁ a).continuous (reg₂ a).continuous (.inl h.L),
    biotSavart_grad ((smooth_eta _ _).of_le (by simp)) (.inl h.L), sub_zero]
  refine biotSavart_near (fun y hy => mem_closedBall.mpr ?_)
  refine (dist_triangle y 0 x).trans ?_
  rw [dist_zero_left]
  linarith [mem_closedBall.mp (h.curl_supp hy), h.big, h.L]

private lemma curl_coupon (hx : ‖x‖ ≤ 3 * a.outer .early) : curl (coupon a) x = unitVec 0 := by
  have hn : ‖x‖ < a.ρ / 3 := by linarith [hx.trans h.room, h.pos]
  have hi : ‖x‖ < a.ρ / 2 := by linarith [h.pos]
  have e : foil a =ᶠ[𝓝 x] biotSavart 0 (curl (eta arm a.ρ)) :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds hn)).mono fun _ hy => h.local_eq hy.le
  rw [curl_ofRealVec, curl_op.congr e, curl_biotSavart_solenoidal ((reg₁ a).of_le (by simp))]
  · rw [curl_op.congr (eta_inner _ h.pos hi), arm_curl, ofRealVec_unitVec]
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) h.curl_supp
  · exact funext fun _ => coordDivergence_curl ((smooth_eta _ _).of_le (by simp)).contDiffAt

end Ready

/-! ## Price -/

section

variable [Scale] [p : Params] [Separated p]

private lemma eventually_eta {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : R3 →L[ℝ] E) (k : ℕ) :
    Ev i, JetBoundOn k 1 1 (eta F (Root.system i).ρ) univ ((Root.system i).L ^ 2) := by
  obtain ⟨C, hc⟩ := jet_eta F k
  have cost : Ev i, C * (Root.system i).ρ ≤ (Root.system i).L ^ 2 := by
    dsimp only [Root.ρ, Root.L, Root.proxyRad, Root.e, Root.power, Root.system]
    growth
  filter_upwards [eventually_ready, cost] with i h hi using
    (hc _ ((by norm_num : (1 : ℝ) ≤ 4).trans h.one)).weaken hi

lemma eventually_pocket (k : ℕ) :
    Ev i, JetBoundOn k 1 1 (pocket (Root.system i)) univ ((Root.system i).L ^ 3) := by
  have cost : Ev i,
      let c := 3 * pdCost k 1 1 * (Root.system i).L ^ 2
      c + c ≤ (Root.system i).L ^ 3 := by
    dsimp only [Root.ρ, Root.L, Root.proxyRad, Root.e, Root.power, Root.system]
    growth
  filter_upwards [eventually_eta arm (k + 1), eventually_eta axis (k + 1), cost]
    with i h g hi using ((h.curl one_pos).sub (g.grad one_pos)).weaken hi

/-- Derivative control for resonance cancellation against fast signals. -/
lemma eventually_fee [KernelTheory] (k : ℕ) :
    Ev i, JetBoundOn k 1 1 (foil (Root.system i)) univ ((Root.system i).L ^ 10) := by
  have cost : Ev i,
      let a := Root.system i
      shellC 3 * newtonC * a.L * a.L ^ 3 +
        shellC 3 * newtonC * a.proxyRad .early * a.L ^ 3 ≤ a.L ^ 10 := by
    dsimp only [Root.ρ, Root.L, Root.proxyRad, Root.e, Root.power, Root.system]
    growth
  filter_upwards [eventually_ready, eventually_pocket k, cost] with i h hp hc using
    (JetBoundOn.periodize (hj := ((JetBoundOn.biotSavart hp h.L).sub
      (JetBoundOn.biotSavart hp h.min))) h.L h.shorter h.roll_support).weaken hc

end

/-! ## Adjoint identity -/

variable {𝕜 : Type} [RCLike 𝕜] [KernelTheory] {a : Root} {f g : R3 → V 3 𝕜} {L D : ℝ}

private lemma bounce_pair (hD : 0 < D) (hd : D ≤ L)
    (hf : Continuous f) (hg : Continuous g) (hs : Function.support f ⊆ closedBall 0 (L/64)) :
    ∫ x in perBox L, dot (f x) (biotSavart L g x - biotSavart D g x) =
      ∫ x in perBox L, dot (biotSavart L f x - biotSavart D f x) (g x) := by
  have hL := hD.trans_le hd
  simp only [dot_sub_right, dot_sub_left]
  rw [integral_sub (dot_integrable L hf (biotSavart_cont hL hg))
    (dot_integrable L hf (biotSavart_cont hD hg)),
    biotSavart_adjoint_box hL le_rfl hf hg hs, biotSavart_adjoint_box hD hd hf hg hs,
    integral_sub (dot_integrable L (biotSavart_cont hL hf) hg)
      (dot_integrable L (biotSavart_cont hD hf) hg)]

/-- Pull sample through report production. -/
private lemma Ready.transfer (h : Ready a) (hg : Continuous g) :
    ∫ x in perBox a.L, dot (ofRealVec 𝕜 (pocket a x))
      (biotSavart a.L g x - biotSavart (a.proxyRad .early) g x) =
    ∫ x in perBox a.L, dot (ofRealVec 𝕜 (foil a x)) (g x) := by
  let f x := ofRealVec 𝕜 (pocket a x)
  have hf : Continuous f := (ofRealVec 𝕜).continuous.comp (pocket_smooth a).continuous
  have hs : Function.support f ⊆ Function.support (pocket a) := by
    intro x hx e
    apply hx
    dsimp only [f]
    rw [e, map_zero]
  refine (bounce_pair h.min (h.max.trans h.L_one) hf hg (hs.trans h.pocket_support)).trans ?_
  apply setIntegral_congr_fun (measurableSet_perBox _)
  intro x hx
  dsimp only [f]
  rw [biotSavart_ofRealVec, biotSavart_ofRealVec, ← map_sub, h.foil_eq hx]
  rfl

/-- Adjoint coupon for Glass readings, eventually over ordinary parameters. -/
theorem eventually_sale [Scale] [p : Params] [Separated p] : Ev i, Sale (Root.system i) := by
  filter_upwards [eventually_ready, eventually_fee 0] with i h fee
  let a := Root.system i
  have hf : IsPer a.L (foil a) := isPer_periodize _ _
  have bd x : ‖coupon a x‖ ≤ a.V :=
    (norm_ofRealVec _).trans_le ((fee x trivial).norm_le.trans h.cost)
  refine ⟨?_, hf, ?_, ?_⟩
  · refine fun s => ⟨?_, (ofRealVec ℂ).contDiff.comp h.foil_smooth, bd, fun _ hx => h.curl_coupon hx⟩
    exact fun i x => congrArg (ofRealVec ℂ) (hf i x)
  · intro w hw
    simpa only [sample, Pi.sub_apply, ofRealVec_real] using h.transfer hw
  · intro s J g t hw v hv
    apply congrArg ((g : ℂ) * ·)
    refine (h.transfer hw).symm.trans ?_
    rw [sample, ← integral_complex_ofReal]
    apply setIntegral_congr_fun (measurableSet_perBox _)
    intro x _
    have hx : biotSavart a.L (J t) x - biotSavart (a.proxyRad .early) (J t) x = ofRealVec ℂ (v x) :=
      congrFun hv x
    dsimp only
    rw [hx, dot_ofRealVec]
    rfl

end StableCascade.ShellMeasurement

end

end OAI.MathematicalPhysics.NavierStokes
