module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Factory
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Geometry
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
import OAI.Analysis.Calculus.JetBounds.CompositionDifference
import OAI.Analysis.Fourier.RectangularTorus.Periodize
import OAI.Analysis.PotentialTheory.BiotSavart.Periodic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Separated moments

The `Tracks` bounds in the persistence theorem are on (errors in)
**vorticity**, tested against moving smooth probes. Here we prove
that these estimates yield the conclusion also for the specific
**velocity** moments in use, in the `Bench` normalization: the errors
of both smooth readings (inward fitted variant, outward) on the
self-induced velocities are small in sup and Lipschitz. See `Rig.Moments`.
Applies both for persistence comparisons on the real side and for
calibration. No global bounds or periodicity needed of the vorticities
one is comparing, only spatial continuity at each time.

* Take a unit element of the dual to the reading output. Then the reading
  against it is obtained by testing the self-field against a smooth
  kernel sliding with the center of the aperture (or center zero for
  outward reading). Transfer the truncated Biot–Savart to this kernel
  and periodize. Whenever the reading zone is well inside (throughout
  the relevant times, cavity observations resp. full schedule interval),
  we get a vorticity test **exactly** recovering the desired quantity.
* The center can continue its motion; we have a test for all times.
  It meets the unit `Probe` requirements after charging a constant
  factor, so `Tracks` and duality give the claim (`Recover.measured`).
* Pricing: the factor can be [900], by the jet estimates below. The
  sliding kernel requires a price like (inverse radius)^3 to change
  volume, and (inverse radius)^2 to pay for the first two
  spatial derivatives; also we pay for inward normalization (going
  up to inverse aperture **ratio** raised to the degree), Lipschitz
  motion and the loss of O(box size) to apply Biot–Savart.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.LocalControl.Moments

set_option autoImplicit false

open _root_.MeasureTheory Metric Set Filter
open Analysis.AsymptoticField ChamberPackets Chamber Experiment
open scoped FastNormed FastVector FastRealJet ContDiff

/-! ## Compact test of the vorticity -/

variable {L : ℝ} {f g : VF}

def stamp (L : ℝ) (g : VF) : VF := periodize L (biotSavart L g)

lemma paired [KernelTheory] (hL : 0 < L) (hf : Continuous f) (hg : Continuous g)
    (hs : Function.support g ⊆ closedBall 0 (L / 64)) :
    samplePair L f (stamp L g) = ∫ x, dot (g x) (biotSavart L f x) := by
  have sub := (closedBall_subset_ball (by linarith : L / 64 < _)).trans
    (ball_subset_perBox (d := 3) L)
  rw [← dot_box (hs.trans sub), biotSavart_adjoint_box hL le_rfl hg hf hs]
  apply setIntegral_congr_fun (measurableSet_perBox L)
  intro x hx
  dsimp only [stamp]
  rw [(periodize_eventuallyEq hL
    (by linarith) (supp_biotSavart hL le_rfl hs) hx).self_of_nhds, dot_comm]

lemma stamp_shift (L : ℝ) (g : VF) (a x : R3) :
    stamp L (fun y => g (a + y)) x = stamp L g (a + x) := by
  simp only [stamp, periodize, chamber_biotSavart_shift, add_assoc]

variable {s : VX.Schedule} {o : ℝ → R3} {H : ℝ}

lemma probeShift {B : ℝ} (hg : SpatiallyPeriodic ∞ s.L g) (hj : JetBoundOn 2 1 1 g univ B)
    (small : B ≤ 1) (target : 2 * B * H ≤ 1) (lip : ∀ t u, dist (o t) (o u) ≤ H * dist t u) :
    ChamberPersistence.Probe s (fun t x => g (-o t + x)) where
  smooth _ _ := ⟨hg.smooth.comp (contDiff_const.add contDiff_id), hg.per.comp_add_left _⟩
  bound _ _ := ((hj.shift _).sup_le univ_nonempty).trans small
  varies t _ u _ := by
    refine ((hj.difference (k := 1) _ _).sup_le univ_nonempty).trans ?_
    rw [dist_neg_neg]
    have := hj.nonneg univ_nonempty
    norm_num
    refine (mul_le_mul_of_nonneg_left (lip t u) (by positivity)).trans ?_
    rw [← mul_assoc, Real.dist_eq]
    exact mul_le_of_le_one_left (abs_nonneg _) target

/-! ## Recovering a reading via duality -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Set ℝ} {C : ℝ}

def Recover (s : VX.Schedule) (I : Set ℝ) (C : ℝ) (R : ℝ → VF → E) : Prop :=
  ∀ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ ≤ 1 → ∃ φ, ChamberPersistence.Probe s φ ∧
    ∀ t ∈ I, ∀ f : VF, Continuous f → ℓ (R t f) = C * samplePair s.L f (φ t)

lemma Recover.measured {R : ℝ → VF → E} (a : Recover s I C R) (hI : I ⊆ s.I)
    {w z : VX.Field} (hw : ∀ t ∈ s.I, Continuous (w t)) (hz : ∀ t ∈ s.I, Continuous (z t)) :
    Rig.Measured s I C (w - z) (fun t => R t (w t) - R t (z t)) := by
  let r t := R t (w t) - R t (z t)
  have fact (x : E) : ∃ (ℓ : E →L[ℝ] ℝ), ∃ φ, ℓ x = ‖x‖ ∧ ChamberPersistence.Probe s φ ∧
      ∀ t ∈ I, ℓ (r t) = C * samplePair s.L ((w - z) t) (φ t) := by
    obtain ⟨ℓ, hl, e⟩ := exists_dual_vector'' ℝ x
    obtain ⟨φ, hp, recovers⟩ := a ℓ hl
    refine ⟨ℓ, φ, e, hp, fun t ht => ?_⟩
    have hu := hI ht
    unfold r
    rw [map_sub, recovers t ht _ (hw t hu), recovers t ht _ (hz t hu), Pi.sub_apply,
      samplePair.sub _ (hw t hu) (hz t hu) (hp.smooth t hu).smooth.continuous, mul_sub]
  change Rig.Measured s I C (w - z) r
  constructor
  · intro t ht
    obtain ⟨ℓ, φ, e, hp, v⟩ := fact (r t)
    exact ⟨φ, hp, by rw [← e, v t ht]⟩
  · intro t ht u hu
    obtain ⟨ℓ, φ, e, hp, v⟩ := fact (r t - r u)
    exact ⟨φ, hp, by rw [← e, map_sub, v t ht, v u hu, ← mul_sub]⟩

/-! ## The reading kernel and its transpose -/

def grain (ℓ : E →L[ℝ] ℝ) : (R3 →L[ℝ] E) →L[ℝ] R3 :=
  let j : (R3 →L[ℝ] ℝ) ≃ₗᵢ[ℝ] R3 := (InnerProductSpace.toDual ℝ R3).symm
  j.toLinearIsometry.toContinuousLinearMap.comp (ℓ.postcomp R3)

lemma grain_dot (ℓ : E →L[ℝ] ℝ) (k : R3 →L[ℝ] E) (v) :
    dot (grain ℓ k) v = ℓ (k v) := by
  rw [dot_eq_inner]
  exact InnerProductSpace.toDual_symm_apply

lemma grain_le (ℓ : E →L[ℝ] ℝ) : ‖grain ℓ‖ ≤ ‖ℓ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro k
  change ‖(InnerProductSpace.toDual ℝ R3).symm (ℓ.comp k)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact ℓ.opNorm_comp_le k

variable {K : R3 → R3 →L[ℝ] E} {r B : ℝ}

structure Window (K : R3 → R3 →L[ℝ] E) (B : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ K
  support : Function.support K ⊆ closedBall 0 2
  price : JetBoundOn 2 1 1 K univ B

def slide (r : ℝ) (K : R3 → R3 →L[ℝ] E) (ℓ : E →L[ℝ] ℝ) : VF :=
  fun x => grain ℓ (K (r⁻¹ • x))

namespace Window

variable (p : Window K B) (hr : 0 < r) (ℓ : E →L[ℝ] ℝ)
include p

lemma regular : ContDiff ℝ ∞ (slide r K ℓ) :=
  (grain ℓ).contDiff.comp (p.smooth.comp (contDiff_id.const_smul _))

include hr

lemma slide_support : Function.support (slide r K ℓ) ⊆ closedBall 0 (2 * r) := by
  intro x hx
  have h : K (r⁻¹ • x) ≠ 0 := fun h => hx (by rw [slide, h, map_zero])
  have := p.support h
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    ← div_eq_inv_mul, div_le_iff₀ hr] at this
  rwa [mem_closedBall, dist_zero_right]

lemma slide_price :
    JetBoundOn 2 1 1 (slide r K ℓ) univ (‖ℓ‖ * (max 1 r⁻¹ ^ 2 * B)) := by
  have a := p.price.scale (le_max_left 1 r⁻¹)
  have k : JetBoundOn 2 1 1 (fun x => K (r⁻¹ • x)) univ (max 1 r⁻¹ ^ 2 * B) := by
    intro x _
    refine (a.everywhere _).precomp (r⁻¹ • ContinuousLinearMap.id ℝ R3) ?_
    simp [norm_smul, abs_of_pos hr]
  exact (k.map _).weaken (mul_le_mul_of_nonneg_right (grain_le ℓ) (k.nonneg univ_nonempty))

def aperture (K : R3 → R3 →L[ℝ] E) (L r : ℝ) (x : R3) (f : VF) : E :=
  ∫ y, K y (biotSavart L f (x + r • y))

lemma exposure [KernelTheory] [CompleteSpace E] (hL : 0 < L) {x : R3} (hx : 2 * r + ‖x‖ ≤ L / 64)
    (hf : Continuous f) :
    ℓ (aperture K L r x f) =
      (r ^ 3)⁻¹ * samplePair L f (fun y => stamp L (slide r K ℓ) (-x + y)) := by
  have hg : Continuous (fun y => slide r K ℓ (-x + y)) :=
    (p.regular ℓ).continuous.comp (continuous_const.add continuous_id)
  have hs : Function.support (fun y => slide r K ℓ (-x + y)) ⊆ closedBall 0 (L / 64) := by
    intro y hy
    apply closedBall_subset_closedBall' (x := x) (by simpa using hx)
    rw [mem_closedBall, dist_eq_norm, sub_eq_neg_add]
    simpa using p.slide_support hr ℓ hy
  simp_rw [← stamp_shift]
  rw [paired hL hf hg hs]
  have hi : Integrable (fun y => K y (biotSavart L f (x + r • y))) volume := by
    have h := (p.smooth.continuous.clm_apply
      ((biotSavart_cont hL hf).comp ((continuous_const (y := x)).add (continuous_id.const_smul r))))
    refine h.integrable_of_hasCompactSupport ?_
    refine .of_support_subset_isCompact (isCompact_closedBall ..) (fun y hy => p.support ?_)
    intro h
    exact hy (by simp [h])
  rw [aperture, ← ℓ.integral_comp_comm hi]
  have e (v : R3 → ℝ) : ∫ y, v (x + r • y) = (r ^ 3)⁻¹ * ∫ y, v y := by
    simpa [integral_add_left_eq_self] using
      volume.integral_comp_smul_of_nonneg (fun t => v (x + t)) r (hR := hr.le)
  rw [← e]
  simp only [neg_add_cancel_left, slide, grain_dot, inv_smul_smul₀ hr.ne']

end Window

/-! ## Pricing -/

variable [Scale] [p : Params] {i : ℕ}

open scoped ExactCash

section
variable [HarmonicTransfer.FarApart] [Funded i] [KernelTheory]

lemma recover [CompleteSpace E]
    (win : Window K ((index i).P 700)) (hc : chamberBSC ≤ (index i).P 700)
    (hL : s.L = (index i).e 218) {A : E →L[ℝ] E} (hA : ‖A‖ ≤ (index i).P 700)
    (hr : 0 < r) (fee : r⁻¹ ≤ (index i).P 700) (room : 2 * r ≤ s.L / 64)
    (lip : ∀ t u, dist (o t) (o u) ≤ (index i).P 546 * dist t u)
    (clear : ∀ t ∈ I, 2 * r + ‖o t‖ ≤ s.L / 64) :
    Recover s I ((index i).P 900) (fun t f => A (Window.aperture K s.L r (o t) f)) := by
  intro ℓ hl
  let C := (index i).P 900
  have hC : 0 < C := (index i).P_pos _
  let d := ((r ^ 3)⁻¹ * C⁻¹) • ℓ.comp A
  have h : 0 < s.L := hL ▸ (index i).e_pos _
  refine ⟨fun t y => stamp s.L (slide r K d) (-o t + y), ?_, ?_⟩
  · have su := supp_biotSavart h le_rfl ((win.slide_support hr d).trans
      (closedBall_subset_closedBall room))
    have gap : 2 * s.L / 5 < s.L / 2 := by linarith
    refine probeShift ⟨contDiff_periodize h gap su (contDiff_biotSavart (win.regular d) (.inl h)),
      isPer_periodize _ _⟩ (B := ((index i).P 800)⁻¹) ?_ (by bank) (by bank) lip
    refine (JetBoundOn.periodize h gap su (JetBoundOn.biotSavart (win.slide_price hr d) h)).weaken ?_
    change chamberBSC * _ * _ ≤ _
    unfold d C
    rw [hL]
    bank [hr, fee, hc, chamberBSC_pos, hl, hA, ℓ.opNorm_comp_le A]
  · intro t ht f hf
    have e := win.exposure hr d h (clear t ht) hf
    change (r ^ 3)⁻¹ * C⁻¹ * ℓ (A _) = _ at e
    rw [mul_assoc] at e
    exact (inv_mul_eq_iff_eq_mul₀ hC.ne').mp (mul_left_cancel₀ (by positivity) e)

variable {R : Rig (index i)}

-- shared with Transmission
omit [KernelTheory] in
public lemma dial (R : Rig (index i)) :
    max 1 |R.B.r⁻¹| ^ degree ≤ (index i).P 700 := by
  refine le_trans (b := scalePower (p.S 1169 * p.B 1070) i) ?_ (by bank)
  change _ ≤ scalePower (_ * (degree : ℝ)) i
  rw [scalePower_mul_natCast, Pi.pow_apply]
  exact pow_le_pow_left₀ (by positivity) (by bank) _

lemma inward
    (win : Window (VJet.fitKernel degree) ((index i).P 700))
    (hc : chamberBSC ≤ (index i).P 700) (g : R.Layout) :
    Recover R.s R.B.obs ((index i).P 900)
      (fun t f => R.B.innerRead false t (biotSavart R.s.L f)) := by
  have hA : ‖R.B.n⁻¹ • VJet.scale (d := degree) R.B.r⁻¹‖ ≤ (index i).P 700 := by
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (by bank)).trans ?_
    exact (VJet.norm_scale_le ..).trans (dial R)
  unfold Bench.innerRead
  simp only [VJet.read_false, VJet.fit, map_smul, integral_smul]
  apply recover win hc g.length hA (o := R.B.o) (lip := g.pole_lip)
  · bank
  · bank
  · rw [g.length]; bank
  · intro t ht
    rw [g.length]
    bank [g.size.o_size t ht]

lemma outward
    (win : Window (VJet.outKernel degree) ((index i).P 700))
    (hc : chamberBSC ≤ (index i).P 700) (g : R.Layout) :
    Recover R.s R.s.I ((index i).P 900) (fun _ f => R.B.outerRead (biotSavart R.s.L f)) := by
  have hA : ‖ContinuousLinearMap.id ℝ Port‖ ≤ (index i).P 700 :=
    (ContinuousLinearMap.norm_id_le ..).trans (by bank)
  have hroom : 2 * R.B.R ≤ R.s.L / 64 := by rw [g.length]; bank
  simpa [Window.aperture, Bench.outerRead, VJet.readOut] using
    recover win hc g.length hA (by bank) (by bank) hroom (o := fun _ => 0)
      (fun _ _ => by rw [dist_self]; bank) (I := R.s.I) (fun _ _ => by simpa)

end

lemma cheap (h : ContDiff ℝ ∞ K) (hs : ∀ x, 2 < ‖x‖ → K x = 0) :
    Ev i, Window K ((index i).P 700) := by
  have sub : Function.support K ⊆ closedBall 0 2 := fun x hx => by
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun e => hx (hs x e)
  have hc := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall ..) sub
  filter_upwards [holds_le_scalePower (p.B_pos 700) (bcNorm 2 K)] with i e
  exact ⟨h, sub, (contDiff_bc (h.of_le (by decide)) hc).bound.weaken e⟩

public theorem readings [HarmonicTransfer.FarApart] [VJet.Kernels] [KernelTheory] :
    Ev i, ∀ R : Rig (index i), R.Layout → R.Moments := by
  have hi := cheap (VJet.contDiff_fitKernel degree)
    (fun x hx => VJet.fitKernel_zero _ (by linarith))
  have ho := cheap (VJet.contDiff_outKernel degree)
    (fun x hx => VJet.outKernel_zero _ (.inr (by linarith)))
  filter_upwards [hi, ho, holds_le_scalePower (p.B_pos 700) chamberBSC, eventually_funded]
    with j a b c fund
  intro R g w z hw hz
  exact ⟨(inward a c g).measured (Rig.obs_span.trans g.hours) hw hz,
    (outward b c g).measured (fun _ hx => hx) hw hz⟩

end PressureFeedback.LocalControl.Moments

end

end OAI.MathematicalPhysics.NavierStokes
