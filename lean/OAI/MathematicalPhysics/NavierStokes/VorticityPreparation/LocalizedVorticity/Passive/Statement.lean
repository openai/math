module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Pull
public import OAI.Analysis.IncompressibleFlow.Vorticity.Statements
public import OAI.Analysis.AsymptoticField.Sequence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.HeatKernel
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric
open scoped Real ContDiff
namespace VorticityPreparation.LocalizedVorticity.Passive

open scoped FastVector

local notation "VF" => R3 → C3

/-! ## Frame coefficients for passive vorticity

Notation for Paper I, "Bounds and localization for passive vorticity".
Real prescribed incompressible diffeomorphisms `F : Motion` give the labels.
Positions and derivatives here are in chamber units, not rescaled to cells.
`V` is reciprocal diffusion length per square-root unit time. For estimates
the frame displacement will be periodic (`IncompressibleFlow.VolumePreserving.Motion.Per`); the geometric tests
below can already be made before periodizing.
-/

section
variable (V : ℝ) (F : Motion)

/-- Matrix of scaled label diffusion fields, det `V⁻³`. -/
def noise (t : ℝ) (x : R3) : Mat 3 3 :=
  V⁻¹ • fderiv ℝ (F.symm t) (F t x)

/-- Integrated noise covariance at `x` (twice this for Gaussian covariance
at viscosity multiplier 1 and coefficients frozen at `x`). -/
def covariance (a b : ℝ) (x : R3) : Mat 3 3 :=
  ∫ t in a..b, noise V F t x * transp (noise V F t x)

/-- Frame assumptions. `K` is for crude bounds, allowed to grow polynomially.
`δ` is for the energy bound. No smallness condition on second derivatives. -/
structure FrameOK (I : Set ℝ) (K δ : ℝ) : Prop where
  v_one : 1 ≤ V
  v_le : V ≤ K
  speed (t) : t ∈ I → ∀ x, ‖F.velocity t x‖ ≤ K
  stretch (t) : t ∈ I → ∀ x, ‖fderiv ℝ (F t) x‖ ≤ K
  crude (t) : t ∈ I → ∀ x, jetNorm 2 1 1 (noise V F t) x ≤ K
  flat (t) : t ∈ I → ∀ x, ‖fderiv ℝ (noise V F t) x‖ ≤ δ

/-- Relative constancy in space, used to compare against diffusion with frozen coefficients. -/
def Frozen (I : Set ℝ) (x : R3) (r δ : ℝ) : Prop :=
  ∀ t ∈ I, ∀ y ∈ Metric.closedBall x r,
    ‖(noise V F t y).inverse * noise V F t x - 1‖ ≤ δ

end

/-- The pulled velocity perturbation. Here `v` is the **total** physical velocity
in the passive vorticity equation. -/
def drift (F : Motion) (v : ℝ → R3 → C3) (t : ℝ) : R3 → C3 :=
  pullVec (F t) (fun y => v t y - ofRealVec ℂ (F.velocity t y))

/-- Complex viscosity with multiplier `c`. -/
def viscosity (V : ℝ) (c : ℝ → ℂ) (t : ℝ) : ℂ :=
  c t / V ^ 2

/-- Harmless loss at the start when testing rough packets. -/
def transient (s : ℝ) : ℝ :=
  s ^ (-(1 / 8 : ℝ))

/-! ## The main estimates (passive theory) -/

/-- Perturbation hypothesis at a time. Physical amplitude (global,
in diffusion units) and pulled-back velocity gradient. The latter gets
an integrable loss at the start of a piece. -/
structure DriftSlice (V : ℝ) (F : Motion) (v : ℝ → VF) (a t ε : ℝ) : Prop where
  value (x) : V * ‖v t x - ofRealVec ℂ (F.velocity t x)‖ ≤ ε
  derivative (x) : ‖fderiv ℝ (drift F v t) x‖ ≤ ε * transient (t - a)

/-- Perturbation hypothesis over an interval (with transient loss based at `a`). -/
def DriftBound (V : ℝ) (F : Motion) (v : ℝ → VF) (a b ε : ℝ) : Prop :=
  ∀ t ∈ Ioo a b, DriftSlice V F v a t ε

/-- Hypotheses at a piece, shared across passive test inputs.
`v` is the total velocity field. `c` is the viscosity multiplier (close to 1). -/
structure Setup (L V : ℝ) (F : Motion) (v : ℝ → VF) (c : ℝ → ℂ) (a b q K : ℝ) : Prop where
  length : b - a ∈ Icc 0 1
  L_pos : 0 < L
  L_le : L ≤ K
  L_inv : L⁻¹ ≤ K
  periodic : F.Per L
  frame : FrameOK V F (Icc a b) K (q ^ 4)
  viscosity : ∀ t, ‖c t - 1‖ ≤ q ^ 4
  cont : ContinuousOnR c univ
  reg : CxRPer ∞ L v (Icc a b)
  sol : ∀ t ∈ Icc a b, coordDivergence (v t) = 0
  drift : DriftBound V F v a b (q ^ 4)

/-- Solution in labels: `w t` should be the pullback of some vorticity
solution (`VorticityEquation`, using the Lie bracket here as the drift is solenoidal;
no need for solenoidal vorticity). We require smoothness, but no quantitative
control on derivatives or modulus of continuity. -/
def Evolves (L V : ℝ) (F : Motion) (v : ℝ → VF) (c : ℝ → ℂ) (a b : ℝ)
    (w : ℝ → VF) : Prop :=
  ∃ u, CxPer ∞ L u (Icc a b) ∧
    VorticityEquation (viscosity V c) v 0 u (Icc a b) ∧
    ∀ t ∈ Icc a b, w t = pullVec (F t) (u t)

/-- Generator of passive vorticity in labels: `c ∑ ad(Yᵢ)^2 − ad(U)`
for noise columns `Yᵢ` and drift `U`, Lie brackets `ad`. -/
def generator (V : ℝ) (F : Motion) (v : ℝ → VF) (c : ℝ → ℂ) (t : ℝ)
    (f : VF) : VF :=
  c t • (∑ i,
        let Y := fun x => ofRealVec ℂ (noise V F t x (unitVec i))
        lieBracket Y (lieBracket Y f)) -
    lieBracket (drift F v t) f

/-- A comparison field in labels. -/
def Approx (L V : ℝ) (F : Motion) (v : ℝ → VF) (c : ℝ → ℂ) (a b : ℝ)
    (g : ℝ → VF) (ε : ℝ) : Prop :=
  CxPer 2 L g (Icc a b) ∧
  ∃ g', CxRPer 0 L g' (Icc a b) ∧ HasDtR g g' (Icc a b) ∧
    ∀ t ∈ Ioo a b, ∀ x, ‖g' t x - generator V F v c t (g t) x‖ ≤ ε * transient (t - a)

/-- Small-noise hypothesis in a label buffer; the second alternative uses
only integrated covariance at one point (`x`), and the relative variation.
`D` in applications is positive; think upper bound on diffusion length. -/
def Quiet (V : ℝ) (F : Motion) (a b : ℝ)
    (x : R3) (r D : ℝ) : Prop :=
  (∀ t ∈ Icc a b, ∀ y ∈ closedBall x r, ‖noise V F t y‖ ≤ D) ∨
  (‖covariance V F a b x‖ ≤ D ^ 2 ∧ Frozen V F (Icc a b) x r (1 / 4))

/-- Local heat hypotheses: on a buffer of radius `r` around `x`, compare with
Gaussian at a required accuracy `δ`. The parameter `m` sets the error from
beyond the buffer. Estimates may additionally assume lower
or isotropy bounds on diffusion length, and may include tail terms. -/
structure HeatPatch (L V : ℝ) (F : Motion) (v : ℝ → VF) (c : ℝ → ℂ) (a b q K : ℝ)
    (x : R3) (r m δ : ℝ) : Prop where
  duration : 1 / K ≤ b - a
  radius : r ∈ Icc (1 / K) (L / 4)
  tail_rate : m ∈ Icc q⁻¹ K
  tolerance : δ ∈ Icc (1 / K) 1
  cov_upper : ‖covariance V F a b x‖ ≤ (q ^ 8 * r / m) ^ 2
  viscosity : ∀ t, ‖c t - 1‖ ≤ q ^ 4 * δ
  drift : DriftBound V F v a b (q ^ 4 * δ)
  frozen : Frozen V F (Icc a b) x r (q ^ 4 * δ)
  dy : ∀ t ∈ Icc a b, ∀ y ∈ closedBall x r,
    ‖fderiv ℝ (noise V F t) y‖ ≤ q ^ 4 * δ

/-- For one test field in one frame. To apply these estimates at a shorter time,
shorten the whole interval first (need the hypotheses for *that* interval). -/
structure Estimates (L V : ℝ) (F : Motion) (v : ℝ → VF) (c : ℝ → ℂ) (a b q K : ℝ)
    (w : ℝ → VF) : Prop where
  /-- Global near-contraction. -/
  sup {A : ℝ} : (∀ x, ‖w a x‖ ≤ A) → ∀ x, ‖w b x‖ ≤ (1 + q) * A
  /-- Local near-contraction. -/
  center {x r m A B} :
    r ∈ Icc (1 / K) (L / 4) → m ∈ Icc 1 K →
    Quiet V F a b x r (q ^ 6 * r / m) →
    (∀ y ∈ closedBall x r, ‖w a y‖ ≤ A) →
    (∀ y, ‖w a y‖ ≤ B) →
    ‖w b x‖ ≤ (1 + q) * A + Real.exp (-m) * B
  /-- Packet tails. -/
  outside {x s r m A B} :
    0 ≤ s → r - s ∈ Icc (1 / K) (L / 4) → r ≤ L / 4 → m ∈ Icc 1 K →
    Quiet V F a b x r (q ^ 6 * (r - s) / m) →
    0 ≤ A → (∀ y, s ≤ perDist L x y → ‖w a y‖ ≤ A) →
    (∀ y, ‖w a y‖ ≤ B) →
    ∀ y, r ≤ perDist L x y → ‖w b y‖ ≤ (1 + q) * A + Real.exp (-m) * B

  /-- Stability about an approximate solution. The loss on the residual
  can be made arbitrarily small in the exponent. -/
  approx {g ε A} :
    0 ≤ ε → Approx L V F v c a b g ε →
    (∀ x, ‖w a x - g a x‖ ≤ A) →
    ∀ x, ‖w b x - g b x‖ ≤ (1 + q) * A + ε / q ^ 4
  /-- A smooth proxy at the end of a heating interval, before full
  isotropy. -/
  proxy {x r m δ σ A} :
    HeatPatch L V F v c a b q K x r m δ →
    σ ∈ Icc (1 / K) K →
    (∀ z : R3, σ ^ 2 * ‖z‖ ^ 2 ≤ inner ℝ z (covariance V F a b x z)) →
    coordDivergence (w a) = 0 → (∀ y, ‖w a y‖ ≤ A) →
    ∃ g : VF, SpatiallyPeriodic ∞ L g ∧ coordDivergence g = 0 ∧
      (∀ y, ‖g y‖ ≤ A / q) ∧
      (∀ y, ‖fderiv ℝ g y‖ ≤ A / (q * σ)) ∧
      (∀ y ∈ closedBall x (r / 2), ‖w b y - g y‖ ≤ δ * A)

  /-- The calibrated heating estimate. -/
  calibrated {x r m δ σ A B} :
    HeatPatch L V F v c a b q K x r m δ →
    σ ∈ Icc (1 / K) K →
    ‖covariance V F a b x - (σ ^ 2) • 1‖ ≤ q * δ * σ ^ 2 →
    (∀ y ∈ closedBall x r, ‖w a y‖ ≤ A) →
    (∀ y, ‖w a y‖ ≤ B) →
    ‖w b x - heat (σ ^ 2) (w a) x‖ ≤ δ * A + Real.exp (-m) * B

  /-- Smooth comparison in a ball (radius is used also as the derivative
  scale, so take it no larger than the natural scale). -/
  stationary {x r m A B C σ ε} {g : VF} :
    r ∈ Icc (1 / K) (L / 4) → m ∈ Icc 1 K →
    ContDiff ℝ ∞ g →
    (∀ y ∈ closedBall x r, jetNorm 2 1 r g y ≤ C) →
    (∀ y ∈ closedBall x r, ‖w a y - g y‖ ≤ A) →
    (∀ y, ‖w a y‖ ≤ B) →
    (∀ t ∈ Icc a b, ∀ y ∈ closedBall x r,
      jetNorm 2 1 r (noise V F t) y ≤ r * σ) →
    σ ≤ q ^ 8 / m →
    (∀ t ∈ Ioo a b, ∀ y ∈ closedBall x r,
      jetNorm 1 1 r (drift F v t) y ≤ r * ε * transient (t - a)) →
    0 ≤ ε →
    ‖w b x - g x‖ ≤
      (1 + q) * A + Real.exp (-m) * (B + C) + (σ ^ 2 + ε) * C / q ^ 6

/-- All estimates, at a pair of allowance parameters. -/
def Law (q K : ℝ) : Prop :=
  ∀ ⦃L V F v c a b⦄, Setup L V F v c a b q K →
    ∀ ⦃w⦄, Evolves L V F v c a b w → Estimates L V F v c a b q K w

open Analysis.AsymptoticField

/-- Main passive estimates of Paper I: at any polynomial `K` and
power-small `q`, eventually `Law q K`. -/
class Theory : Prop where
  eventual [Scale] (q K : RepresentativeSequence ℝ) :
    (Ev i, 0 < q i) → q ≺ 1 →
    PolyGrowth K → Ev i, Law (q i) (K i)

/-! ## Local jets at departure

Further estimate like `Estimates.calibrated`. Here we need **smoothing** in
a dark packet setting. We don't need an accurate model; instead we ask for
jet bounds through an arbitrary fixed order. We allow arbitrarily large
ratios between the instantaneous noise lengths in different directions, and
the data at arrival to be very large in those jets. We need stronger
regularity on the coefficients (as for certain dark uses of heating).

`DepartureTheory` below also covers the case of storage: no smoothing, but
the arrival data is given with good jet bounds and we preserve these up to
an arbitrarily small power loss.
-/

/-- Drift coefficients in the noise frame: V times the physical velocity
discrepancy, read in labels. -/
def offset (V : ℝ) (F : Motion) (v : ℝ → VF) (t : ℝ) (x : R3) : C3 :=
  V • (v t (F t x) - ofRealVec ℂ (F.velocity t (F t x)))

/-- Local conditions under which arbitrarily high smooth estimates apply. -/
structure DeparturePatch (k : ℕ) (q K L V : ℝ) (F : Motion) (v : ℝ → VF)
    (a b : ℝ) (x : R3) (h r : ℝ) : Prop where
  scale : 1 / K ≤ h
  radius : r ∈ Icc (h / q ^ 20) (L / 4)
  noise_jet : ∀ t ∈ Ioo a b,
    JetBoundOn (k + 1) 2 h (fun y =>
      (noise V F t x).inverse * noise V F t y - 1) (closedBall x r) (q ^ 5)
  offset_jet : ∀ t ∈ Ioo a b,
    JetBoundOn (k + 1) 2 h (offset V F v t) (closedBall x r) (q ^ 5)
  covariance_le : ‖covariance V F a b x‖ ≤ 100 * h ^ 2

/-- High jets at an output point, if we have either
* jet bounds at input, or
* just value bounds at input, but also integrated diffusion in every direction.

Local estimate; we assume crude local bounds one order higher
(on the whole interval, with a loss `K`). -/
def DepartureLaw (k : ℕ) (q K : ℝ) : Prop :=
  ∀ ⦃L V F v c a b⦄, Setup L V F v c a b q K →
    ∀ ⦃f⦄, Evolves L V F v c a b f →
    ∀ ⦃x h r A⦄, DeparturePatch k q K L V F v a b x h r → 0 < A →
    (∀ t ∈ Icc a b, JetBoundOn (k + 1) 2 h (f t) (closedBall x r) (A * K)) →
    (JetBoundOn k 2 h (f a) (closedBall x r) A ∨
      ((∀ y ∈ closedBall x r, ‖f a y‖ ≤ A) ∧
        ∀ z : R3, q * h ^ 2 * ‖z‖ ^ 2 ≤ inner ℝ z (covariance V F a b x z))) →
    JetBoundAt k 2 h (f b) x (A / q ^ (16 * (k + 1)))

/-- Additional high-jet passive estimate at the end of a stroke. -/
class DepartureTheory : Prop where
  eventual [Scale] (k : ℕ) (q K : RepresentativeSequence ℝ) :
    (Ev i, 0 < q i) → q ≺ 1 →
    PolyGrowth K → Ev i, DepartureLaw k (q i) (K i)

/-! ## Physical/label dictionary -/

section

/-- Convert a physical viscosity into a multiplier of the nominal viscosity. -/
def viscosityRatio (V : ℝ) (ν : ℝ → ℂ) (t : ℝ) : ℂ := (V : ℂ) ^ 2 * ν t

variable {V : ℝ} {ν : ℝ → ℂ}

theorem viscosity_ratio (hV : 0 < V) : viscosity V (viscosityRatio V ν) = ν := by
  funext t
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (by exact_mod_cast hV.ne' : (V : ℂ) ≠ 0))

/-- Switch to labels from any physical solution. -/
theorem Evolves.pull {L a b : ℝ} {F : Motion} {v w : ℝ → R3 → C3}
    (hV : 0 < V) (reg : CxPer ∞ L w (Icc a b)) (pde : VorticityEquation ν v 0 w (Icc a b)) :
    Evolves L V F v (viscosityRatio V ν) a b (fun t => pullVec (F t) (w t)) :=
  ⟨w, reg, by rw [viscosity_ratio hV]; exact pde, fun _ _ => rfl⟩

end

/-! ## Noise and covariance calculations
-/

section
variable (V : ℝ) (F : Motion)

theorem noise_eq (t) (x) : noise V F t x = V⁻¹ • F.B t x := rfl

theorem smooth_noise : ContDiff ℝ ∞ (Function.uncurry (noise V F)) :=
  F.smooth_B.const_smul V⁻¹

theorem smooth_noise_at (t) : ContDiff ℝ ∞ (noise V F t) :=
  (smooth_noise ..).comp (contDiff_const.prodMk contDiff_id)

theorem continuous_noise (x) : Continuous (fun t => noise V F t x) :=
  (smooth_noise ..).continuous.comp (continuous_id.prodMk continuous_const)

theorem isPer_noise {L} (h : F.Per L) (t) : IsPer L (noise V F t) := by
  intro i x
  rw [noise_eq, h.B, noise_eq]

theorem continuous_diffusion (x) :
    Continuous (fun t => noise V F t x * transp (noise V F t x)) :=
  (continuous_noise ..).mul ((transpCLM ℝ).continuous.comp (continuous_noise ..))

theorem covariance_add (a b c x) :
    covariance V F a b x + covariance V F b c x = covariance V F a c x :=
  intervalIntegral.integral_add_adjacent_intervals
    ((continuous_diffusion ..).intervalIntegrable _ _)
    ((continuous_diffusion ..).intervalIntegrable _ _)

@[simp] theorem covariance_self (a x) : covariance V F a a x = 0 :=
  intervalIntegral.integral_same

theorem covariance_hasDerivAt (a b x) :
    HasDerivAt (fun t => covariance V F a t x)
      (noise V F b x * transp (noise V F b x)) b :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_diffusion ..).intervalIntegrable _ _)
    ((continuous_diffusion ..).stronglyMeasurableAtFilter _ _)
    (continuous_diffusion ..).continuousAt

theorem inner_covariance (a b x y) :
    inner ℝ y (covariance V F a b x y) =
      ∫ t in a..b, ‖transp (noise V F t x) y‖ ^ 2 := by
  let A : Mat 3 3 →L[ℝ] ℝ :=
    (dotCLM ℝ y).comp (ContinuousLinearMap.apply ℝ R3 y)
  rw [← dot_eq_inner]
  change A (covariance V F a b x) = _
  rw [covariance, ← A.intervalIntegral_comp_comm
    ((continuous_diffusion ..).intervalIntegrable _ _)]
  congr 1
  funext t
  change dot y (noise V F t x (transp (noise V F t x) y)) = _
  rw [← dot_transp, dot_eq_inner, real_inner_self_eq_norm_sq]

theorem inner_covariance_nonneg {a b} (hab : a ≤ b) (x y) :
    0 ≤ inner ℝ y (covariance V F a b x y) := by
  rw [inner_covariance]
  exact intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)

theorem inner_covariance_mono (a) {b c} (hbc : b ≤ c) (x y) :
    inner ℝ y (covariance V F a b x y) ≤ inner ℝ y (covariance V F a c x y) := by
  rw [← covariance_add _ _ _ b c, add_apply, inner_add_right]
  exact le_add_of_nonneg_right (inner_covariance_nonneg _ _ hbc ..)

/-- By taking a trace. -/
theorem integral_norm_noise_sq_le {a b} (hab : a ≤ b) (x) :
    (∫ t in a..b, ‖noise V F t x‖ ^ 2) ≤ 3 * ‖covariance V F a b x‖ := by
  let m (t : ℝ) (i : Fin 3) := ‖transp (noise V F t x) (unitVec i)‖
  have hm (i) : Continuous (fun t => m t i) :=
    (((transpCLM ℝ).continuous.comp (continuous_noise V F x)).clm_apply continuous_const).norm
  calc
    _ ≤ ∫ t in a..b, ∑ i, m t i ^ 2 := by
      refine intervalIntegral.integral_mono_on hab
        (((continuous_noise ..).norm.pow 2).intervalIntegrable _ _)
        ((continuous_finsetSum _ fun i _ => (hm i).pow 2).intervalIntegrable _ _) ?_
      intro t _
      rw [← norm_transp]
      exact norm_clm_sq_le _
    _ ≤ ∑ _ : Fin 3, ‖covariance V F a b x‖ := by
      rw [intervalIntegral.integral_finsetSum (f := fun i t => m t i ^ 2)
        (fun i _ => ((hm i).pow 2).intervalIntegrable ..)]
      refine Finset.sum_le_sum fun i _ => ?_
      unfold m
      rw [← inner_covariance]
      apply le_trans (real_inner_le_norm ..)
      rw [norm_unitVec, one_mul]
      simpa using (covariance V F a b x).le_opNorm (unitVec i)
    _ = _ := by rw [Fin.sum_univ_three]; ring

end

theorem covariance_le {V a b M : ℝ} {F : Motion} {x} (ha : a ≤ b)
    (hn : ∀ t ∈ Icc a b, ‖noise V F t x‖ ≤ M) :
    ‖covariance V F a b x‖ ≤ M ^ 2 * (b - a) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M ^ 2) ?_).trans ?_
  · rw [uIoc_of_le ha]
    intro t ht
    refine (norm_mul_le ..).trans ?_
    rw [norm_transp, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hn t (Ioc_subset_Icc_self ht)) 2
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)]

section
variable {V : ℝ} (hV : V ≠ 0) (F : Motion) (t : ℝ) (x : R3)
include hV

private lemma noise_right_inv :
    noise V F t x * (V • F.D t x) = 1 := by
  rw [noise_eq, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ hV, F.B_mul_D]

private lemma noise_left_mul (y : R3) :
    (V • F.D t x) * noise V F t y = F.D t x * F.B t y := by
  rw [noise_eq, smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ hV]

theorem inverse_noise : (noise V F t x).inverse = V • F.D t x :=
  ContinuousLinearMap.inverse_eq
    (noise_right_inv hV F t x) ((noise_left_mul hV F t x x).trans (F.D_mul_B t x))

theorem noise_mul_inverse :
    noise V F t x * (noise V F t x).inverse = 1 := by
  rw [inverse_noise hV, noise_right_inv hV]

/-- Relative variation, as in `Frozen`, has the diffusion scale cancel out. -/
theorem inverse_noise_mul (y : R3) :
    (noise V F t x).inverse * noise V F t y = F.D t x * F.B t y := by
  rw [inverse_noise hV, noise_left_mul hV]

end

theorem transient_pos {s} (hs : 0 < s) : 0 < transient s :=
  Real.rpow_pos_of_pos hs _

theorem one_le_transient {s} (hs : 0 < s) (hs' : s ≤ 1) : 1 ≤ transient s := by
  unfold transient
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs' (by norm_num)

/-! ## Weakening hypotheses -/

variable {L V : ℝ} {F : Motion} {v : ℝ → VF} {c : ℝ → ℂ}
variable {a b b' δ δ' q q' K K' : ℝ}

theorem FrameOK.mono {I I'} (h : FrameOK V F I K δ)
    (hI : I' ⊆ I) (hK : K ≤ K') (hδ : δ ≤ δ') :
    FrameOK V F I' K' δ' :=
  ⟨h.v_one, h.v_le.trans hK,
    fun _ ht _ => (h.speed _ (hI ht) _).trans hK,
    fun _ ht _ => (h.stretch _ (hI ht) _).trans hK,
    fun _ ht _ => (h.crude _ (hI ht) _).trans hK,
    fun _ ht _ => (h.flat _ (hI ht) _).trans hδ⟩

theorem DriftBound.mono (h : DriftBound V F v a b δ) (hb : b' ≤ b) (hδ : δ ≤ δ') :
    DriftBound V F v a b' δ' :=
  fun _ ht =>
    have s := h _ ⟨ht.1, ht.2.trans_le hb⟩
    ⟨fun x => (s.value x).trans hδ,
      fun x => (s.derivative x).trans
        (mul_le_mul_of_nonneg_right hδ (transient_pos (sub_pos.mpr ht.1)).le)⟩

theorem Frozen.mono {I I' x r r'} (h : Frozen V F I x r δ)
    (hI : I' ⊆ I) (hr : r' ≤ r) (hδ : δ ≤ δ') : Frozen V F I' x r' δ' :=
  fun _ ht _ hy => (h _ (hI ht) _ (closedBall_subset_closedBall hr hy)).trans hδ

theorem Setup.mono (h : Setup L V F v c a b q K) (hq : 0 ≤ q)
    (hq' : q ≤ q') (hK : K ≤ K') :
    Setup L V F v c a b q' K' :=
  have hδ := pow_le_pow_left₀ hq hq' 4
  { h with
    L_le := h.L_le.trans hK
    L_inv := h.L_inv.trans hK
    frame := h.frame.mono (Subset.refl _) hK hδ
    viscosity := fun t => (h.viscosity t).trans hδ
    drift := h.drift.mono le_rfl hδ }

variable {w : ℝ → VF} {ε : ℝ}

theorem Setup.subinterval (h : Setup L V F v c a b q K)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    Setup L V F v c s t q K := by
  have cl := Icc_subset_Icc hs ht
  have op := Ioo_subset_Ioo hs ht
  have m {u} (hu : u ∈ Ioo s t) : q ^ 4 * transient (u - a) ≤ q ^ 4 * transient (u - s) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hu.1) (sub_le_sub_left hs u) (by norm_num))
      (by positivity)
  exact {
    h with
    length := ⟨sub_nonneg.mpr hst, (sub_le_sub ht hs).trans h.length.2⟩
    frame := h.frame.mono cl le_rfl le_rfl
    reg := h.reg.mono cl
    sol _ hu := h.sol _ (cl hu)
    drift := fun _ hu =>
      have slice := h.drift _ (op hu)
      ⟨slice.value, fun x => (slice.derivative x).trans (m hu)⟩ }

theorem Setup.shrink (h : Setup L V F v c a b q K) (ht : b' ∈ Icc a b) :
    Setup L V F v c a b' q K :=
  h.subinterval le_rfl ht.1 ht.2

theorem Evolves.shrink (h : Evolves L V F v c a b w) (ht : b' ≤ b) :
    Evolves L V F v c a b' w := by
  have hs : Icc a b' ⊆ Icc a b := Icc_subset_Icc le_rfl ht
  obtain ⟨u, hu, hv, he⟩ := h
  exact ⟨u, hu.mono hs, HasDtR.mono hv hs, fun _ hx => he _ (hs hx)⟩

theorem Approx.shrink (h : Approx L V F v c a b w ε) (ht : b' ≤ b) :
    Approx L V F v c a b' w ε := by
  have hs : Icc a b' ⊆ Icc a b := Icc_subset_Icc le_rfl ht
  obtain ⟨hw, g, hg, hd, hr⟩ := h
  exact ⟨hw.mono hs, g, hg.mono hs, hd.mono hs, fun _ hv => hr _ ⟨hv.1, hv.2.trans_le ht⟩⟩

end VorticityPreparation.LocalizedVorticity.Passive

end

end OAI.MathematicalPhysics.NavierStokes
