module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import OAI.Analysis.VectorCalculus.ScopedInstances
public import OAI.Analysis.PotentialTheory.BiotSavart.NewtonianKernel
public import OAI.Analysis.Calculus.JetBounds.Definition

import Mathlib.MeasureTheory.Integral.Bochner.Set
public import OAI.Analysis.Calculus.JointSpatial.Calculus


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.PotentialTheory

@[expose] public noncomputable section

open Set Filter Metric _root_.MeasureTheory
open scoped Topology ContDiff

namespace BiotSavart

open scoped FastNormed FastVector

section
variable {d : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Kernel family of potential order `s`: estimates, support and compatibility
of cutoffs. Constants (size and inverse radius) both bounded by `C`. -/
structure RieszBound (s C : ℝ) (K : ℝ → V d → E) : Prop where
  one_le : 1 ≤ C
  jetNorm (L) {x} (hx : x ≠ 0) (k) :
    JetBoundAt k 2 (‖x‖ / C) (K L) x (C * ‖x‖ ^ (s - (d : ℝ)))
  near {L x} : (L ≤ 0 ∨ ‖x‖ < L / 4) → K L x = K 0 x
  far {L x} : 0 < L → 3 * L / 8 < ‖x‖ → K L x = 0

def kconv (K : V d → E →L[ℝ] F) (f : V d → E) (x : V d) : F :=
  ∫ y, K (x - y) (f y)

/-- Spatial derivative of the kernel (arguments flipped for convolution). -/
def kd (K : V d → E →L[ℝ] F) (x : V d) : E →L[ℝ] V d →L[ℝ] F :=
  (fderiv ℝ K x).flip

def kernelTail (K : ℝ → V d → E) (L r : ℝ) : V d → E := K L - K r

/-- Surface area of the unit sphere. -/
def shellC (d : ℕ) : ℝ :=
  d * volume.real (ball (0 : V d) 1)

/-- At x, radial upper bounds in kernel integrals may be restricted to radius D. -/
def SeesAtMost (L D : ℝ) (f : V d → E) (x : V d) : Prop :=
  (0 < L ∧ 3 * L / 8 ≤ D) ∨ Function.support f ⊆ closedBall x D

/-- Constants for estimates on the derivative of a potential of order 1. -/
def singularC (d : ℕ) (C : ℝ) : ℝ :=
  2 ^ 21 * C ^ 4 * shellC d

theorem RieszBound.conv_congr {K : ℝ → V d → E →L[ℝ] F} {s C} (hK : RieszBound s C K)
    {L} (hL : 0 < L) {f g : V d → E} {x} (h : EqOn f g (closedBall x (3 * L / 8))) :
    kconv (K L) f x = kconv (K L) g x := by
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases hy : y ∈ closedBall x (3 * L / 8)
  · rw [h hy]
  · rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy
    rw [hK.far hL hy]
    rfl

theorem RieszBound.tail_far {s C L r : ℝ} {x : V d}
    {K : ℝ → V d → E} (h : RieszBound s C K)
    (hr : 0 < r) (hrL : r ≤ L) (hx : 3 * L / 8 < ‖x‖) :
    kernelTail K L r x = 0 := by
  have hx' : 3 * r / 8 < ‖x‖ := by linarith
  rw [kernelTail, Pi.sub_apply, h.far (hr.trans_le hrL) hx, h.far hr hx', sub_self]

namespace RieszTheory

/-! Radial integration with center x and distance cutoff.
We use closed balls (boundary choice doesn't matter here). -/

class Shell (d : ℕ) : Prop where
  shellC_pos [NeZero d] : 0 < shellC d
  ball_power [NeZero d] {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (x : V d) :
    IntegrableOn (fun y => dist x y ^ (s - (d : ℝ))) (closedBall x R) ∧
    ∫ y in closedBall x R, dist x y ^ (s - (d : ℝ)) = shellC d * (R ^ s / s)
  exterior_power [NeZero d] {s r : ℝ} (hs : s < 0) (hr : 0 < r) (x : V d) :
    IntegrableOn (fun y => dist x y ^ (s - (d : ℝ))) (ball x r)ᶜ ∧
    ∫ y in (ball x r)ᶜ, dist x y ^ (s - (d : ℝ)) = shellC d * (r ^ s / (-s))
  annulus_power [NeZero d] (s : ℝ) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) (x : V d) :
    IntegrableOn (fun y => dist x y ^ (s - (d : ℝ))) (closedBall x R \ ball x r) ∧
    ∫ y in closedBall x R \ ball x r, dist x y ^ (s - (d : ℝ)) =
      shellC d * (if s = 0 then Real.log (R / r) else (R ^ s - r ^ s) / s)

class Kernel (s C : ℝ) (K : ℝ → V d → E) : Prop where
  pos (h : RieszBound s C K) : 0 < C
  norm_le (h : RieszBound s C K) (L) {x} (hx : x ≠ 0) :
    ‖K L x‖ ≤ C * ‖x‖ ^ (s - (d : ℝ))
  smooth (h : RieszBound s C K) (L) {x} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (K L) x
  near_le (h : RieszBound s C K) {L x} (hx : ‖x‖ ≤ L / 4) : K L x = K 0 x
  hasCompactSupport (h : RieszBound s C K) {L} (hL : 0 < L) : HasCompactSupport (K L)
  fderiv (h : RieszBound s C K) :
    RieszBound (s - 1) (64 * C ^ 2) (fun L => fderiv ℝ (K L))
  tail_smooth (h : RieszBound s C K) (L r) : ContDiff ℝ ∞ (kernelTail K L r)
  tail_zero (h : RieszBound s C K) {L r x} (hr : L ≤ 0 ∨ r ≤ L)
      (hx : ‖x‖ ≤ r / 4) : kernelTail K L r x = 0
  tail_jetNorm (h : RieszBound s C K) {L r} (hr : L ≤ 0 ∨ r ≤ L) (x) (k) :
    JetBoundAt k 2 (max ‖x‖ (r / 4) / C) (kernelTail K L r) x
      (2 * C * (max ‖x‖ (r / 4)) ^ (s - (d : ℝ)))
  locallyIntegrable (h : RieszBound s C K) (hs : 0 < s) (L) : LocallyIntegrable (K L) volume

class Convolution (C : ℝ) (K : ℝ → V d → E →L[ℝ] F) : Prop where
  kd {s} (h : RieszBound s C K) :
    RieszBound (s - 1) (64 * C ^ 2) (fun L => kd (K L))
  conv_int {s} (h : RieszBound s C K) (hs : 0 < s)
      {f} (hf : Continuous f) {L} (hc : 0 < L ∨ HasCompactSupport f) (x) :
    Integrable (fun y => K L (x - y) (f y))
  contDiff_conv {s} (h : RieszBound s C K) (hs : 0 < s) {n : ℕ∞}
      {f} (hf : ContDiff ℝ n f) {L} (hc : 0 < L ∨ HasCompactSupport f) :
    ContDiff ℝ n (kconv (K L) f)
  cx_conv {T : Type} [TopologicalSpace T]
      {s} (h : RieszBound s C K) (hs : 0 < s) {n : ℕ∞}
      {f} {S : Set T} (hf : SpatialContDiffOn n f (S ×ˢ univ)) {L}
      (hc : 0 < L ∨ ∃ B, IsCompact B ∧ ∀ t ∈ S, Function.support (f t) ⊆ B) :
    SpatialContDiffOn n (fun t => kconv (K L) (f t)) (S ×ˢ univ)
  conv_add {s} (h : RieszBound s C K) (hs : 0 < s)
      {f g} (hf : Continuous f) (hg : Continuous g) {L}
      (hc : 0 < L ∨ HasCompactSupport f ∧ HasCompactSupport g) :
    kconv (K L) (f + g) = kconv (K L) f + kconv (K L) g
  conv_sub {s} (h : RieszBound s C K) (hs : 0 < s)
      {f g} (hf : Continuous f) (hg : Continuous g) {L}
      (hc : 0 < L ∨ HasCompactSupport f ∧ HasCompactSupport g) :
    kconv (K L) (f - g) = kconv (K L) f - kconv (K L) g
  partialDeriv_conv {s} (h : RieszBound s C K) (hs : 0 < s)
      {f} (hf : ContDiff ℝ 1 f) {L} (hc : 0 < L ∨ HasCompactSupport f) (i) :
    partialDeriv i (kconv (K L) f) = kconv (K L) (partialDeriv i f)
  split_conv {s} (h : RieszBound s C K) (hs : 0 < s)
      {f} (hf : Continuous f) {L} (hc : 0 < L ∨ HasCompactSupport f) {r} (hr : 0 < r) :
    kconv (K L) f = kconv (K r) f + kconv (kernelTail K L r) f
  tail_int {s} (h : RieszBound s C K)
      {f} (hf : Continuous f) {L} (hc : 0 < L ∨ HasCompactSupport f) {r} (hr : 0 < r) (x) :
    Integrable (fun y => kernelTail K L r (x - y) (f y))
  fderiv_tail_conv {s} (h : RieszBound s C K)
      {f} (hf : Continuous f) {L} (hc : 0 < L ∨ HasCompactSupport f) {r} (hr : 0 < r) :
    ContDiff ℝ ∞ (kconv (kernelTail K L r) f) ∧
    fderiv ℝ (kconv (kernelTail K L r) f) =
      kconv (kernelTail (fun L => BiotSavart.kd (K L)) L r) f
  away {s} (h : RieszBound s C K)
      {f} (hf : Continuous f) {L} (hc : 0 < L ∨ HasCompactSupport f) {x} (hx : x ∉ tsupport f) :
    Integrable (fun y => K L (x - y) (f y)) ∧
    ContDiffAt ℝ ∞ (kconv (K L) f) x ∧
    fderiv ℝ (kconv (K L) f) x = kconv (BiotSavart.kd (K L)) f x
  norm_conv_le {s} (h : RieszBound s C K) [NeZero d] (hs : 0 < s) {f : V d → E}
      {L D : ℝ} (hD : 0 < D) {x} (hsees : SeesAtMost L D f x)
      {A} (hA : ∀ y ∈ closedBall x D, ‖f y‖ ≤ A) :
    ‖kconv (K L) f x‖ ≤ shellC d * C * (D ^ s / s) * A
  jetNorm_conv {s} (h : RieszBound s C K) [NeZero d] (hs : 0 < s)
      {f} {k : ℕ} (hf : ContDiff ℝ k f)
      {L D : ℝ} (hD : 0 < D) {x} (hsees : SeesAtMost L D f x)
      {σ ρ A} (hA : JetBoundOn k σ ρ f (closedBall x D) A) :
    JetBoundAt k σ ρ (kconv (K L) f) x (shellC d * C * (D ^ s / s) * A)
  jetNorm_conv_far {s} (h : RieszBound s C K) (hs : s ≤ d)
      {f} (hf : Continuous f) {D} (hc : Function.support f ⊆ closedBall 0 D)
      {r} (hr : 0 < r) {x} (hx : D + r ≤ ‖x‖) (L k) :
    JetBoundAt k 2 (r / C) (kconv (K L) f) x (C * r ^ (s - (d : ℝ)) * ∫ y, ‖f y‖)
  jetNorm_tail_one (h : RieszBound 1 C K) [NeZero d]
      {f} (hf : Continuous f) {L D} (hD : 0 < D) {x} (hsees : SeesAtMost L D f x)
      {r} (hr : 0 < r) (hL : L ≤ 0 ∨ r ≤ L)
      {A} (ha : ∀ y ∈ closedBall x D, ‖f y‖ ≤ A) (k : ℕ) :
    JetBoundAt k 2 (r / (4 * C)) (kconv (kernelTail K L r) f) x (2 * C * shellC d * D * A)
  jetNorm_tail_zero (h : RieszBound 0 C K) [NeZero d]
      {f} (hf : Continuous f) {L D x} (hsees : SeesAtMost L D f x)
      {r} (hr : 0 < r) (hD : r ≤ D) (hL : L ≤ 0 ∨ r ≤ L)
      {A} (ha : ∀ y ∈ closedBall x D, ‖f y‖ ≤ A) (k : ℕ) :
    JetBoundAt k 2 (r / (4 * C)) (kconv (kernelTail K L r) f) x
      (6 * C * shellC d * (1 + Real.log (D / r)) * A)

  smooth_joint {s} (h : RieszBound s C K) (hs : 0 < s) {n : ℕ∞}
      {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
      {f} (hf : ContDiff ℝ n (Function.uncurry f)) {L}
      (hc : 0 < L ∨ ∃ B, IsCompact B ∧ ∀ t, Function.support (f t) ⊆ B) :
    ContDiff ℝ n (fun p : T × V d => kconv (K L) (f p.1) p.2)
  fderiv_param {s} (h : RieszBound s C K) (hs : 0 < s)
      {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
      {f} (hf : ContDiff ℝ 1 (Function.uncurry f)) {L}
      (hc : 0 < L ∨ ∃ B, IsCompact B ∧ ∀ t, Function.support (f t) ⊆ B)
      (t : T) (v x) :
    fderiv ℝ (fun t => kconv (K L) (f t) x) t v =
      kconv (K L) (fun y => fderiv ℝ (fun t => f t y) t v) x
  /-- The estimate for a simple translation of variables following the observer. -/
  jetNorm_param {s} (h : RieszBound s C K) (hs : 0 < s) [NeZero d]
      {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
      {k : ℕ} {f} (hf : ContDiff ℝ k (Function.uncurry f))
      {t : T} {x} (hx : ContDiff ℝ k x)
      {L D} (hD : 0 < D)
      (hc : 0 < L ∧ 3 * L / 8 ≤ D ∨
        ∀ t', Function.support (f t') ⊆ closedBall (x t) D)
      {σ ρ A} (hA : ∀ y, ‖y‖ ≤ D → JetBoundAt k σ ρ (fun t => f t (x t - y)) t A) :
    JetBoundAt k σ ρ (fun t => kconv (K L) (f t) (x t)) t
      (shellC d * C * (D ^ s / s) * A)

  /-- Joint estimates, retaining spatial decay for compact sources. -/
  jetNorm_joint_decay {s} (h : RieszBound s C K)
      (hs : 0 < s) (hs' : s ≤ d) [NeZero d]
      {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
      {k : ℕ} {f} (hf : ContDiff ℝ k f) {D} (hD : 0 < D)
      (hc : ∀ t, Function.support (fun y => f (t, y)) ⊆ closedBall 0 D)
      {t : T} {σ ρ A} (hA : ∀ y, JetBoundAt k σ ρ f (t, y) A)
      (L x) :
    JetBoundAt k σ ρ (fun p => kconv (K L) (fun y => f (p.1, y)) p.2) (t, x)
      (shellC d * C * ((3 * D) ^ d / s) * A / (D + ‖x‖) ^ ((d : ℝ) - s))

class Singular (C : ℝ) (K : ℝ → V d → E →L[ℝ] F) : Prop where
  /-- Differentiation of a mild singularity. Higher orders of input regularity:
  `PotentialTheory.BiotSavart.RieszBound.contDiff_conv_succ`. -/
  gain_conv [NeZero d] {s} (h : RieszBound s C K) (hs : 1 < s)
      {f} (hf : Continuous f) {L} (hc : 0 < L ∨ HasCompactSupport f) :
    ContDiff ℝ 1 (kconv (K L) f) ∧
    fderiv ℝ (kconv (K L) f) = kconv (kd (K L)) f

  /-- Derivative of a potential. Splitting at `r`: from the tail, a borderline
  log loss against the sup norm; locally, a Hölder seminorm controls the
  singular integral by cancellation. -/
  log_bound [NeZero d] (h : RieszBound 1 C K) {f} (hf : Continuous f)
      {L D r} {x} (hsees : SeesAtMost L D f x)
      (hr : 0 < r) (hD : r ≤ D)
      {A} (hA : ∀ y ∈ closedBall x D, ‖f y‖ ≤ A) {α} (hα : (0 : ℝ) < α)
      {B} (hB : ∀ y ∈ closedBall x r, dist (f x) (f y) ≤ B * dist x y ^ α) :
    DifferentiableAt ℝ (kconv (K L) f) x ∧
    ‖fderiv ℝ (kconv (K L) f) x‖ ≤ singularC d C *
      ((1 + Real.log (D / r)) * A + (r ^ α / α) * B)
  schauder_fixed_point [NeZero d] (h : RieszBound 1 C K)
      {f : V d → E} {L} (hc : 0 < L ∨ HasCompactSupport f)
      {α} (hα : α ∈ Ioo (0 : ℝ) 1)
      {B} (hB : ∀ x y, dist (f x) (f y) ≤ B * dist x y ^ α) :
    ContDiff ℝ 1 (kconv (K L) f) ∧ ∀ x y,
      dist (fderiv ℝ (kconv (K L) f) x) (fderiv ℝ (kconv (K L) f) y) ≤
        singularC d C / (α * (1 - α)) * B * dist x y ^ α

end RieszTheory

end

class RieszTheory : Prop where
  radial (d) : RieszTheory.Shell d
  kernel {d} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s C)
      (K : ℝ → V d → E) : RieszTheory.Kernel s C K
  conv {d} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      (C) (K : ℝ → V d → E →L[ℝ] F) : RieszTheory.Convolution C K
  singular {d} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      (C) (K : ℝ → V d → E →L[ℝ] F) : RieszTheory.Singular C K

attribute [instance] RieszTheory.radial RieszTheory.kernel RieszTheory.conv
  RieszTheory.singular

export RieszTheory.Shell (shellC_pos ball_power exterior_power annulus_power)

namespace RieszBound
export RieszTheory.Kernel (pos norm_le smooth near_le hasCompactSupport fderiv tail_smooth
  tail_zero tail_jetNorm locallyIntegrable)
export RieszTheory.Convolution (kd conv_int contDiff_conv cx_conv conv_add
  conv_sub partialDeriv_conv split_conv tail_int fderiv_tail_conv
    away norm_conv_le jetNorm_conv jetNorm_conv_far
  jetNorm_tail_one jetNorm_tail_zero smooth_joint fderiv_param jetNorm_param jetNorm_joint_decay)
export RieszTheory.Singular (gain_conv log_bound schauder_fixed_point)
end RieszBound

namespace RieszTheory

variable {d : ℕ} {r R : ℝ}

lemma integrable_max_dist (hr : 0 < r) (x : V d) (R : ℝ) :
    IntegrableOn (fun y => (max (dist x y) r ^ d)⁻¹) (closedBall x R) := by
  have hc : Continuous (fun y => (max (dist x y) r ^ d)⁻¹) :=
    (((continuous_const.dist continuous_id).max continuous_const).pow d).inv₀
      (fun y => pow_ne_zero _ (hr.trans_le (le_max_right _ _)).ne')
  exact hc.continuousOn.integrableOn_compact (isCompact_closedBall ..)

lemma integral_max_dist [RieszTheory] [NeZero d] (hr : 0 < r) (hR : r ≤ R) (x : V d) :
    ∫ y in closedBall x R, (max (dist x y) r ^ d)⁻¹ =
      shellC d * ((d : ℝ)⁻¹ + Real.log (R / r)) := by
  let f := fun y => (max (dist x y) r ^ d)⁻¹
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have h₁ : ∫ y in ball x r, f y = shellC d * (d : ℝ)⁻¹ := by
    have he : EqOn f (fun _ => (r ^ d)⁻¹) (ball x r) := by
      intro y hy
      dsimp [f]
      rw [dist_comm, max_eq_right (mem_ball.mp hy).le]
    rw [setIntegral_congr_fun measurableSet_ball he, setIntegral_const, smul_eq_mul,
      shellC, measureReal_def, Measure.addHaar_ball volume x hr.le,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le d), measureReal_def]
    field_simp
  have he : EqOn f (fun y => dist x y ^ (0 - (d : ℝ))) (closedBall x R \ ball x r) := by
    intro y hy
    have hy' : r ≤ dist x y := by
      rw [dist_comm]
      exact not_lt.mp hy.2
    dsimp [f]
    rw [max_eq_left hy', zero_sub, Real.rpow_neg dist_nonneg, Real.rpow_natCast]
  have hs : ball x r ⊆ closedBall x R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hR)
  rw [mul_add, add_comm, ← h₁, ← sub_eq_iff_eq_add,
    ← setIntegral_sdiff measurableSet_ball (integrable_max_dist hr x R) hs,
    setIntegral_congr_fun (measurableSet_closedBall.diff measurableSet_ball) he,
    (Shell.annulus_power 0 hr hR x).2, ite_eq_left rfl]

end RieszTheory

theorem RieszBound.contDiff_conv_succ [RieszTheory] {d : ℕ} [NeZero d]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℝ → V d → E →L[ℝ] F}
    {s C} (h : RieszBound s C K) (hs : 1 < s)
    {k : ℕ∞} {f} (hf : ContDiff ℝ k f) {L} (hc : 0 < L ∨ HasCompactSupport f) :
    ContDiff ℝ ((k + 1 : ℕ∞) : ℕ∞ω) (kconv (K L) f) := by
  obtain ⟨cd, eq⟩ := h.gain_conv hs hf.continuous hc
  rw [WithTop.coe_add, WithTop.coe_one, contDiff_succ_iff_fderiv, eq]
  exact ⟨cd.differentiable (by simp), by simp, h.kd.contDiff_conv (sub_pos.mpr hs) hf hc⟩

end BiotSavart

end

end OAI.Analysis.PotentialTheory
