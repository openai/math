module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Basics
public import OAI.Analysis.VectorCalculus.Basic
public import OAI.Analysis.Calculus.JetBounds.Special
public import OAI.Analysis.Calculus.JetBounds.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Purifier bandpass filters

We use *local* approximate Fourier projectors of bounded operator norm,
modulated to a single narrow frequency packet of width about κ^.99.

Window smooth of compact support in frequency, exactly one on an
inner window.
Then spatially taper the kernel by a fixed cutoff (i.e., apply to the
field cut off on the plot).

This doesn't require a sharp tail estimate for the physical kernel.
For example, on a Gevrey envelope of sufficiently low bandwidth times
a wave, one gets reproduction or suppression (for frequencies
securely inside resp. outside the window), by Fourier integral bounds
on the cutoff envelope.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set Metric _root_.MeasureTheory
open scoped Topology ContDiff

namespace VorticityPreparation.LayerGeneration

open scoped FastVector

/-! ## Definitions -/

namespace Purify.LP

/-- A single bump, used for both the frequency window and the spatial cutoff. -/
def taper (t : ℝ) : ℂ := cutBall 0 (1 / 16) (1 / 8) t

def wave (k t : ℝ) := Complex.exp (Complex.I * (k * t : ℝ))

def wide (N t : ℝ) : ℂ :=
  ∫ r : ℝ, wave (-(2 * Real.pi * r)) t * taper (r / N)

def kernel (N k t : ℝ) : ℂ :=
  wide N t * taper t * wave (-k) t

end Purify.LP

namespace TierBudgets

variable (p : TierBudgets)

def lpWidth : ℝ := p.κ ^ (0.990 : ℝ)
attribute [trop_rule] lpWidth.eq_1
def lpKernel : ℝ → ℝ → ℂ := Purify.LP.kernel p.lpWidth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

/-- Band test at the origin on one plot. -/
def band1 (k : ℝ) (f : ℝ → E) : E :=
  ∫ t in closedBall 0 (1 / 8), p.lpKernel k t • f t

def band (i : Fin 3) (k : ℝ) (f : R3 → E) (x : R3) : E :=
  p.band1 k (fun t => f (x + t • unitVec i))

/-- Filter along the x-axis, centered on angular frequency `k`. -/
def px (k : ℝ) (f : R3 → E) := p.band 0 k f

/-- Low-pass along the y-axis. -/
def py (f : R3 → E) := p.band 1 0 f

end TierBudgets

/-! ## Main estimates (see Done) -/

open Purify.LP

namespace Purify

class LPBase (p : TierBudgets) : Prop where
  smooth (k : ℝ) : ContDiff ℝ ∞ (p.lpKernel k)
  norm (k : ℝ) : ∫ t in closedBall 0 (1 / 8), ‖p.lpKernel k t‖ ≤ p.hard

lemma LPBase.continuous {p : TierBudgets} [LPBase p] (k : ℝ) : Continuous (p.lpKernel k) :=
  (LPBase.smooth k).continuous

/-- These properties can be assumed at late Banks; see `LPTheory.good`. -/
class LPGood (p : TierBudgets) : Prop extends LPBase p where
  /-- Test on a wave with a Gevrey envelope (rate κ^.986, below packet bandwidth). -/
  test
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℝ → E} (k l : ℝ)
    (hf : ∀ j, JetBoundOn j 2 (p.κ ^ (-0.986 : ℝ))
      (fun t => wave (-l) t • f t) (Icc (-1) 1) (p.tierBudget 299999)) :
    (|l - k| ≤ p.κ ^ (0.989 : ℝ) → ‖p.band1 k f - f 0‖ ≤ p.V ^ (-10 : ℝ)) ∧
    (p.κ ^ (0.991 : ℝ) ≤ |l - k| → ‖p.band1 k f‖ ≤ p.V ^ (-10 : ℝ))

  /-- Rebound around a plane wave: local oscillation controls derivative. -/
  rebound
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : R3 → E} (hf : ContDiff ℝ 1 f)
    (k : ℝ) {x : R3} {B : E} (hB : ‖B‖ ≤ p.V) {d : ℝ}
    (hu : ∀ t : ℝ, |t| ≤ 1 → ‖f (x + t • unitVec 0)‖ ≤ p.V)
    (hd : ∀ t : ℝ, |t| ≤ 1 → ‖p.px k f (x + t • unitVec 0) - wave k t • B‖ ≤ d) :
    ‖partialDeriv 0 (p.px k f) x - (Complex.I * k) • p.px k f x‖ ≤
      p.κ ^ (1.05 : ℝ) * d + p.V⁻¹

end Purify

open scoped FastNormed

/-! ## Modulation -/

namespace Purify.LP

variable (k l s t : ℝ)

@[simp] lemma norm_wave : ‖wave k t‖ = 1 := by
  simp only [wave, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

@[simp] lemma wave_zero : wave k 0 = 1 := by simp [wave]
@[simp] lemma wave_zero' : wave 0 t = 1 := by simp [wave]

lemma wave_add : wave k (s + t) = wave k s * wave k t := by
  simp [wave, mul_add, Complex.exp_add]

lemma wave_add' : wave (k + l) t = wave k t * wave l t := by
  simp [wave, add_mul, mul_add, Complex.exp_add]

lemma wave_neg_mul : wave (-k) t * wave k t = 1 := by
  rw [← wave_add', neg_add_cancel, wave_zero']

lemma hasDerivAt_wave : HasDerivAt (wave k) (wave k t * (Complex.I * k)) t := by
  unfold wave
  simpa using
    ((((hasDerivAt_id' t).const_mul k).ofReal_comp).const_mul Complex.I).cexp

@[fun_prop] lemma continuous_wave : Continuous (wave k) := by
  unfold wave; fun_prop

end Purify.LP

namespace TierBudgets

open Purify

lemma test_band (p : TierBudgets) [LPGood p]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    (i : Fin 3) (k l : ℝ) {f : R3 → E} {x : R3}
    (hf : ∀ j, JetBoundOn j 2 (p.κ ^ (-0.986 : ℝ))
      (fun t => wave (-l) t • f (x + t • unitVec i)) (Icc (-1) 1) (p.tierBudget 299999)) :
    (|l - k| ≤ p.κ ^ (0.989 : ℝ) → ‖p.band i k f x - f x‖ ≤ p.V ^ (-10 : ℝ)) ∧
    (p.κ ^ (0.991 : ℝ) ≤ |l - k| → ‖p.band i k f x‖ ≤ p.V ^ (-10 : ℝ)) := by
  simpa only [zero_smul, add_zero, band] using
    LPGood.test (f := fun t => f (x + t • unitVec i)) k l hf

/-! ## Kernel and one-dimensional filter -/

variable (p : TierBudgets) [LPBase p] (i : Fin 3) (k : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]

section
variable {f g : ℝ → E}

omit [NormedSpace ℝ E] in
lemma integrable_band1 (hf : Continuous f) :
    IntegrableOn (fun t => p.lpKernel k t • f t) (closedBall 0 (1 / 8)) :=
  ((LPBase.continuous k).smul hf).continuousOn.integrableOn_compact (isCompact_closedBall ..)

lemma norm_band1_le {d : ℝ} (hf : ∀ t, |t| ≤ 1 / 8 → ‖f t‖ ≤ d) :
    ‖p.band1 k f‖ ≤ p.hard * d := by
  have hd := (norm_nonneg _).trans (hf 0 (by norm_num))
  calc
    _ ≤ ∫ t in closedBall 0 (1 / 8), ‖p.lpKernel k t‖ * d := by
      refine norm_integral_le_of_norm_le
        (((LPBase.continuous k).norm.mul continuous_const).continuousOn.integrableOn_compact
          (isCompact_closedBall ..)) ((ae_restrict_mem measurableSet_closedBall).mono ?_)
      intro t ht
      exact (norm_smul ..).trans_le (mul_le_mul_of_nonneg_left
        (hf t (by simpa [mem_closedBall] using ht)) (norm_nonneg _))
    _ ≤ _ := (integral_mul_const ..).trans_le
      (mul_le_mul_of_nonneg_right (LPBase.norm k) hd)

omit [LPBase p] in
lemma band1_congr (h : ∀ t, |t| ≤ 1 / 8 → f t = g t) :
    p.band1 k f = p.band1 k g := by
  exact setIntegral_congr_fun measurableSet_closedBall (fun t ht => by
    rw [h t (by simpa [mem_closedBall] using ht)])

lemma band1_add (hf : Continuous f) (hg : Continuous g) :
    p.band1 k (fun t => f t + g t) = p.band1 k f + p.band1 k g := by
  simp only [band1, smul_add]
  exact integral_add (p.integrable_band1 k hf) (p.integrable_band1 k hg)

lemma band1_sub (hf : Continuous f) (hg : Continuous g) :
    p.band1 k (fun t => f t - g t) = p.band1 k f - p.band1 k g := by
  simp only [band1, smul_sub]
  exact integral_sub (p.integrable_band1 k hf) (p.integrable_band1 k hg)

lemma band1_sum {I : Type*} (s : Finset I) {f : I → ℝ → E} (hf : ∀ j ∈ s, Continuous (f j)) :
    p.band1 k (fun t => ∑ j ∈ s, f j t) = ∑ j ∈ s, p.band1 k (f j) := by
  simp only [band1, Finset.smul_sum]
  exact integral_finsetSum s (fun j hj => p.integrable_band1 k (hf j hj))

omit [LPBase p] in
lemma band1_smul (a : ℂ) (f : ℝ → E) :
    p.band1 k (fun t => a • f t) = a • p.band1 k f := by
  simp only [band1, smul_comm _ a, integral_smul]

omit [LPBase p] in
lemma band1_real_smul (a : ℝ) (f : ℝ → E) :
    p.band1 k (fun t => a • f t) = a • p.band1 k f := by
  simp only [band1, smul_comm _ a, integral_smul]

lemma band1_map [CompleteSpace E] [CompleteSpace F] (hf : Continuous f) (L : E →L[ℂ] F) :
    p.band1 k (fun t => L (f t)) = L (p.band1 k f) := by
  unfold band1
  simp_rw [← map_smul]
  exact L.integral_comp_comm (p.integrable_band1 k hf)

end

/-! ## Spatial filter -/

variable {f g : R3 → E}

omit [NormedSpace ℝ E] [NormedSpace ℂ E] in
private lemma line_continuous (hf : Continuous f) (x : R3) :
    Continuous (fun t : ℝ => f (x + t • unitVec i)) :=
  hf.comp (by fun_prop)

lemma norm_band_le {x : R3} {d : ℝ}
    (hf : ∀ y ∈ Metric.closedBall x (1 / 8), ‖f y‖ ≤ d) :
    ‖p.band i k f x‖ ≤ p.hard * d :=
  p.norm_band1_le k (fun _ ht => hf _ (by simpa [Metric.mem_closedBall, norm_smul] using ht))

omit [LPBase p] in
lemma band_congr {x : R3} (h : EqOn f g (Metric.closedBall x (1 / 8))) :
    p.band i k f x = p.band i k g x :=
  p.band1_congr k (fun _ ht => h (by simpa [Metric.mem_closedBall, norm_smul] using ht))

lemma band_add (hf : Continuous f) (hg : Continuous g) (x : R3) :
    p.band i k (fun y => f y + g y) x = p.band i k f x + p.band i k g x :=
  p.band1_add k (line_continuous i hf x) (line_continuous i hg x)

lemma band_sub (hf : Continuous f) (hg : Continuous g) (x : R3) :
    p.band i k (fun y => f y - g y) x = p.band i k f x - p.band i k g x :=
  p.band1_sub k (line_continuous i hf x) (line_continuous i hg x)

lemma band_sum {I : Type*} (s : Finset I) {f : I → R3 → E} (hf : ∀ j ∈ s, Continuous (f j)) (x : R3) :
    p.band i k (fun y => ∑ j ∈ s, f j y) x = ∑ j ∈ s, p.band i k (f j) x :=
  p.band1_sum k s (fun j hj => line_continuous i (hf j hj) x)

omit [LPBase p] in
lemma band_smul (a : ℂ) (f : R3 → E) (x : R3) :
    p.band i k (fun y => a • f y) x = a • p.band i k f x :=
  p.band1_smul k a _

omit [LPBase p] in
lemma band_real_smul (a : ℝ) (f : R3 → E) (x : R3) :
    p.band i k (fun y => a • f y) x = a • p.band i k f x :=
  p.band1_real_smul k a _

lemma band_map [CompleteSpace E] [CompleteSpace F] (hf : Continuous f) (L : E →L[ℂ] F) (x : R3) :
    p.band i k (fun y => L (f y)) x = L (p.band i k f x) :=
  p.band1_map k (line_continuous i hf x) L

lemma norm_band_sub_le (hf : Continuous f) (hg : Continuous g)
    {x : R3} {d : ℝ} (h : ∀ y ∈ Metric.closedBall x (1 / 8), ‖f y - g y‖ ≤ d) :
    ‖p.band i k f x - p.band i k g x‖ ≤ p.hard * d := by
  rw [← p.band_sub i k hf hg]
  exact p.norm_band_le i k h

end TierBudgets

/-! ## Continuity and differentiation -/

namespace TierBudgets

open Purify
variable (p : TierBudgets) [LPBase p] (i : Fin 3) (k : ℝ)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

lemma continuousOn_band1 {X : Type*} [TopologicalSpace X]
    {f : X → ℝ → E} {s : Set X}
    (hf : ContinuousOn (Function.uncurry f) (s ×ˢ closedBall 0 (1 / 8))) :
    ContinuousOn (fun x => p.band1 k (f x)) s := by
  apply continuousOn_compact_integral (isCompact_closedBall ..)
  exact ((LPBase.continuous k).comp continuous_fst).continuousOn.smul
    (hf.comp continuous_swap.continuousOn (fun _ h => ⟨h.2, h.1⟩))

variable {f : R3 → E}

@[fun_prop] lemma continuous_band (hf : Continuous f) : Continuous (p.band i k f) :=
  continuousOn_univ.mp (p.continuousOn_band1 k
    ((hf.comp (by fun_prop : Continuous
      (fun v : R3 × ℝ => v.1 + v.2 • unitVec i))).continuousOn))

private theorem joint_band {m : ℕ∞ω} (hm : m ≤ ∞) (hf : ContDiff ℝ m f) (x : R3) :
    JointC m (closedBall 0 (1 / 8))
      (fun t y => p.lpKernel k t • f (y + t • unitVec i)) x := fun _ _ =>
  ((((LPBase.smooth k).of_le hm).comp contDiff_fst).smul
    (hf.comp (contDiff_snd.add (contDiff_fst.smul contDiff_const)))).contDiffAt

lemma contDiff_band {m : ℕ∞ω} (hm : m ≤ ∞) (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (p.band i k f) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (p.joint_band i k hm hf x).integral_contDiffAt volume (isCompact_closedBall ..) hm

lemma fderiv_band (hf : ContDiff ℝ 1 f) (x : R3) :
    fderiv ℝ (p.band i k f) x = p.band i k (fderiv ℝ f) x := by
  refine ((p.joint_band i k (by simp) hf x).integral_hasFDerivAt volume
    (isCompact_closedBall ..) le_rfl).fderiv.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun t =>
    (((hf.differentiable one_ne_zero _).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const _)).const_smul _).fderiv)

lemma pd_band [CompleteSpace E] (j : Fin 3) (hf : ContDiff ℝ 1 f) (x : R3) :
    partialDeriv j (p.band i k f) x = p.band i k (partialDeriv j f) x := by
  unfold partialDeriv
  rw [p.fderiv_band i k hf]
  let L : (R3 →L[ℝ] E) →L[ℂ] E :=
    { toFun := fun D => D (unitVec j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (ContinuousLinearMap.apply ℝ E (unitVec j)).continuous }
  exact (p.band_map i k (hf.continuous_fderiv one_ne_zero) L x).symm

end TierBudgets

end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
