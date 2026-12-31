module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Smooth approximation preserving periods

A tool for smooth persistence and for passing from finite to smooth regularity inputs.
No quantitative estimates needed: denote the smoothing scale by `s`; the convolution with
a bump of scale `s` is jointly `C^n` in `s` and position, even at `s=0`. Thus the usual smooth
approximants (`s` nonzero) converge as `s → 0` in the sense of `TendsCOn`.

For joint regularity we do not compute derivatives of convolution explicitly. Instead,
parameterize it as an integral over the unscaled bump and reuse the `C^n`
convolution-with-parameters theorem, taking one factor constant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

open Set Filter
open scoped Topology ContDiff

open Extensions

open MeasureTheory
open scoped Convolution

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ∞}

/-- Integrating against the constant kernel. -/
private theorem contDiff_integral {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (G : P → E → F) (hG : ContDiff ℝ n (Function.uncurry G))
    {k : Set E} (hk : IsCompact k) (hsupp : ∀ p y, y ∉ k → G p y = 0) :
    ContDiff ℝ n (fun p => ∫ y, G p y ∂μ) := by
  let L : F →L[ℝ] ℝ →L[ℝ] F := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hconv := contDiffOn_convolution_left_with_param_comp L (g := G)
    (contDiffOn_const (c := (0 : E))) isOpen_univ hk (fun p y _ => hsupp p y)
    (show LocallyIntegrable (fun _ => (1 : ℝ)) μ from continuous_const.locallyIntegrable)
    hG.contDiffOn
  have apply_one (z) : L z 1 = z := one_smul ℝ z
  simpa only [convolution_def, apply_one, contDiffOn_univ] using hconv

/-- A mollification family smooth at nonzero parameter and jointly `C^n` (through zero
parameter) whenever `f` is `C^n`. Respects translation symmetries of the input. -/
private theorem mollification [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ n f) :
    ∃ g : ℝ → E → F,
      ContDiff ℝ n (Function.uncurry g) ∧ g 0 = f ∧
      (∀ s ≠ 0, ContDiff ℝ ∞ (g s)) ∧
      (∀ s v, Function.Periodic f v → Function.Periodic (g s) v) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let b : ContDiffBump (0 : E) := default
  let φ := b.normed μ
  have hc : HasCompactSupport φ := b.hasCompactSupport_normed
  refine ⟨fun s x => ∫ y, φ y • f (x - s • y) ∂μ, ?_, ?_, ?_, ?_⟩
  · apply contDiff_integral μ (fun p : ℝ × E => fun y => φ y • f (p.2 - p.1 • y)) ?_ hc
    · intro p y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    · exact (b.contDiff_normed.comp contDiff_snd).smul
        (hf.comp ((contDiff_snd.comp contDiff_fst).sub
          ((contDiff_fst.comp contDiff_fst).smul contDiff_snd)))
  · ext x
    simp only [zero_smul, sub_zero]
    exact b.integral_normed_smul μ _
  · intro s hs
    let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
    have hint : LocallyIntegrable (fun x => f (s • x)) μ :=
      (hf.continuous.comp (continuous_const.smul continuous_id)).locallyIntegrable
    have hconv : ContDiff ℝ ∞ (φ ⋆[L, μ] fun x => f (s • x)) :=
      hc.contDiff_convolution_left L b.contDiff_normed hint
    simpa only [Function.comp_def, convolution_def, smul_sub, smul_inv_smul₀ hs] using!
      hconv.comp (show ContDiff ℝ ∞ (fun x : E => s⁻¹ • x) from contDiff_const.smul contDiff_id)
  · intro s v hv x
    simp only [add_sub_right_comm x v, hv _]

/-- Smooth approximation of a globally `C^n` function. -/
public theorem smoothApprox [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ n f) :
    ∃ g : ℕ → E → F,
      (∀ i, ContDiff ℝ ∞ (g i)) ∧
      TendsCOn n atTop g f univ ∧
      ∀ i v, Function.Periodic f v → Function.Periodic (g i) v := by
  obtain ⟨g, hg, hg0, hgS, hgP⟩ := mollification hf
  let s (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨_, fun i => hgS (s i) (by unfold s; positivity), ?_, fun i => hgP (s i)⟩
  rw [← hg0]
  intro x _
  exact ((tendsCAt_const hs).prodMk (tendsCAt_id (x := x))).andThen hg.contDiffAt.tendsCAt

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
