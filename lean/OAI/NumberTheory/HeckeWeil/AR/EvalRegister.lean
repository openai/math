module
public import OAI.NumberTheory.HeckeWeil.AR.Register
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR
open MeasureTheory

universe u v

/-- Compactly parametrized evaluations use this probability space:
compact Hausdorff, regular Borel probability with full support. -/
structure EvalSpace where
  Ω : Type u
  [topology : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  [t2 : T2Space Ω]
  [measurable : MeasurableSpace Ω]
  [borel : BorelSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  [regular : μ.Regular]
  [support : μ.IsOpenPosMeasure]

attribute [instance] EvalSpace.topology EvalSpace.compact EvalSpace.t2
attribute [instance] EvalSpace.measurable EvalSpace.borel EvalSpace.prob
attribute [instance] EvalSpace.regular EvalSpace.support

/-- Single arithmetic register, with evaluations on common spaces `Γ`.
The specialized length `t * len x` is unchanged at each evaluation.
Since each evaluation gives a valuation on the whole local lattice, its
lengths in windows satisfy the same cut rules as ordinary length; the
compatibility with translation is `eval_shift`. -/
structure EvalRegister {ι : Type v} (ν : ι → ℝ) (Γ : ι → EvalSpace.{u}) extends
    Register.{u} ν where
  eval (i : ι) : (Γ i).Ω → Val (X i)
  eval_cont (i : ι) (x : X i) : Continuous (eval i · x)
  eval_mean (i : ι) (x : X i) : ∫ ω, eval i ω x ∂(Γ i).μ = len x
  eval_shift (i : ι) (ω : (Γ i).Ω) (x : X i) (s : ℝ) :
    eval i ω (shift x s) = eval i ω x + total L * s
  eval_spec (i : ι) (ω : (Γ i).Ω) (x : L) {t : ℝ} (ht : 0 ≤ t) :
    eval i ω (spec i x t) = t * len x

end OAI.NumberTheory.HeckeWeil.AR
