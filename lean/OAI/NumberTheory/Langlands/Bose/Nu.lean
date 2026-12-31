module

public import OAI.Probability.Langlands.StandardOrZero

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The Bose measure

A Gaussian scale mixture (as in Paper VII). Depth `b > 0` corresponds to
fees given in units of `1/b`; we measure in rescaled momentum.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open MeasureTheory.Langlands Probability.Langlands

open _root_.MeasureTheory ProbabilityTheory

/-- Mixing rate on the scale `s > 0` (precision is `s²`). -/
public def mixRate (s : ℝ) : ℝ :=
  ∑' k : ℕ, 2 * (k : ℝ)^2 / s^3 * Real.exp (-(k : ℝ)^2 / (2*s^2))

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

public def mixMeasure (w : ℝ → ℝ) : Measure E :=
  mapOrZero (fun x : ℝ × E => x.1⁻¹ • x.2)
    (((volume.restrict (Set.Ioi 0)).withDensity fun s => ENNReal.ofReal (w s)).prod
      (stdGaussianOrZero E))

open Classical in
/-- Full Bose measure at depth b>0. -/
public def nu (b : ℝ) : Measure E :=
  if Nontrivial E then mixMeasure E (fun s => mixRate (b*s)) else 0

/-- Bose measure for `q`-truncated variables, `q>1`. -/
public def truncMeasure (b : ℝ) (q : ℕ) : Measure E :=
  mixMeasure E (fun s => mixRate (b*s) - mixRate (b*s/q))

end OAI.NumberTheory.Langlands.Bose
