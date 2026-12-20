module
public import OAI.NumberTheory.BSD.C04.G.I.Round
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round

open MeasureTheory ProbabilityTheory

variable {b : GRW} (r : Round b)

/-- Fractional-overlap covariance matrix for one bin (equally spaced bands). -/
def binCov : Matrix r.Grid r.Grid ℝ :=
  .of fun i j ↦ 1 - |(((i:ℕ):ℝ) - ((j:ℕ):ℝ)) * (r.eps * (1 - 4*r.eps) / r.gridN)|

/-- Probability of passing threshold in one bin. -/
def pz (z : ℝ) : ℝ :=
  (multivariateGaussian 0 r.binCov).real {x | ∃ i, r.thresh z ≤ x i}

/-- Sum of single-bin masses at z=0. -/
def pstar : ℝ := r.n * r.pz 0

def a (j : r.J) (i : ℕ) : ℝ := r.pstar * r.mult j i

end OAI.NumberTheory.BSD.C04.G.Round
