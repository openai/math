module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.TangentPlot
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SeedBoundary
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Velocity and residue at the boundary
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems Matrix
open Period

open HodgeMetric Transport
open scoped Real Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
variable {I : Type} [DecidableEq I] [Fintype I]
variable {H : Hall} (j : Pass H B.D)

/-- de Rham residue pulled back along j, as a matrix over the base. -/
def pulledResidue (V : PeriodVariation B I) : Matrix I I H.A :=
  ((V.ω none).map B.base.ψ).map j.ψ

lemma pulledResidue_eval (V : PeriodVariation B I) (s : H.Mark) :
    (pulledResidue j V).map (H.eval s) = V.res (B.D.loc (j.lift s)) := j.eval_matrix _ _

variable [Tangent.Current] {b : NearbyMark B} {V : PeriodVariation B I} (c : BoundaryVariation b V)

lemma Velocity.pulled (g : Plot H) :
    Velocity g (c.panel.pull j) (V.boundaryEval (j.plot g)) :=
  fun r => hasDerivAt_pi.mp (hasDerivAt_pi.mp (c.fits (j.plot g)) r)

lemma pulledResidue_spin (s : H.Mark) :
    ((c.panel.pull j).P s).val * (pulledResidue j V).map (H.eval s) =
      ((2 * π * Complex.I : ℂ)⁻¹ • c.nc) * ((c.panel.pull j).P s).val := by
  rw [Matrix.smul_mul,pulledResidue_eval]
  change (c.P (j.lift s)).val * _ =
    _ • (c.N.map _ * (c.P (j.lift s)).val)
  rw [← c.residue, inv_smul_smul₀]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
