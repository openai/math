module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Barrier

/-!
Local normal frames and horizontal Schwarz estimate.
Constant uniform in polarization and variation, for fixed type function.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Normal gauge at one point with uniform disk estimate.
On a disk of radius r, through each orthonormal frame at its center, choose a
real-analytic orthonormal germ whose Maurer-Cartan derivative has only the
two adjacent-degree blocks; their size is bounded on the scale 1/r. -/
theorem schwarz (w : ι → ℤ) : ∃ C : ℝ, 0 < C ∧
    ∀ {B : Matrix ι ι ℂ} {F : ℂ → Fil ι} {z : ℂ} {r : ℝ}, 0 < r →
      (∀ t ∈ Metric.ball z r, GoodAt w B F t) →
      ∀ {g₀}, Ortho w B (F z) g₀ →
        ∃ g R, NormalAt w B F z g R ∧ g z = g₀ ∧ ‖R‖ ≤ C / r := by
  exact schwarz_disk w

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
