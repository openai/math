module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Ell
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tate.TateMarks

/-!
# Analytic facts from the Tate formula

Joint analyticity of Weierstrass coordinates, polar part at zero,
and arithmetic q-expansions.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell
open Filter UpperHalfPlane Topology
open scoped LaurentSeries

variable {τ : ℍ} {z : ℂ}

theorem joint_x (h : z ∉ lattice τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ x (ofComplex p.1) p.2) ((τ:ℂ),z) := by
  exact Tate.joint_x h

theorem joint_y (h : z ∉ lattice τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ y (ofComplex p.1) p.2) ((τ:ℂ),z) := by
  exact Tate.joint_y h

theorem pole (τ : ℍ) :
    ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g ((τ:ℂ),0) ∧ g ((τ:ℂ),0) = 0 ∧
      ∀ᶠ p in 𝓝 ((τ:ℂ),(0:ℂ)), x (ofComplex p.1) p.2 = 1/(rho*p.2)^2 + g p := by
  exact Tate.pole τ


theorem series_x (N : ℕ) [NeZero N] :
    ∃ s : Mark N → ℂ⸨X⸩,
      (∀ t, ∀ᶠ τ : ℍ in atImInfty, Reads (s t) (qp N τ) (x τ (loc t τ))) ∧
      (∀ t σ, coeffMap σ (s t) = s (t.act (dmat N σ))) ∧
      ∀ t, 0 ≤ (s t).orderTop ∧
        ∃ d : ℕ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * (s t).coeff i) := by
  exact Tate.series_x N

theorem series_y (N : ℕ) [NeZero N] :
    ∃ s : Mark N → ℂ⸨X⸩,
      (∀ t, ∀ᶠ τ : ℍ in atImInfty, Reads (s t) (qp N τ) (y τ (loc t τ))) ∧
      (∀ t σ, coeffMap σ (s t) = s (t.act (dmat N σ))) ∧
      ∀ t, 0 ≤ (s t).orderTop ∧
        ∃ d : ℕ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * (s t).coeff i) := by
  exact Tate.series_y N

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell
