module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.CuspTools
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp.Distortion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp.Arc

/-!
Results at a cusp.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {w : ι → ℤ} {B M : Matrix ι ι ℂ} {F : ℂ → Fil ι}

/-- Uniform metric distortion in regions of diameter comparable with the height. -/
theorem Cusp.distortion (h : Cusp w B M F) (a : ℝ) :
    ∃ C : ℝ, ∀ᶠ z in high, ∀ z' : ℂ, z.im / 2 ≤ z'.im → ‖z' - z‖ ≤ a * z.im →
      ∀ g, Ortho w B (F z) g → ∀ g', Ortho w B (F z') g' →
        ‖g⁻¹ * g'‖ ≤ C := by
  exact h.distortion_result a

/-- Polynomial control of orthonormal frames on sectors. -/
theorem Cusp.ortho_growth (h : Cusp w B M F) (a : ℝ) :
    ∃ N : ℕ, ∀ᶠ z in sector a, ∀ g, Ortho w B (F z) g → ‖g‖ + ‖g⁻¹‖ ≤ z.im ^ N := by
  exact h.growth_result a

theorem Cusp.quasi (h : Cusp w B M F) : Quasi M := by
  exact h.quasi_result

/-- Holomorphic extension at the cusp, for each turn clearing
semisimple monodromy. -/
theorem Cusp.arcFrames (h : Cusp w B M F) {e : ℕ} (he : UnipTurn M e) :
    ∃ g, ArcFrames w M F e g := by
  exact h.arc_result he

theorem Cusp.isLimitFil (h : Cusp w B M F) : IsLimitFil w M F (limitFil w M F) := by
  obtain ⟨e,he⟩ := h.quasi
  obtain ⟨g,hg⟩ := h.arcFrames he
  exact hg.isLimitFil he.1

theorem Cusp.frames_limit (h : Cusp w B M F) : ∃ g, Frames w (limitFil w M F) g := by
  obtain ⟨_,g,hg,_⟩ := h.isLimitFil
  exact ⟨g,hg⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
