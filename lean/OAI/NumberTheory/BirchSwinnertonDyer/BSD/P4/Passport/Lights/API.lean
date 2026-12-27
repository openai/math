module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Lights.Beam
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Lights.Shine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Compact

/-!
# Lights theorem
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
open BSD.Common TruncPath CategoryTheory Interp

namespace Lights
open scoped Analytic

variable {D : Desk} {T : Tower} {U S : DivTable T} {n : ℕ+}

theorem lights (len : Gauge (Loop D.src)) (f : T.O ⟶ D.XΩ)
    (hf : AlgebraicGeometry.IsFinite f.scheme.left)
    (branch : S.Branch) (M : ℕ) (β : ℝ) {K : Set D.Pose} (hK : IsCompact K) :
    ∃ k : ℝ, 1 ≤ k ∧ ∀ k' : ℝ, k ≤ k' → ∀ γ, Beam len f γ S M β K k' := by
  exact lights_aux D.pose_cover len f hf branch M β hK

end Lights
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
