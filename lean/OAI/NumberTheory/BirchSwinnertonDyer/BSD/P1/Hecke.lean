module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Xi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Hecke.HeckeImpl

/-!
# The classical linear-character input
-/
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Common
open scoped ComplexConjugate

theorem hecke {K : Type} [Field K] [NumberField K] [Places K]
    (A : ArtinRep K) (hd : A.dim = 1) :
    ∃ f : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re →
        f s = (s * (s-1)) ^ A.invDim * Y (A.coind ℚ) s * A.euler.L s) ∧
      Differentiable ℂ f ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Set.Icc (-1) 2 → ‖f z‖ ≤ C * (1 + ‖z‖)^2) ∧
      ∃ ε : ℂ, ‖ε‖ = 1 ∧ (A = ArtinRep.triv K → ε = 1) ∧
        ∀ z : ℂ, conj (f (1 - conj z)) = ε * f z := by
  exact Hecke.line_continuation A hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
