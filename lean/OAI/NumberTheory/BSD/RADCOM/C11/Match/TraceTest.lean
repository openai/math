module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

/-- Two halves. -/
abbrev Twin (r : ℕ) := (Fin r → ℝ) × (Fin r → ℝ)

/-- Covariance sum over axes. -/
def traceTest {r : ℕ} {ι : Type} [Finite ι] (T : Twin r →ₗ[ℝ] QCol ι) : HMat ι :=
  (∑ i : Fin r, (T (Pi.single i 1, 0)).cov) + ∑ i : Fin r, (T (0, Pi.single i 1)).cov

end OAI.NumberTheory.BSD.RADCOM.C11
