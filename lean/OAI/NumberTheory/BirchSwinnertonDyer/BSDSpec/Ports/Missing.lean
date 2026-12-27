module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler

/-!
# Puncture corrections

Convention `z = s − 1`; so center z = 0. The product D always uses s.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
open Abelian

/-- Inverse local factor of D at z+1, at the unique prime v of norm p. -/
def drop (D : EulerProduct ℚ) (p : Nat.Primes) (z : ℂ) : ℂ :=
  Classical.epsilon fun a => ∀ v, q v = p.val → a = (D.factor v (z+1))⁻¹

def gap (D : EulerProduct ℚ) (S : Finset Nat.Primes) (z : ℂ) : ℂ :=
  ∏ p ∈ S, drop D p z

/-- Zeta (for H₁ of Gm, with shift). -/
def tateEuler : EulerProduct ℚ := fun _ => 1 - Polynomial.X

/-- Restored half potential. -/
def restore (D : EulerProduct ℚ) (Φ : ℂ → ℝ) (S : Finset Nat.Primes) (z : ℂ) : ℝ :=
  Φ z / 2 - Real.log ‖gap D S z‖

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
