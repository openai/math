module

public import OAI.NumberTheory.Langlands.Digit.Physical

/-!
# Unfolding on digit labels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Digit

open ArithmeticGeometry.Langlands

variable (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D]

/-- Frobenius power on D_A. -/
def DA.frob (j : ℤ) : DA p D →+ DA p D :=
  (TensorProduct.map (boxPhi p j).toAddEquiv.toAddMonoidHom.toIntLinearMap
    (LinearMap.id : D →ₗ[ℤ] D)).toAddMonoidHom

variable {p D}

/-- Frobenius power on lattices. Defined as the span of transformed fractions.
This keeps the Definitions layer independent of proofs on localization. -/
def frobRaw (j : ℤ) (U : Raw p (DA p D)) : Raw p (DA p D) :=
  Submodule.span (AinfC p)
    {y | ∃ (q : ℚ) (x : DA p D), qmul p _ q (inc p _ x) ∈ U ∧
         qmul p _ ((p : ℚ)^j * q) (inc p _ (DA.frob p D j x)) = y}

/-- Frobenius-periodic representative. -/
def FPeriodic (U : DShell p D) : Prop :=
  ∀ (j : ℤ) (u : ℝ), U (u - j • logP p) = frobRaw j (U u)

/-- Unfold from a slit (a,a+logP]. -/
def periodize (a : ℝ) (U : DShell p D) : DShell p D :=
  unfoldFrom p a frobRaw U

end OAI.NumberTheory.Langlands.Digit
