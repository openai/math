module
public import OAI.NumberTheory.BSD.RADCOM.EC.Defs
public import OAI.NumberTheory.EllipticRank.Statement

/-!
# Analytic rank input for short models
We use a short integral model internally. When using its analytic order,
we can always refer back to the L-function of the original model, in order
to prove a theorem about precisely that L-function and its Euler factors.
Thus there is no need to transport the factors at finitely many bad primes
across a change of variables unless convenient.
-/

@[expose] public section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM

def HasOrder (W : Curve) (a : ℕ) : Prop :=
  ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic)
    (u : WeierstrassCurve.VariableChange ℚ) (_ : u • E = W.weier ℚ)
    (L : ℂ → ℂ), OAI.NumberTheory.EllipticRank.IsLFunction E L ∧ analyticOrderAt L 1 = (a : ℕ∞)

def LowerShort : Prop :=
  ∀ (W : Curve) (a : ℕ), 0 < a → HasOrder W a →
    ∃ P : Fin a → W.Point ℚ, ∀ v : Fin a → ℤ, (∑ i, v i • P i) = 0 → v = 0

end OAI.NumberTheory.BSD.RADCOM
