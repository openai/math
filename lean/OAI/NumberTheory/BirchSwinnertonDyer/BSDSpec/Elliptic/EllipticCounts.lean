module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic

/-!
# L-series as explicit Euler product
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic

open Polynomial

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.prop⟩

/-- Count nonsingular points, including infinity. -/
def pointPolynomial (W : WeierstrassCurve ℤ) (p : Nat.Primes) : ℂ[X] :=
  let U := W.baseChange (ZMod p)
  let q : ℂ := p.val
  let N : ℂ := Nat.card U.toAffine.Point
  if U.Δ ≠ 0 then
    1 - C (q+1-N) * X + C q * X^2
  else
    1 - C (q-N) * X

/-- The L-series in our elliptic results, in the region of absolute
convergence, is also given by the usual Euler product over all primes. -/
def PointCounts : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → Minimal E →
    (∃ W : WeierstrassCurve ℤ, W.baseChange ℚ = E) ∧
    ∀ W : WeierstrassCurve ℤ, W.baseChange ℚ = E → ∀ s : ℂ, 3/2 < s.re →
      HasProd (fun p => ((pointPolynomial W p).eval ((p.val : ℂ)^(-s)))⁻¹) (E.LSeries s) ∧
      E.LSeries s ≠ 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic
