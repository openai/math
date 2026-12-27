module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Machine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Compass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Potential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Restricted
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# Center of the Gaussian circle

For this coefficient the same short paired complex supplies
the primary and the marked potential; the content for the
marked version is the calibration. Namely: the value at zero
in planar density as well as the relative torsion at zero,
with an arithmetic expression.

This uses the ambient pair, i.e., under `Plant.Exact`,
also the pair for the identity projection.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
open CategoryTheory

/-- The central determination for the circle with guarded punctures.
`d` is a possible shift (split torus degree). Here χ₄ is the
quadratic character mod 4, in particular zero at 2. -/
def Rose (X : Machine) (C : Compass X.M) (d : ℝ) : Prop :=
  ∀ (S : Finset Nat.Primes) (hs : Guard S),
    let V := Real.pi / 4 * ∏ p ∈ S, (1 - (ZMod.χ₄ p.val : ℝ) / p.val)
    let τ := 2 * (Real.log V + d)
    let Q := (X.plant S hs).ambient ⟨C.circle,C.entry S hs⟩
    Near 0 Q.potential τ ∧ Restricted Q (fun _ => 𝟙 _) τ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
