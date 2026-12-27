module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.MarketDay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Frame

/-!
# Numerical RR conclusion over finite coefficient levels

The frames here are scalar-transfer frames over palette subrings
of the endomorphisms of the reference wire at modulus m.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal


namespace BSD.P3.Refinement
open P2 Log SharedCat

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
variable (M : Refinement R z c p)
variable {I : Type} [Fintype I] [LinearOrder I]

theorem fplus_priced (n : ℕ) (B : AxBlock (Axis z) I) :
    Priced ((M.fplus n).mat B)
      (LocalLen.weigh (R.apply (c.val ^ n) (M.palettePlus n B.s)))
      (Real.log (c.val ^ n : ℕ) / R.b ^ Fintype.card I) := by
  have e : mass (ordinary (RefinedPole p) R.ref) = R.b :=
    (RefinesPole.mass_ordinary _).trans R.width_ref
  rw [← e]
  exact R.priced_apply _ _ (e.symm ▸ R.b_pos) _

end BSD.P3.Refinement

end OAI.NumberTheory.BirchSwinnertonDyer
