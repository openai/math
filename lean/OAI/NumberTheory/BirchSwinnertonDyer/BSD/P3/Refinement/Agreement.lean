module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Framem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Pass

/-!
Agreement of the refined scalar with the ordinary scalar (light API).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement

open P2

variable {R : P2.Realization} [R.World] {z : ℝ} {c p : Nat.Primes}
variable (M : Refinement R z c p)

/-- The ordinary system, in plus axes and supports. -/
abbrev ordinarySide (n : ℕ) :=
  (R.framem (c.val ^ n)).rename (renameAxes (incl z) R.ref_nn)
    (M := M.palettePlus n) (M.le_plus n)

/-- The refined system on ordinary twists. -/
abbrev refinedSide (n : ℕ) :=
  (M.fplus n).rename (renameOrd (RefinedPole p) R.ref_nn) (renameOrd_admits _ _ _)

/-- Comparison isomorphism. -/
noncomputable def agree (n : ℕ) : (M.ordinarySide n).Eqv (M.refinedSide n) := by
  exact M.forward M.fromCloth n

variable {m n : ℕ}

theorem agree_red (h : m ≤ n) :
    ScalarCore.Eqv.Sent (R.red (pow_dvd_pow c.val h)) (M.agree n).toEqv (M.agree m).toEqv := by
  exact M.forward_red M.fromCloth h

theorem fplus_sent (h : m ≤ n) :
    ScalarOps.Sent (R.red (pow_dvd_pow c.val h)) (M.fplus n).toScalarOps
      (M.fplus m).toScalarOps := by
  rw [← M.fplus_baseChange h]
  exact (M.fplus n).sent_baseChange (M.plusRedHom h) (M.plusRedHom_supported h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement
