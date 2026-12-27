module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Torsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GK.Testing

/-!
# GK dimension estimate (weak form needed)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace Start
open Auto

/-- Growth of the residual eigenspace as the level deepens at p.
At each level this space is finite since symbols are determined on
finitely many edges (Manin). -/
theorem gk_bound {p : Nat.Primes} (X : Start p) (K : Level) (D n : ℕ) :
    ∃ t ≥ n, Nat.card {x : X.H // X.Residual x ∧
      Fixed (K.update p (LocalLevel.ball p t)) x} ^ D < 2 ^ (p.val ^ t * p.val ^ t) := by
  exact GK.via_strategy X (GK.strategy X) K D n

end Start
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
