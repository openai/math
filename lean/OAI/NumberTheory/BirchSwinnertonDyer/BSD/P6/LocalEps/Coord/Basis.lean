module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.Descent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Basis

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}


open Common

namespace Coord

variable {V : CRep ℚ_[p] (Gp p)} (c : Coord V)

lemma invariant_basis [IsModuleTopology ℚ_[p] V] (hc : c.Integral) (J : Band)
    (b : ℝ) (hb : 1 < b) :
    ∃ M N : Matrix c.ι c.ι (B p J), M * N = 1 ∧ N * M = 1 ∧
      (∀ i j, ‖M i j‖ ≤ b) ∧ (∀ i j, ‖N i j‖ ≤ b) ∧
      ∀ j, (fun i => M i j) ∈ c.D J := by
  exact c.invariant_basis_impl hc J b hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord
