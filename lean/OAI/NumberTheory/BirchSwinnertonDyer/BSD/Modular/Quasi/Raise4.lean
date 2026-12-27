module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Kron.Transform

/-!
Auxiliary weight one form for dyadic raising at level divisible by 4.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem auxiliary4 :
    ∃ (f : ℍ → ℂ) (a : ℕ → ℤ), IsForm (Gamma 4) 1 f ∧
      QSeries 1 f (fun n => (a n : ℂ)) ∧
      ∀ n, (a n : ZMod 2) = if n = 0 then 1 else 0 := by
  exact Kron.auxiliary4

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi
