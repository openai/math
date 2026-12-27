module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Kron.Transform

/-!
Auxiliary family for weight raising, via Kronecker.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem auxiliary (D : ℕ) (hD : Odd D) :
    ∃ (g : ZMod D → ℍ → ℂ) (a : ZMod D → ℕ → ℤ),
      (∀ t, g (-t) = -g t) ∧
      (∀ (γ : SL(2,ℤ)), γ ∈ Gamma0 D → ∀ t, g t ∣[(1:ℤ)] γ = g (γ 0 0 * t)) ∧
      (∀ t, Controlled (g t)) ∧
      (∀ t, QSeries 1 (g t) (fun n => (a t n : ℂ))) ∧
      (∀ t n, (a t n : ZMod D) = if n = 0 then t else 0) := by
  exact Kron.auxiliary D hD

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi
