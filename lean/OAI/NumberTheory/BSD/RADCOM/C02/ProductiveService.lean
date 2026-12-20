module
public import OAI.NumberTheory.BSD.RADCOM.C02.Productive
public import OAI.NumberTheory.BSD.RADCOM.C02.Builder

/-!
# Builder and cycle service
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR Ent G

open Filter

class ProductiveService : Prop where
  builder {P : Type} {ν : P → ℝ} (s : Scale)
      (K : Type) [Field K] (v : P → K → ℝ)
      (active : P → Prop) (D₀ : ℕ → ℕ) :
    Builder (ν := ν) s (Productive K v active D₀)
      (fun S => Productive K v active D₀ S ∧ S.Refined)
  cycle {P : Type} {ν : P → ℝ} (s : Scale)
      (K : Type) [Field K] (v : P → K → ℝ)
      (active : ℕ → P → Prop) (D₀ : ℕ → ℕ) :
    (∀ p, ∀ᶠ n in atTop, active n p) →
    Cycle (ν := ν) s (fun n => Productive K v (active n) D₀)
      (Productive K v (fun _ => True) D₀)

end OAI.NumberTheory.BSD.RADCOM.C02
