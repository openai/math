module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Sharp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.StatementsAbelianIsogeny


set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim

open Abelian Filter

/-- Ratio is a power times constant, up to exponentially small relative
error. Use for eventually positive functions. -/
def Expresses (P Q : ℝ → ℝ) : Prop :=
  ∃ a b η : ℝ, 0 < η ∧
    (fun y => Real.log (P y) - Real.log (Q y) - (a + b * Real.log y))
      =O[atTop] fun y => Real.exp (-η * y)

def Syzygy : Prop :=
  ∀ {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    (A : Points K) (B : Points L), A.IsAV → B.IsAV →
    ∀ P Q, Expresses P (product A) → Expresses Q (product B) →
      (Expresses P Q ↔ (A.res ℚ).Isogenous (B.res ℚ))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim
