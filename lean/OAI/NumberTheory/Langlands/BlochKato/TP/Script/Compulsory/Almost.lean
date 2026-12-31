module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Diagonal

/-!
# Pre-certificate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands.Script Generic Filter
open scoped Ac

namespace Compulsory

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable {U : UFrame I}
variable [∀ i, Scalar (C i)]
variable {P : Type} [AddSemigroup P] {L : Type} {ar : L → Type} [∀ l, Finite (ar l)]

/-- Approximate certificate after ancillary twist. -/
def Almost (U : UFrame I) (valid : L → Prop) (pad : ℕ → P)
    (a : ∀ i, Raw (C i) P) (g : ∀ i, Pal ar (a i).Y) : Prop :=
  ∃ M : ∀ i, (j : Job ar P) → Fin j.n → Mor (a i).Y (a i).Y,
    (∀ i j k x y, Commute (M i j x) (M i k y)) ∧
    (∀ (j : Job ar P), j.R.Fits valid → Positive U a g pad j →
      ∀ (ε : ℝ), 0 < ε →
        (∀ᶠ i in U.f, (len _).sb (M i j j.sel).ker ≤ ε) ∧
        ∀ u n, ∀ᶠ i in U.f,
          leak (bipro.lift (M i j)) ((a i).w u)
            (j.R.sol (g i) ((a i).w ∘ shift j (u + pad n))) ≤ ε)

end Compulsory
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
