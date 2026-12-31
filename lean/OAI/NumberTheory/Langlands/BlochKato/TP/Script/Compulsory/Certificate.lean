module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Diagonal

/-!
# Certificate by ambient operators for a Script witness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands.Script Generic
open scoped Ac

namespace Compulsory

variable {P : Type} [AddSemigroup P] {L : Type} {ar : L → Type} [∀ l, Finite (ar l)]
variable {C : Ac.{0}} [Abel C] [Scalar C] {Y : C}

/-- Projected solution subobject at the designated variable. -/
def output (w : P → Sb Y) (g : Pal ar Y) (j : Job ar P) (u : P) : Sb Y :=
  (proj Y j.sel).push (j.R.sol g (w ∘ shift j u))

/-- Certificate of Script witnesses by ambient commuting operators. -/
def Certificate (valid : L → Prop) (pad : ℕ → P) (w : P → Sb Y)
    (g : Pal ar Y) : Prop :=
  ∃ S : Set (Mor Y Y), (∀ f ∈ S, ∀ k ∈ S, Commute f k) ∧
    ∀ j : Job ar P, j.R.Fits valid →
      (∀ n, output w g j (pad n) ≠ ⊥) →
      ∃ M : Fin j.n → Mor Y Y, (∀ x, M x ∈ S) ∧ (M j.sel).Monic ∧
        ∀ u, (bipro.lift M).Sends (w u) (j.R.sol g (w ∘ shift j u))

end Compulsory

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
