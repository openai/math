module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Compulsory.Certificate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridBasic

/-!
# Local version of Script certificate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open ArithmeticGeometry.Langlands.Script Generic
open scoped Ac

namespace Compulsory

variable {P : Type} [AddSemigroup P] [SemilatticeSup P] [Nonempty P]
variable {L : Type} {ar : L → Type} [∀ l, Finite (ar l)]
variable {C : Ac.{0}} [Abel C] [Scalar C]
variable {g : Grid C P} (b : ∀ p, Pal ar (g.obj p))

def cell (j : Job ar P) {u p : P} (h : ∀ x, shift j u x ≤ p) :
    Sb (Vec (Fin j.n) (g.obj p)) :=
  j.R.sol (b p) (fun x => (g.inc (h x)).range)

/-- Nonzero solution coordinate in some cell. -/
def Live (j : Job ar P) (u : P) : Prop :=
  ∃ p, ∃ h : ∀ x, shift j u x ≤ p, ∃ z ∈ cell b j h, proj (g.obj p) j.sel z ≠ 0

/-- Joint witnesses, producing solutions locally in each cell. -/
def Harvest (valid : L → Prop) (pad : ℕ → P) : Prop :=
  ∃ S : Set g.Actor, (∀ a ∈ S, ∀ d ∈ S, Commute a d) ∧
    ∀ j : Job ar P, j.R.Fits valid → (∀ n, Live b j (pad n)) →
      ∃ a : Fin j.n → g.Actor, (∀ x, a x ∈ S) ∧ Function.Injective (a j.sel) ∧
        ∃ hs : ∀ x, (a x).Shifts (j.p x),
          ∀ u p (h : ∀ x, shift j u x ≤ p),
            (bipro.lift fun x => ((hs x u).mono (h x)).mor).range ≤ cell b j h

end Compulsory
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
