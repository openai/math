module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw.Coding.CodingCol

/-!
# Promise of a raw coding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

open Filter

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{0}] {α P V : Type}
variable [SemilatticeSup P] [Nonempty P]

/-- A coding that carries raw pigment into the unary lanes of a panel. -/
def Panel.Coded (m : Panel (U.ranked C).cat P V) (a : ∀ i, Raw (C i) P)
    (γ : ∀ i, Pigment V (a i).Y) : Prop :=
  ∃ c : Raw.Coding a m.grid, ∀ p l, m.ink p l = c.cols p (fun i => γ i l)

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
