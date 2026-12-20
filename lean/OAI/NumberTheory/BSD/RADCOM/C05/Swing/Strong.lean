module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Band
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Charge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard.Band
open OAI.NumberTheory.HeckeWeil.AR Energy PermCharge
open scoped BigOperators

variable {B : Blocks} {v : Dims B} {O : Orchard v}

/-- The system has a witness with low loss, width and clearance properties. -/
def Strong (S : O.Band) {I : Type} [Fintype I] [DecidableEq I]
    (π : O.Lane → Equiv.Perm I) (K γ : ℝ) (n : ℕ) (τ : ℝ) : Prop :=
  ∃ X : OAI.NumberTheory.ShaFiniteness.F S.L, S.h.FinReg X ∧ size X ≤ K * Real.sqrt n ∧
    -τ * Real.sqrt n ≤ (1 : Form v).dot (S.h.fd X) ∧
    γ * n ≤ (𝔼 z : Fin n → Signs I, S.blocks.width X fun a => pooled (π a) z) ∧
    ∀ z : Signs I, ∃ Y : OAI.NumberTheory.ShaFiniteness.F S.L, S.h.FinReg Y ∧ dist X Y ≤ 100 * K ∧
      S.blocks.width Y (fun a => single (π a) z) ≤ 0

end OAI.NumberTheory.BSD.RADCOM.Orchard.Band
