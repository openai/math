module

public import OAI.NumberTheory.BSD.C04.Box
public import OAI.NumberTheory.ShaFiniteness.Green.Base
public import OAI.NumberTheory.RankCircuits.Analytic.Hartley

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.C04

open RankCircuits RankCircuits.EC

def ageBound (E : Geo) (C w : ℝ) (I : Band) (u : ℝ) (F : ShaFiniteness.Amb)
    [NumberField F] {α : Type} [Fintype α] (a : α → ℝ) (P : α → Pt)
    (d : α → ℝ) : ℝ :=
  I.avg *
    (w + (∑ i, a i * ShaFiniteness.height E (P i))
    + C * (u * (Real.log (2 / I.ell) + rdLog F)
       + ∑ i, d i * Real.log (Real.exp 1 * a i / d i)))

namespace AgeError

abbrev Input : Type 1 :=
  ∀ {α : Type} [Fintype α], (α → ℝ) → (α → Pt) → ShaFiniteness.Amb → Box →
    (ℝ × (α → ℝ) → ℝ) → (ℝ × (α → ℝ) → ℝ) → ℝ → ℝ

abbrev Output : Type 1 :=
  ∀ {α : Type} [Fintype α], (α → ℝ) → (α → Pt) → ShaFiniteness.Amb → Box →
    ℝ → (α → ℝ) → ℝ → ℝ → ℝ → ℝ

end AgeError

end OAI.NumberTheory.BSD.C04
