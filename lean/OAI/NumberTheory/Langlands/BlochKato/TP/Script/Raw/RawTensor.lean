module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw
public import OAI.NumberTheory.Langlands.Shape.ShapeColumn

/-!
# Raw rectangular grid
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open scoped Ac

namespace Raw

variable {C : Ac.{0}} [Abel C] [Tensor C] {α P : Type}

abbrev pair (a b : Raw C P) : Raw C (Bool → P) where
  Y := a.Y ⊗ₒ b.Y
  w p := (a.w (p false)).tensor (b.w (p true))

/-- Assemble an `α`-indexed tensor grid, via a chosen shape. -/
abbrev tensor (s : Shape) (e : s.pos ≃ α) (a : α → Raw C P) : Raw C (α → P) where
  Y := s.eval (fun k => (a (e k)).Y)
  w p := s.box (fun k => (a (e k)).w (p (e k)))

end Raw
end OAI.NumberTheory.Langlands.BlochKato.TP.Script
