module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Hearth

/-!
# Pin seal
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open ArithmeticIntersections Toric.Axis First

variable {μ : Type} [Finite μ] {g : ℕ} {T : PlaceTower} {M : Machine (frame g) T}
  {e : μ ≃ Fin g} {F : GField} {a : Vec g} {W : (frame g).Width}

def Bearing (D : Display M e F a W) : Prop :=
  ∀ p t, ∃ d : Dial μ, d.Over F ∧ D.reel.emit d = (M.reed F (axes a) W).weight p t

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
