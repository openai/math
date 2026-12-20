module

public import OAI.NumberTheory.BSD.C05.Var.Call.Canvas
public import OAI.NumberTheory.BSD.C05.Energy.Price

/-! # The canvas Euler form -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.Variation.Canvas
open Paints

variable {P : Paint} (C : Canvas P)

/-- Sum of lane prices times weights. -/
def euler : P.Euler := ∑ i, C.w i • P.price (C.g i)

lemma euler_apply (X Y) : C.euler X Y = ∑ i, C.w i * P.price (C.g i) X Y := by
  simp only [euler, Biform.sum_apply, Biform.smul_apply]

lemma euler_symm (X Y) : C.euler X Y = C.euler Y X := by
  simp_rw [euler_apply, P.price_symm _ X Y]

end OAI.NumberTheory.BSD.C05.Variation.Canvas
