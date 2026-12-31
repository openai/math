module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RapidLT

/-!
# A signed fast profile with two negative tails
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


namespace Minus

open Analysis.Langlands

open Complex MeasureTheory Set
open scoped ComplexOrder

structure Signed (f : ℝ → ℝ) : Prop where
  rapid : Rapid (cone 4) f
  plus : 0 < laplace (fun x => (f x : ℂ)) (1/2)
  minus : 0 < laplace (fun x => (f x : ℂ)) (-(1/2))
  sign (x) : 0.541 ≤ |x| → f x ≤ 0

end Minus

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
