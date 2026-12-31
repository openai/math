module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.Signed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignAPI

/-!
# Statement: existence of a short signed spectral annihilator
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


namespace Minus

open Analysis.Langlands

open Complex _root_.MeasureTheory Set
open scoped ComplexOrder

open ArithmeticIntersections

def Theorem : Prop := ∃ f, Signed f ∧ ∀ t : ℝ,
  (completedRiemannZeta (1/2+I*t) = 0 ∨ chi3.completedLFunction (1/2+I*t) = 0) →
    laplace (fun x => (f x : ℂ)) (I*t) = 0

end Minus

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
