module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Moment compatibility at one place -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge

open scoped Ac Topology
open Filter MeasureTheory
noncomputable section

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}

structure Probe (p : Passage U R S) (v : ∀ i, (R i).Place) where
  A : ∀ i, (R i).Bundle
  B : S.Bundle
  q : Bridge p A B
  a : ℝ
  b : ℝ
  X : ∀ i, Sb ((v i).reduce a b (A i).obj)

def Probe.win (P : Probe p v) (br : PlaceBridge p v w) : Sb (w.reduce P.a P.b P.B.obj) :=
  br.win P.q P.a P.b P.X

def Moments (br : PlaceBridge p v w) : Prop :=
  ∀ l : List (Probe p v),
    Tendsto
      (fun i ↦ ∫ e : (v i).Eval, (l.map fun P ↦ e.len (P.X i).obj).prod ∂(v i).law)
      U.f
      (𝓝 (∫ e : w.Eval, (l.map fun P ↦ e.len (P.win br).obj).prod ∂w.law))

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
