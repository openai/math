module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Recovery

/-!
# Lower-tail condition in generic recovery
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Arith Filter _root_.Topology

variable {R S : Arith} [Full R] [Full S] {I : Type} {A : I → Row R.B} {Y : S.Bundle}

def DryLower (U : UFrame I) (c : ∀ i, Crop (A i))
    (f : ∀ i, Score (A i).bdl.Cut) (g : Score Y.Cut) : Prop :=
  ∃ x : ∀ i, Score (c i).out.bdl.Cut,
    (∀ i t, (x i).ge t = (c i).cut ((f i).ge t)) ∧
    (∀ i, (x i).L2) ∧
    ∀ a : ℝ, Score.constant a ≤ g →
      Tendsto (fun i => (x i ⊓ Score.constant a).d2 (.constant a)) U.f (𝓝 0)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
