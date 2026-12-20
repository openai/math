module

public import OAI.NumberTheory.BSD.C05.Sep.Pooled
public import OAI.NumberTheory.BSD.C05.Sep.Gate
public import OAI.NumberTheory.BSD.Cat.Mat.Mask

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Sep

open ShaFiniteness HeckeWeil.AR ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open C02 (Slot)
open Fintype (card)
open scoped Classical BigOperators

class BinaryGate : Prop where
  exists_gate (K : ℝ) (hK : 1 ≤ K) :
    ∃ δ > 0, ∃ c > 0, ∀ D : Slot, 2 ≤ card D → (∃ a : ℕ, card D = 2 ^ a) →
      ∃ g : Gate D, card g.k = 1 ∧
        ∀ {C : Stage} [C.Full] [C.Rational] (X : C.Obj), X.vol = 1 →
        ∀ x : (C.copies D X).Flt, Simple x → InCap (-K) K x →
          1 / (2 * K) ≤ (Gate.swap D).δ x → g.δ x ≤ δ →
          ∃ t : Set D, c * card D ≤
            (sectors (fun _ : D => X)).width x (t.indicator 1)

end OAI.NumberTheory.BSD.Sep
