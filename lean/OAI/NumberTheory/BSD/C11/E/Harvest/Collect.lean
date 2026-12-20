module
public import OAI.NumberTheory.BSD.C11.B.Starter.Initial
public import OAI.NumberTheory.BSD.C11.H.W.Raw
public import OAI.NumberTheory.BSD.C11.E.Init.Garden

public section

namespace OAI.NumberTheory.BSD.C11.E

open ShaFiniteness

/--
Auxiliary `Store` predicates let us preserve pre-grade geometric
properties (simultaneous realizability etc.) abstractly throughout
the harvest; the operation on slates is only grouping.
-/
class Collect : Prop where
  get {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
      [∀ n, (C n).TensorFlat] [∀ n, (C n).TensorVol]
      {S : InitialSeries C} {σ : ∀ n, (C n).KLin Kalg}
      {a : ℝ} {β : Set.Ioc (0:ℝ) 1} (h : S.Good σ a β)
      {F : ∀ n, Store (C n)} (has : ∀ n, (F n).has (S.stage n).slate)
      (issued : ∀ n, (F n).Issued β) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ R : RawW (fun n => C (f n)),
        R.Good a β ∧
        (∀ n, (F (f n)).has (R.P n).S) ∧
        ∃ g : R.Garden, g.Good (fun n => σ (f n))

end OAI.NumberTheory.BSD.C11.E
