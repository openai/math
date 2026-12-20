module
public import OAI.NumberTheory.HeckeWeil.T.Score.Margin

/-!
# Passing coefficientwise relations to scored inequalities
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}
variable {X : Type} [Finite X]

namespace Price

variable {F : Type} [Field F] {D : Tariff F}

lemma sc_pair (P : Price E C) (Q : Price E D) (R : K → F → Prop)
    (hzero : R 0 0) (hone : R 1 1)
    (hmul : ∀ {a b c d}, R a b → R c d → R (a * c) (b * d))
    (h : ∀ {Y : Type} [Finite Y] (L : Layout E Y)
      (T : Y → K) (U : Y → F), (∀ y, R (T y) (U y)) → P.val L T ≤ Q.val L U)
    {V : View E X} (hv : V.Separates) {s} (hs : V.Score s)
    (T : X → K) (U : X → F) (hu : ∀ x, R (T x) (U x)) :
    P.score V s T ≤ Q.score V s U := by
  refine P.le_of_cuts hs fun n hn m => le_trans ?_ (Q.cut_le hn hs m U)
  refine add_le_add (h _ _ _ (fun y => ?_)) le_rfl
  by_cases hy : y ∈ Set.range (V.pow n).encode
  · obtain ⟨x, rfl⟩ := hy
    have hp : (V.pow n).Separates := fun _ _ e => funext fun i => hv (fun a => e a i)
    rw [hp.expand_encode, hp.expand_encode]
    simp only [Marginal.cut, Set.indicator, tpow_apply]
    split
    · generalize (Finset.univ : Finset (Fin n)) = z
      induction z using Finset.induction_on with
      | empty => simpa
      | insert i z hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi]; exact hmul (hu _) ih
    · exact hzero
  · rw [View.expand_of_notMem _ _ hy, View.expand_of_notMem _ _ hy]
    exact hzero

end Price

end OAI.NumberTheory.HeckeWeil.T
