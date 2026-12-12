module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Cost

/-!
# Marginal bound (statement)
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

variable {S : Type}

/-- Copies of signals L at the specified sites s. -/
def observe {X I G : Type} [Finite I] (s : I → S) (L : I → X → G) : View S X :=
  View.join (fun i => View.copy (s i) (L i))

/-- A list of integer linear signals copied at specified sites. -/
def LinearView {A G : Type} [Fintype A] [AddCommGroup G] (U : View S (A → G)) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (s : I → S) (L : I → (A → G) → G),
    (∀ i, ∃ c : A → ℤ, ∀ v, L i v = ∑ a, c a • v a) ∧ U = observe s L

variable [Zero S] {K : Type} [Field K] {W : Finset S → ℝ}

/-- Marginal bound for copying additional linear signals.

In V, the center has a label determining the tuple x; copies of the old
signals are already available at their specified sites. Compare the cost
of appending new signals to the cost of appending them in the fresh context
where x ranges freely at center, with only the old signals previously copied.
-/
def Bound (p : Price W (trivAV K)) (G : Type) [AddCommGroup G] [Finite G] : Prop :=
  ∀ ⦃E A : Type⦄ [Finite E] [Fintype A] (V : View S E) (T : E → K)
    (x : E → A → G) (U U' : View S (A → G)),
    LinearView U → LinearView U' → V.Has 0 x → U.comap x ≤ V →
    p.cost (V ⊔ U'.comap x) T ≤ p.cost V T + ↑(p.center (U ⊔ U') - p.center U)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
