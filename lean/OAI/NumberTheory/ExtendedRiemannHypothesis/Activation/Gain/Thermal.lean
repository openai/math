module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Statement

/-!
# Thermal-vs-cold step: interface in the proof of activation

We isolate this statement to keep the differentiation argument independent
of the virtual-path and local comparison machinery.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter

/-- A cover of the strict loss by virtual tags.

The choices are a finite family, each promising a tag profile satisfying a
requirement. At each point of strict loss there must be a choice whose profile
will cover the plus profile with a positive margin, and whose tag pays for the
loss at the `c` in question. -/
def Covered {K L : Type} [Field K] [NumberField K] (S : Sensors (𝓞 K) L)
    (V : View Plane L) (v : FinPlace K) (c : ℝ)
    (z : L → 𝓞 K) (plus minus : Tent) : Prop :=
  ∃ α : Type, Finite α ∧
    ∃ (n : α → ℕ) (req : α → PL → Prop) (δ : ℝ), 0 < δ ∧
      (∀ a, n a ≤ v.resPrime.val ∧
        ((S.map v.toWhole).bose V).VTag v.resPrime.val (n a) (v.toWhole ∘ z) (req a)) ∧
      ∀ P : Plane, max 0 (minus.W (P 0)) < plus.W (P 0) → ∃ a,
        plus.W (P 0) ≤ max 0 (minus.W (P 0)) + c * (n a * dLog v.resPrime) ∧
        ∀ g, req a g → plus.W (P 0) + δ ≤ g P

/-- If changes in all new sensors can be funded, compare thermal cost of the
originals to cold cost of the modified family, including previous sensors `S`. -/
def Thermal : Prop :=
  ∀ {K A L : Type} [Field K] [NumberField K] [Field A] [IsAlgClosed A]
    [Finite L] [Nonempty L] (H : ColdPrice A) (i : K →+* A) (V : View Plane L)
    (S T : Sensors (𝓞 K) L) (minus : T.I → Tent) (v : FinPlace K) {c : ℝ} (_ : 0 < c),
    (∀ j, Covered S V v c (T.z j) (T.tent j) (minus j)) →
    ∀ ε > 0, ∀ᶠ t in barFilter, ∀ (p : H.Sample i (c / t) v) (ht : 0 ≤ c / t),
      (S ++ T).price V (p.pricing ht) t ≤
        (S ++ { T with tent := minus }).bar V (H.global i) + ε

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
