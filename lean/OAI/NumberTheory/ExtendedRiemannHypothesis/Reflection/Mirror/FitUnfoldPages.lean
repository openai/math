module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.TwistSpec

/-!
# Fitting for the two pages

Interface for the second application of the fitting argument: unfold the two pages
so that the two tips achieve maximal possible distance. See the ERH manuscript
section on the unfolding.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Given the twist price laws, unfold the two pages as follows (over finite fields
or, more generally, fields which are not number fields). A price on the two-page
space induces the given single-page price on each page; its distance between the
two tips is 2. Additionally, on a chosen nonzero tensor, this fitted price is at
most the twist price. -/
def UnfoldPages : Prop :=
  ∀ {K : Type} [Field K], (¬ NumberField K) →
  ∀ {S : Finset Plane}, Controls S →
    ∀ p : Price K Plane, p.d = dist →
      ∀ {t : Obj K (Pages S) → ℝ}, Twist.Laws p t →
        ∀ u : Obj K (Pages S), u ≠ 0 →
          ∃ q : Price K (Pages S),
            q.pull (page1 S) = p ∧ q.pull (page2 S) = p ∧
            q.d (page1 S tip) (page2 S tip) = 2 ∧ q u ≤ t u

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
