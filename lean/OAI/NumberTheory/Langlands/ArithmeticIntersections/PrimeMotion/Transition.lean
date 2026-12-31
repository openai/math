module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
public import OAI.NumberTheory.Langlands.Cosparse
public import OAI.NumberTheory.Langlands.TimeGroup.Skew

/-! Skew transitions between levels. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

open Filter TimeGroup

variable {R : Arith} {P : PrimePlaces R}
  {G H J : Type} [Group G] [Group H] [Group J]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace J]

/-- A skew transition. We require compatibility outside a sparse set.
As this predicate will only be used for levels with cosparse retained
sets, the motions' values at omitted primes do not matter. -/
structure Transition (m : PrimeMotion P G) (n : PrimeMotion P H)
    (f : TimeGroup G →ₜ* TimeGroup H) : Prop extends TimePreserving f where
  event : ∀ᶠ p in cosparse, ∀ e, f (m.alpha p e) = n.alpha p e

namespace Transition

lemma id (m : PrimeMotion P G) : m.Transition m (.id _) :=
  ⟨TimePreserving.id, Eventually.of_forall fun _ _ => rfl⟩

lemma comp {m : PrimeMotion P G} {n : PrimeMotion P H} {p : PrimeMotion P J}
    {f : TimeGroup G →ₜ* TimeGroup H} {g : TimeGroup H →ₜ* TimeGroup J}
    (hg : n.Transition p g) (hf : m.Transition n f) :
    m.Transition p (g.comp f) := by
  refine ⟨hg.toTimePreserving.comp hf.toTimePreserving, ?_⟩
  filter_upwards [hf.event, hg.event] with p hp h'p e
  exact (congrArg g (hp e)).trans (h'p e)

end Transition

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
