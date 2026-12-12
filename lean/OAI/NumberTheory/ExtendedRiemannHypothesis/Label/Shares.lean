module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Finite.Prod

/-!
# Labels for finite reads

A label comprises the original label `base` and shares summing to its
signal. `ι` should be finite and nonempty when specifying a read.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Label with shares of a signal. -/
@[ext]
structure Shares (ι : Type) {E G : Type} [AddCommGroup G] (x : E → G) where
  base : E
  part : ι → G
  sum_part : ∑ᶠ i, part i = x base

namespace Shares
variable {ι E G : Type} [AddCommGroup G] {x : E → G}

instance [Finite ι] [Finite E] [Finite G] : Finite (Shares ι x) :=
  Finite.of_injective (fun z => (z.base, z.part))
    fun _ _ h => Shares.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

lemma base_surjective [Nonempty ι] : Function.Surjective (base : Shares ι x → E) := by
  classical
  intro e
  inhabit ι
  refine ⟨⟨e, fun i => if i = default then x e else 0, ?_⟩, rfl⟩
  rw [finsum_eq_single _ default (fun _ h => ite_eq_right h), ite_eq_left rfl]

instance [Nonempty ι] [Nonempty E] : Nonempty (Shares ι x) :=
  (base_surjective (Classical.ofNonempty : E)).nonempty

end Shares
end OAI.NumberTheory.ExtendedRiemannHypothesis
