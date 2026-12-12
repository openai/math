module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Apply
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Press
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Defs

/-!
# Normalized pressure of a mask family
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Cost of applying the mask to zero; independent of the price.
Defined by the Bose formula in profile form. -/
def Mask.dummy (M : Mask) (t : ℝ) : ℝ :=
  ∫ x, M.dummyProfile x ∂bose t

namespace Bose

variable {R K L X α : Type} [CommRing R] [Field K] [Finite L] [Finite X]

/-- Normalized pressure of a mask family (including the base system).
Subtract exactly the dummy terms as for independent masks, retaining
the full base pressure. -/
def normPress [Finite α] (T : Bose R L X) (P : Pricing R K) (t : ℝ)
    (M : α → Mask) (z : α → Signal R L X)
    (w : BoseWeight K L X := 1) : EReal :=
  (T.masks M z).press P t (BoseWeight.rename Sum.inl w) -
    (↑(∑ᶠ i, (M i).dummy t) : EReal)

lemma normPress_eq [Fintype α] (T : Bose R L X) (P : Pricing R K) (t : ℝ)
    (M : α → Mask) (z : α → Signal R L X) (w : BoseWeight K L X) :
    T.normPress P t M z w =
      (T.masks M z).press P t (BoseWeight.rename Sum.inl w) -
        (↑(∑ i, (M i).dummy t) : EReal) := by
  rw [normPress, finsum_eq_sum_of_fintype]

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
