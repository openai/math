module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bundle
public import OAI.NumberTheory.Langlands.OC.Wire

/-!
# Bundles on ordinary coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal

open OC

namespace Bundle

variable {s : Scale}

/-- Recursively spelled zero scores; for definitional tensor compatibility. -/
abbrev plain (u : Shape) : ∀ w : u.pos → Space s, ∀ i, Scores (w i) :=
  Shape.rec (motive := fun u => ∀ w : u.pos → Space s, ∀ i, Scores (w i))
    (fun _ i => Empty.elim i)
    (fun _ _ => 0)
    (fun _ _ l r w => Sum.rec (l (fun i => w (.inl i))) (r (fun i => w (.inr i)))) u

/-- Bundle corresponding to OC.Slots. Commutes definitionally with one,
leaf and pair. -/
abbrev ofSlots (X : Slots s) : Bundle s where
  Slot := X.wire.pos
  wire := X.wire.lab
  Row := X.wire.space.basis
  tuple := X.wire.rowTuple
  time := X.time
  scores := plain X.wire.shape X.wire.lab

lemma ofSlots_one : ofSlots (s := s) .one = one := rfl

lemma ofSlots_leaf (X : Space s) (t) : ofSlots (.leaf X t) = leaf X t := rfl

lemma ofSlots_pair (X Y : Slots s) : ofSlots (.pair X Y) = ofSlots X ⊗ᵦ ofSlots Y := rfl

lemma plain_eq (u : Shape) (w : u.pos → Space s) (i) : plain u w i = 0 := by
  induction u with
  | one => cases i
  | leaf => rfl
  | pair u v ih jh =>
    cases i with
    | inl i => exact ih (fun i => w (.inl i)) i
    | inr i => exact jh (fun i => w (.inr i)) i

lemma scores_ofSlots (X : Slots s) (i) : (ofSlots X).scores i = 0 := plain_eq _ _ i

@[simp] lemma score_ofSlots (X : Slots s) (k a) :
    (ofSlots X).score k a = 0 := by
  unfold score
  apply finsum_eq_zero_of_forall_eq_zero
  intro i
  rw [scores_ofSlots]
  rfl

lemma grade_ofSlots (X : Slots s) : (ofSlots X).grade = X.wire.space.grade := by
  obtain ⟨⟨u, w⟩, t⟩ := X
  change (∑ᶠ i, (w i).grade) = (u.fold (.unit s) (·.tensor ·) w).grade
  clear t
  induction u with
  | one =>
    change (∑ᶠ i : Empty, (w i).grade) = 0
    simp [finsum_eq_sum_of_fintype]
  | leaf =>
    change (∑ᶠ i : Unit, (w i).grade) = (w ()).grade
    simp [finsum_eq_sum_of_fintype]
  | pair u v ih jh =>
    exact (finsum_sum_type _).trans (congrArg₂ (· + ·)
      (ih (fun i => w (.inl i))) (jh (fun i => w (.inr i))))

end Bundle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal
