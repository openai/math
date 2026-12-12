module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofModel
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hinge

/-!
# Regular models and finiteness

A regular model has strictly lower intercept on a tapped form
than on each row it uses, with the exception that we allow equal
pairs (both site and intercept must agree). To bound pressure from
above we can tap the constituent coordinates instead, reducing to
independent scalar models. Those are finite by the increment principle
and finiteness of a single wire.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]

/-- Comparison of pairs for regularity. -/
def Below (a b : Pair) : Prop := a = b ∨ a.b < b.b

lemma Below.le {a b : Pair} (h : Below a b) : a.b ≤ b.b := by
  rcases h with rfl | h
  · exact le_rfl
  · exact h.le

lemma Below.refl (a : Pair) : Below a a := .inl rfl

/-- Regular placements respect the dependency of each form
on the row coordinates. -/
def Regular (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : Prop :=
  ∀ i y, A i y ≠ 0 → Below (a i) (r y)

lemma Regular.join {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    {b : J → Pair} {B : J → Y → R} (ha : Regular r a A) (hb : Regular r b B) :
    Regular r (Sum.elim a b) (Sum.elim A B) :=
  fun
  | .inl i => ha i
  | .inr j => hb j

namespace Setup

variable [Fintype Y] [Finite I] [Finite J] (S : Setup R K)

lemma wire (c d : Pair) (hd : d.b < 0) :
    S.scalar c (fun _ : Unit => c + d) = (↑(∫ p, (d p)⁺ ∂bose S.t) : EReal) := by
  rw [integral_pair_bose S.ht hd]
  simpa only [scalar, cost, Pair.add_b, Pair.add_site, add_sub_cancel_left] using
    S.law.wire c (c + d) (by simpa using hd)

/-- A joint list of linear taps costs no more than the separate lists. -/
lemma cost_join (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
    (b : J → Pair) (B : J → Y → R) :
    S.cost r (Sum.elim a b) (Sum.elim A B) ≤ S.cost r a A + S.cost r b B := by
  have h := S.increment r Empty.elim Empty.elim b B (model r a A) Signal.var 1
    (model_row r a A) isEmptyElim
  rw [S.cost_empty, add_zero, model_addTaps] at h
  refine h.trans (add_le_add_right (S.cost_mono_reindex ?_) _)
  rintro (e|j)
  · exact e.elim
  · exact ⟨j, rfl, rfl⟩

lemma scalar_finite (c : Pair) (a : I → Pair) (ha : ∀ i, Below (a i) c) :
    S.scalar c a < ⊤ := by
  induction h : Nat.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl _ =>
      rw [S.scalar_base _ _ isEmptyElim]
      exact EReal.zero_lt_top
    | inr hI =>
      obtain ⟨i⟩ := hI
      have hi : S.scalar c (fun _ : Unit => a i) < ⊤ := by
        rcases ha i with he | hlt
        · rw [S.scalar_base _ _ (fun _ => he)]
          exact EReal.zero_lt_top
        · unfold scalar cost
          rw [S.law.wire c (a i) hlt]
          exact EReal.coe_lt_top _
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun h => h rfl
      have hrest := ih _ hlt (fun j : {j // j ≠ i} => a j) (fun j => ha j) rfl
      unfold scalar at hi hrest ⊢
      apply lt_of_le_of_lt _ (EReal.add_lt_top hi.ne hrest.ne)
      refine le_trans (S.cost_mono_reindex ?_) (S.cost_join _ _ _ _ _)
      intro j
      by_cases he : j = i
      · subst j
        exact ⟨.inl (), rfl, rfl⟩
      · exact ⟨.inr ⟨j, he⟩, rfl, rfl⟩

lemma cost_finite {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (ha : Regular r a A) : S.cost r a A < ⊤ := by
  let d (y) (i : {i // A i y ≠ 0}) := a i
  have hsum : ∑ y, S.scalar (r y) (d y) < ⊤ :=
    Finset.sum_induction _ (· < ⊤) (fun _ _ hx hy => EReal.add_lt_top hx.ne hy.ne)
      EReal.zero_lt_top (fun y _ => S.scalar_finite _ _ (fun i => ha _ _ i.prop))
  rw [← S.diagonal] at hsum
  apply lt_of_le_of_lt _ hsum
  refine S.cost_mono fun i => Taps.sum fun y _ => ?_
  by_cases h : A i y = 0
  · rw [h, zero_smul]
    exact Taps.zero _
  · apply Taps.smul
    rw [← lin_coord y Signal.var]
    exact model_taps_of_mem ⟨⟨y, i, h⟩, rfl, rfl⟩

lemma exists_cost {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (ha : Regular r a A) : ∃ c : ℝ, S.cost r a A = c :=
  ⟨_, (EReal.coe_toReal (S.cost_finite ha).ne
    (lt_of_lt_of_le EReal.bot_lt_zero (S.cost_nonneg r a A)).ne').symm⟩

end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
