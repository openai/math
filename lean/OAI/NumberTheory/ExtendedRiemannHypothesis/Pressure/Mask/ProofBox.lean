module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofExtrusion

/-!
# Iterating extrusion

A list of extrusion shifts produces copies translated by all
subset sums. Their evaluations are bounded above by the sum of
hinges. The greedily optimal subset sum (take precisely the positive
shifts at the given momentum) also lets us switch any one shift in
or out.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]

/-- All subset sums. -/
def box : List Pair → Set Pair
  | [] => {0}
  | d :: l => box l ∪ (· + d) '' box l

instance box_finite (l : List Pair) : Finite (box l) := by
  change Set.Finite (box l)
  induction l with
  | nil => exact Set.finite_singleton _
  | cons _ _ ih => exact ih.union (ih.image _)

lemma box_cons_left {l : List Pair} {x : Pair} (hx : x ∈ box l) (d : Pair) :
    x ∈ box (d :: l) := by rw [box]; exact .inl hx

lemma box_cons_right {l : List Pair} {x : Pair} (hx : x ∈ box l) (d : Pair) :
    x + d ∈ box (d :: l) := by rw [box]; exact .inr ⟨_, hx, rfl⟩

lemma zero_box (l : List Pair) : 0 ∈ box l := by
  induction l with
  | nil => simp [box]
  | cons _ _ ih => exact box_cons_left ih _

instance box_nonempty (l : List Pair) : Nonempty (box l) :=
  ⟨⟨0, zero_box l⟩⟩

lemma Below.add {a b c d : Pair} (h : Below a b) (h' : Below c d) :
    Below (a + c) (b + d) := by
  rcases h with rfl | h
  · rcases h' with rfl | h'
    · exact .refl _
    · exact .inr (add_lt_add_right h' _)
  · exact .inr (add_lt_add_of_lt_of_le h h'.le)

lemma box_below {l : List Pair} (hl : ∀ d ∈ l, d.b < 0)
    {x : Pair} (hx : x ∈ box l) : Below x 0 := by
  induction l generalizing x with
  | nil => exact .inl (by simpa [box] using hx)
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    rw [box] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact ih hl.2 hx
    · simpa using (ih hl.2 hy).add (show Below d 0 from .inr hl.1)

lemma box_le {l : List Pair} {x : Pair} (hx : x ∈ box l) (p : Plane) :
    x p ≤ hinges l p := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = 0 := by simpa [box] using hx
    simp
  | cons d l ih =>
    rw [hinges_cons, PL.add_apply, add_comm]
    change _ ≤ _ + (d p)⁺
    rw [box] at hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact (ih hx).trans (le_add_of_nonneg_right (posPart_nonneg _))
    · rw [Pair.add_apply]
      exact add_le_add (ih hy) (le_max_left ..)

lemma box_greedy (l : List Pair) (p : Plane) :
    ∃ x ∈ box l, x p = hinges l p ∧
      ∀ d ∈ l, x + (if d p ≤ 0 then d else -d) ∈ box l := by
  induction l with
  | nil => exact ⟨0, zero_box _, by simp, by simp⟩
  | cons d l ih =>
    obtain ⟨x, hx, he, ht⟩ := ih
    have eq : hinges (d :: l) p = x p + max (d p) 0 := by
      rw [hinges_cons, PL.add_apply, he, add_comm]
      rfl
    by_cases hd : d p ≤ 0
    · refine ⟨x, box_cons_left hx _, by rw [eq, max_eq_right hd, add_zero], ?_⟩
      rw [List.forall_mem_cons, ite_eq_left hd]
      exact ⟨box_cons_right hx _, fun e h => box_cons_left (ht e h) _⟩
    · refine ⟨x + d, box_cons_right hx _, ?_, ?_⟩
      · rw [Pair.add_apply, eq, max_eq_left (le_of_not_ge hd)]
      · rw [List.forall_mem_cons, ite_eq_right hd, add_neg_cancel_right]
        refine ⟨box_cons_left hx _, fun e h => ?_⟩
        rw [add_right_comm]
        exact box_cons_right (ht e h) _

/-- Multiple extrusions indexed by subset sums. -/
def boxed (a : I → Pair) (l : List Pair) : I × box l → Pair :=
  fun ix => a ix.1 + ix.2

lemma Below.boxed {a b : Pair} (h : Below a b) {l : List Pair}
    (hl : ∀ d ∈ l, d.b < 0) (x : box l) : Below (a + x) b := by
  simpa using h.add (box_below hl x.prop)

lemma Regular.boxed {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (h : Regular r a A) {l : List Pair} (hl : ∀ d ∈ l, d.b < 0) :
    Regular r (boxed a l) (fun ix => A ix.1) :=
  fun ix y hy => (h ix.1 y hy).boxed hl ix.2

lemma Full.boxed {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (h : Full r a A) (l : List Pair) :
    Full r (boxed a l) (fun ix => A ix.1) := by
  intro y
  obtain ⟨i, hi, hi'⟩ := h y
  exact ⟨(i, ⟨0, zero_box l⟩), (add_zero _).trans hi, hi'⟩

namespace Setup

variable [Fintype Y] [Finite I] (S : Setup R K)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

private lemma box_step (l : List Pair) (d : Pair) :
    S.cost r (boxed a (d :: l)) (fun ix => A ix.1) =
      S.cost r (extrude (boxed a l) d)
        (Sum.elim (fun ix => A ix.1) (fun ix => A ix.1)) := by
  apply le_antisymm <;> apply S.cost_mono_reindex
  · rintro ⟨i, x, hx⟩
    have hx' := hx
    rw [box] at hx'
    rcases hx' with hn | ⟨y, hy, rfl⟩
    · exact ⟨.inl (i, ⟨x, hn⟩), rfl, rfl⟩
    · exact ⟨.inr (i, ⟨y, hy⟩), add_assoc _ _ _, rfl⟩
  · rintro (⟨i, x, hx⟩ | ⟨i, x, hx⟩)
    · exact ⟨(i, ⟨_, box_cons_left hx _⟩), rfl, rfl⟩
    · exact ⟨(i, ⟨_, box_cons_right hx _⟩), (add_assoc _ _ _).symm, rfl⟩

lemma cost_boxed (hreg : Regular r a A) (h : Full r a A)
    {l : List Pair} (hl : ∀ d ∈ l, d.b < 0) :
    S.cost r (boxed a l) (fun ix => A ix.1) =
      S.cost r a A + (↑(Fintype.card Y * ∫ p, hinges l p ∂bose S.t) : EReal) := by
  induction l with
  | nil =>
    simp only [hinges_nil, PL.zero_apply, integral_zero, mul_zero, EReal.coe_zero, add_zero]
    apply le_antisymm <;> apply S.cost_mono_reindex
    · rintro ⟨i, x, hx⟩
      obtain rfl : x = 0 := by simpa [box] using hx
      exact ⟨i, (add_zero _).symm, rfl⟩
    · exact fun i => ⟨(i, ⟨0, zero_box _⟩), add_zero _, rfl⟩
  | cons d l ih =>
    rw [List.forall_mem_cons] at hl
    have eq : (fun p => hinges (d :: l) p) = fun p => hinges l p + (d p)⁺ :=
      funext fun p => by rw [hinges_cons, PL.add_apply, add_comm]; rfl
    rw [box_step, cost_extrude _ _ _ _ (hreg.boxed hl.2) (h.boxed l) hl.1,
      ih hl.2, eq, integral_add (integrable_hinges hl.2 S.t) (integrable_pair_bose S.t hl.1),
      mul_add, EReal.coe_add, add_assoc]

end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
