module
public import OAI.NumberTheory.BSD.C02.Fixed.Card

/-!
# Rational comparison tensor operations

We work with presentation syntax throughout: the preorder on `Card` already
records free center conversions. Most identities in this file are stricter,
asserting equality of presentation data itself, where the center alphabets of
the two sides are definitionally the same.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

variable {A B A' B' A'' B'' A''' B''' : Slot}

def Slot.cube (A : Slot) : ℕ → Slot
  | 0 => A
  | n + 1 => A.cube n * A.cube n

def Card.cube (x : Card A B) : (n : ℕ) → Card (A.cube n) (B.cube n)
  | 0 => x
  | n + 1 => (x.cube n).prod (x.cube n)

def CT.cube (x : CT A B) : (n : ℕ) → CT (A.cube n) (B.cube n)
  | 0 => x
  | n + 1 => (x.cube n).prod (x.cube n)

@[simp]
theorem CT.cube_toCard (x : CT A B) (n : ℕ) :
    (x.cube n).toCard = x.toCard.cube n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cube, Card.cube, ← ih]; rfl

open scoped Classical Kronecker
open Matrix

namespace Card

variable {x y z : Card A B}

theorem ext_mk {C : Slot} {m m' : Matrix (A × B) C ℚ} {s s' : C → ℝ}
    (h : m = m') (k : s = s') : mk C m s = mk C m' s' :=
  h ▸ k ▸ rfl

@[simp]
theorem shift_zero (x : Card A B) : x.shift 0 = x :=
  ext_mk rfl (funext fun _ => add_zero _)

theorem shift_shift (x : Card A B) (s t : ℝ) :
    (x.shift s).shift t = x.shift (s+t) :=
  ext_mk rfl (funext fun _ => add_assoc ..)

theorem shift_mono (h : x ≤ y) {s t : ℝ} (k : s ≤ t) : x.shift s ≤ y.shift t := by
  obtain ⟨M, hm, lm⟩ := h
  exact ⟨M, hm, fun i j a => add_le_add (lm i j a) k⟩

theorem reix_mono (h : x ≤ y) (a : A ≃ A') (b : B ≃ B') :
    x.reix a b ≤ y.reix a b := by
  obtain ⟨M, hm, lm⟩ := h
  exact ⟨M, by change _ = x.coef.submatrix _ _; rw [← hm]; rfl, lm⟩

section switch

theorem le_switch_left (x y : Card A B) : x ≤ x.switch y := by
  refine ⟨fromRows 1 0, ?_, ?_⟩
  · unfold switch
    change x.coef.fromCols y.coef * fromRows 1 0 = x.coef
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero]
  · rintro (i|i) j h
    · by_cases e : i = j
      · exact e ▸ le_rfl
      · exact (h (one_apply_ne e)).elim
    · exact (h rfl).elim

theorem le_switch_right (x y : Card A B) : y ≤ x.switch y := by
  refine ⟨fromRows 0 1, ?_, ?_⟩
  · unfold switch
    change x.coef.fromCols y.coef * fromRows 0 1 = y.coef
    rw [fromCols_mul_fromRows, Matrix.mul_zero, Matrix.mul_one, zero_add]
  · rintro (i|i) j h
    · exact (h rfl).elim
    · by_cases e : i = j
      · exact e ▸ le_rfl
      · exact (h (one_apply_ne e)).elim

theorem switch_le (h : x ≤ z) (k : y ≤ z) : x.switch y ≤ z := by
  obtain ⟨M, hm, lm⟩ := h
  obtain ⟨N, hn, ln⟩ := k
  refine ⟨M.fromCols N, ?_, ?_⟩
  · change z.coef * M.fromCols N = x.coef.fromCols y.coef
    rw [mul_fromCols, hm, hn]
  · rintro i (j|j)
    · exact lm i j
    · exact ln i j

theorem switch_mono {x' y' : Card A B} (h : x ≤ x') (k : y ≤ y') :
    x.switch y ≤ x'.switch y' :=
  switch_le (h.trans (le_switch_left ..)) (k.trans (le_switch_right ..))

end switch

section reix
variable (x y : Card A B) (a : A ≃ A') (b : B ≃ B')

@[simp]
theorem reix_refl : x.reix (Equiv.refl A) (Equiv.refl B) = x := rfl

theorem reix_reix (a' : A' ≃ A'') (b' : B' ≃ B'') :
    (x.reix a b).reix a' b' = x.reix (a.trans a') (b.trans b') := rfl

theorem reix_shift (s : ℝ) : (x.shift s).reix a b = (x.reix a b).shift s := rfl

theorem reix_switch :
    (x.switch y).reix a b = (x.reix a b).switch (y.reix a b) := rfl

theorem reix_sum (x' : Card A'' B) (a' : A'' ≃ A''') :
    (x.sum x').reix (Equiv.sumCongr a a') b = (x.reix a b).sum (x'.reix a' b) := by
  unfold reix sum
  refine ext_mk ?_ rfl
  ext ⟨i,j⟩ k
  cases i <;> cases k <;> rfl

theorem reix_prod (x' : Card A'' B'') (a' : A'' ≃ A''') (b' : B'' ≃ B''') :
    (x.prod x').reix (Equiv.prodCongr a a') (Equiv.prodCongr b b') =
      (x.reix a b).prod (x'.reix a' b') := rfl

theorem reix_reps (D : Slot) :
    (x.reps D).reix (Equiv.prodCongr (Equiv.refl D) a) b =
      (x.reix a b).reps D := rfl

end reix

theorem act_mono (h : x ≤ y) (M : Matrix A' A ℚ) : x.act M ≤ y.act M := by
  obtain ⟨N, hm, lm⟩ := h
  refine ⟨N, ?_, lm⟩
  unfold act
  change (M ⊗ₖ (1 : Matrix B B ℚ)) * y.coef * N = _ * x.coef
  rw [Matrix.mul_assoc, hm]

theorem sum_mono {x' y' : Card A' B} (h : x ≤ y) (h' : x' ≤ y') :
    x.sum x' ≤ y.sum y' := by
  obtain ⟨M, hm, lm⟩ := h
  obtain ⟨N, hn, ln⟩ := h'
  refine ⟨fromBlocks M 0 0 N, ?_, ?_⟩
  · change (fromBlocks y.coef 0 0 y'.coef * fromBlocks M 0 0 N).submatrix _ _ = _
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, hm, hn, add_zero, zero_add]
    rfl
  · rintro (i|i) (j|j) hij
    · exact lm i j hij
    · exact (hij rfl).elim
    · exact (hij rfl).elim
    · exact ln i j hij

theorem prod_mono {x' y' : Card A' B'} (h : x ≤ y) (h' : x' ≤ y') :
    x.prod x' ≤ y.prod y' := by
  obtain ⟨M, hm, lm⟩ := h
  obtain ⟨N, hn, ln⟩ := h'
  refine ⟨M ⊗ₖ N, ?_, ?_⟩
  · change ((y.coef ⊗ₖ y'.coef) * (M ⊗ₖ N)).submatrix _ _ = _
    rw [← mul_kronecker_mul, hm, hn]
    rfl
  · rintro ⟨i,i'⟩ ⟨j,j'⟩ h
    change M i j * N i' j' ≠ 0 at h
    exact add_le_add (lm i j (left_ne_zero_of_mul h)) (ln i' j' (right_ne_zero_of_mul h))

theorem reps_mono (h : x ≤ y) (D : Slot) : x.reps D ≤ y.reps D := by
  obtain ⟨M, hm, lm⟩ := h
  let I : Matrix D D ℚ := 1
  refine ⟨I ⊗ₖ M, ?_, ?_⟩
  · change ((I ⊗ₖ y.coef) * (I ⊗ₖ M)).submatrix _ _ = _
    rw [← mul_kronecker_mul, hm, show I * I = I from Matrix.one_mul I]
    rfl
  · rintro ⟨i,i'⟩ ⟨j,j'⟩ h
    change I i j * M i' j' ≠ 0 at h
    exact lm i' j' (right_ne_zero_of_mul h)

theorem cube_mono (h : x ≤ y) (n : ℕ) : x.cube n ≤ y.cube n := by
  induction n with
  | zero => exact h
  | succ n ih => exact prod_mono ih ih

theorem shift_switch (x y : Card A B) (s : ℝ) :
    (x.switch y).shift s = (x.shift s).switch (y.shift s) := by
  unfold switch shift
  refine ext_mk rfl ?_
  funext i
  rcases i with i|i <;> rfl

theorem shift_sum (x : Card A B) (y : Card A' B) (s : ℝ) :
    (x.sum y).shift s = (x.shift s).sum (y.shift s) := by
  unfold sum shift
  refine ext_mk rfl ?_
  funext i
  rcases i with i|i <;> rfl

/-- Column reindexing without equality casts. -/
theorem le_of_match (f : x.C → y.C)
    (h : ∀ i j, y.coef i (f j) = x.coef i j) (k : ∀ j, x.score j ≤ y.score (f j)) :
    x ≤ y := by
  refine ⟨(1 : Matrix y.C y.C ℚ).submatrix id f, ?_, ?_⟩
  · change (y.coef * (1 : Matrix y.C y.C ℚ)).submatrix id f = _
    rw [Matrix.mul_one]
    ext i j
    exact h i j
  · intro i j g
    by_cases e : i = f j
    · exact e ▸ k j
    · exact (g (one_apply_ne e)).elim

theorem equiv_of_match (f : x.C ≃ y.C)
    (h : ∀ i j, y.coef i (f j) = x.coef i j) (k : ∀ j, x.score j = y.score (f j)) :
    x ≤ y ∧ y ≤ x := by
  refine ⟨le_of_match f h fun j => (k j).le, le_of_match f.symm ?_ ?_⟩
  · intro i j
    rw [← h, Equiv.apply_symm_apply]
  · intro j
    rw [k, Equiv.apply_symm_apply]

theorem le_of_score (h : y.Full) (k : ∀ i j, x.score i ≤ y.score j) :
    x ≤ y := by
  obtain ⟨M, hm⟩ := h _ x.coef
  exact ⟨M, hm, fun i j _ => k j i⟩

theorem le_origin_shift {s : ℝ} (h : ∀ i, x.score i ≤ s) :
    x ≤ (origin A B).shift s :=
  le_of_score ((full_origin A B).shift s) fun i _ => (h i).trans_eq (zero_add s).symm

theorem origin_shift_le (full : x.Full) {s : ℝ} (h : ∀ i, s ≤ x.score i) :
    (origin A B).shift s ≤ x :=
  le_of_score full fun _ j => (zero_add s).trans_le (h j)

/-- A finite window for each full card, by the finite score bounds. -/
theorem Full.bounded (h : x.Full) :
    ∃ s : ℝ, 0 ≤ s ∧ (origin A B).shift (-s) ≤ x ∧ x ≤ (origin A B).shift s := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |x.score j|)
    Finset.univ_nonempty
  refine ⟨_, abs_nonneg (x.score i), origin_shift_le h ?_, le_origin_shift ?_⟩
  · exact fun j => (abs_le.mp (hi j (Finset.mem_univ _))).1
  · exact fun j => (abs_le.mp (hi j (Finset.mem_univ _))).2

end Card

namespace CT

variable {x y z : CT A B}

theorem ext (h : x.toCard = y.toCard) : x = y := by cases x; cases y; cases h; rfl

@[simp]
theorem shift_zero (x : CT A B) : x.shift 0 = x :=
  ext (Card.shift_zero x.toCard)

theorem shift_shift (x : CT A B) (s t : ℝ) :
    (x.shift s).shift t = x.shift (s+t) :=
  ext (Card.shift_shift x.toCard s t)

theorem shift_mono (h : x ≤ y) {s t : ℝ} (k : s ≤ t) : x.shift s ≤ y.shift t :=
  Card.shift_mono h k

theorem reix_mono (h : x ≤ y) (a : A ≃ A') (b : B ≃ B') :
    x.reix a b ≤ y.reix a b :=
  Card.reix_mono h a b

section switch

theorem le_switch_left (x y : CT A B) : x ≤ x.switch y :=
  Card.le_switch_left x.toCard y.toCard

theorem le_switch_right (x y : CT A B) : y ≤ x.switch y :=
  Card.le_switch_right x.toCard y.toCard

theorem switch_le (h : x ≤ z) (k : y ≤ z) : x.switch y ≤ z :=
  Card.switch_le h k

theorem switch_mono {x' y' : CT A B} (h : x ≤ x') (k : y ≤ y') :
    x.switch y ≤ x'.switch y' :=
  Card.switch_mono h k

end switch

section reix
variable (x y : CT A B) (a : A ≃ A') (b : B ≃ B')

@[simp]
theorem reix_refl : x.reix (Equiv.refl A) (Equiv.refl B) = x := rfl

theorem reix_reix (a' : A' ≃ A'') (b' : B' ≃ B'') :
    (x.reix a b).reix a' b' = x.reix (a.trans a') (b.trans b') := rfl

theorem reix_shift (s : ℝ) : (x.shift s).reix a b = (x.reix a b).shift s := rfl

theorem reix_switch :
    (x.switch y).reix a b = (x.reix a b).switch (y.reix a b) := rfl

theorem reix_sum (x' : CT A'' B) (a' : A'' ≃ A''') :
    (x.sum x').reix (Equiv.sumCongr a a') b = (x.reix a b).sum (x'.reix a' b) :=
  ext (Card.reix_sum x.toCard a b x'.toCard a')

theorem reix_prod (x' : CT A'' B'') (a' : A'' ≃ A''') (b' : B'' ≃ B''') :
    (x.prod x').reix (Equiv.prodCongr a a') (Equiv.prodCongr b b') =
      (x.reix a b).prod (x'.reix a' b') := rfl

theorem reix_reps (D : Slot) :
    (x.reps D).reix (Equiv.prodCongr (Equiv.refl D) a) b =
      (x.reix a b).reps D := rfl

end reix

theorem act_mono (h : x ≤ y) (M : Matrix A' A ℚ) (hm : Card.Wide M) :
    x.act M hm ≤ y.act M hm :=
  Card.act_mono h M

theorem sum_mono {x' y' : CT A' B} (h : x ≤ y) (h' : x' ≤ y') :
    x.sum x' ≤ y.sum y' :=
  Card.sum_mono h h'

theorem prod_mono {x' y' : CT A' B'} (h : x ≤ y) (h' : x' ≤ y') :
    x.prod x' ≤ y.prod y' :=
  Card.prod_mono h h'

theorem reps_mono (h : x ≤ y) (D : Slot) : x.reps D ≤ y.reps D :=
  Card.reps_mono h D

theorem cube_mono (h : x ≤ y) (n : ℕ) : x.cube n ≤ y.cube n := by
  induction n with
  | zero => exact h
  | succ n ih => exact prod_mono ih ih

theorem shift_switch (x y : CT A B) (s : ℝ) :
    (x.switch y).shift s = (x.shift s).switch (y.shift s) :=
  ext (Card.shift_switch x.toCard y.toCard s)

theorem shift_sum (x : CT A B) (y : CT A' B) (s : ℝ) :
    (x.sum y).shift s = (x.shift s).sum (y.shift s) :=
  ext (Card.shift_sum x.toCard y.toCard s)

/-- Column reindexing without equality casts. -/
theorem le_of_match (f : x.C → y.C)
    (h : ∀ i j, y.coef i (f j) = x.coef i j) (k : ∀ j, x.score j ≤ y.score (f j)) :
    x ≤ y :=
  Card.le_of_match f h k

theorem equiv_of_match (f : x.C ≃ y.C)
    (h : ∀ i j, y.coef i (f j) = x.coef i j) (k : ∀ j, x.score j = y.score (f j)) :
    x ≤ y ∧ y ≤ x :=
  Card.equiv_of_match f h k

theorem le_of_score (k : ∀ i j, x.score i ≤ y.score j) :
    x ≤ y :=
  Card.le_of_score y.full k

theorem le_origin_shift {s : ℝ} (h : ∀ i, x.score i ≤ s) :
    x ≤ (origin A B).shift s :=
  Card.le_origin_shift h

theorem origin_shift_le {s : ℝ} (h : ∀ i, s ≤ x.score i) :
    (origin A B).shift s ≤ x :=
  Card.origin_shift_le x.full h

/-- A finite window for each full card, by the finite score bounds. -/
theorem bounded (x : CT A B) :
    ∃ s : ℝ, 0 ≤ s ∧ (origin A B).shift (-s) ≤ x ∧ x ≤ (origin A B).shift s :=
  Card.Full.bounded x.full

end CT
end OAI.NumberTheory.BSD.C02
