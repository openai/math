module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Diagram
public import Mathlib.Data.Matrix.Block

/-!
# Basic operations on literal matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open Filter
open scoped Matrix

variable {S : Type}

/-- Cost `c` at index `l`. -/
def Tally [Norm S] (l : ℕ) {I J : Type} (M : Matrix I J S) (c : ℝ) : Prop :=
  ∀ i j, ‖M i j‖ ≤ Real.exp (c * l)

namespace Tally

variable {l : ℕ} {I J K : Type} {M N : Matrix I J S} {c d : ℝ}

lemma mono [Norm S] (h : Tally l M c) (e : c ≤ d) : Tally l M d :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right e (by positivity)))

lemma transpose [Norm S] (h : Tally l M c) : Tally l Mᵀ c :=
  fun _ _ => h ..

lemma submatrix [Norm S] (h : Tally l M c) {I' J' : Type} (i : I' → I) (j : J' → J) :
    Tally l (M.submatrix i j) c := fun _ _ => h ..

lemma blocks [Norm S] {I' J' : Type} {B : Matrix I J' S} {C : Matrix I' J S}
    {D : Matrix I' J' S} (a : Tally l M c) (b : Tally l B c)
    (h : Tally l C c) (d : Tally l D c) : Tally l (Matrix.fromBlocks M B C D) c := by
  rintro (i | i) (j | j)
  · exact a i j
  · exact b i j
  · exact h i j
  · exact d i j

variable [NormedField S]

lemma zero : Tally l (0 : Matrix I J S) c :=
  fun _ _ => (norm_zero.trans_le (Real.exp_nonneg _))

lemma one [DecidableEq I] : Tally l (1 : Matrix I I S) 0 := by
  intro i j
  rw [Matrix.one_apply, zero_mul, Real.exp_zero]
  split <;> simp

lemma neg (h : Tally l M c) : Tally l (-M) c :=
  fun i j => (norm_neg _).trans_le (h i j)

variable [IsUltrametricDist S]

lemma add (h : Tally l M c) (k : Tally l N c) : Tally l (M + N) c := by
  intro i j
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h i j) (k i j))

lemma sub (h : Tally l M c) (k : Tally l N c) : Tally l (M - N) c :=
  sub_eq_add_neg M N ▸ h.add k.neg

lemma mul {Q : Matrix J K S} [Fintype J] (h : Tally l M c) (k : Tally l Q d) :
    Tally l (M * Q) (c + d) := by
  intro i j
  rw [Matrix.mul_apply, add_mul, Real.exp_add]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro t _
  rw [norm_mul]
  exact mul_le_mul (h i t) (k t j) (norm_nonneg _) (Real.exp_nonneg _)

end Tally

namespace Ink

variable {X Y Z X' Y' : Block}

def blocks (A : Ink X Y S) (B : Ink X' Y S) (C : Ink X Y' S) (D : Ink X' Y' S) :
    Ink (X.pair X') (Y.pair Y') S := fun l => Matrix.fromBlocks (A l) (B l) (C l) (D l)

def submatrix (M : Ink X Y S) (i : ∀ l, Y'.idx l → Y.idx l) (j : ∀ l, X'.idx l → X.idx l) :
    Ink X' Y' S := fun l => (M l).submatrix (i l) (j l)

namespace Bound

variable {M N : Ink X Y S} {c d : ℝ}

lemma eventually [Norm S] (h : M.Bound c) (e : c < d) :
    ∀ᶠ l in atTop, Tally l (M l) d := h d e

lemma of_eventually [Norm S] (h : ∀ᶠ l in atTop, Tally l (M l) c) : M.Bound c :=
  fun _ e => h.mono fun _ t => t.mono e.le

lemma mono [Norm S] (h : M.Bound c) (e : c ≤ d) : M.Bound d :=
  fun _ f => h _ (e.trans_lt f)

lemma congr [Norm S] (h : M.Bound c) (e : ∀ᶠ l in atTop, M l = N l) : N.Bound c := by
  intro d f
  filter_upwards [e, h d f] with i e t
  rwa [← e]

lemma transpose [Norm S] (h : M.Bound c) : M.transpose.Bound c :=
  fun _ e => (h.eventually e).mono fun _ t => t.transpose

lemma submatrix [Norm S] (h : M.Bound c) (i j) :
    (M.submatrix (X' := X') (Y' := Y') i j).Bound c :=
  fun _ e => (h.eventually e).mono fun l t => t.submatrix (i l) (j l)

lemma blocks [Norm S] {B : Ink X' Y S} {C : Ink X Y' S} {D : Ink X' Y' S}
    (a : M.Bound c) (b : B.Bound c) (g : C.Bound c) (f : D.Bound c) :
    (M.blocks B C D).Bound c := by
  intro _ e
  filter_upwards [a.eventually e, b.eventually e, g.eventually e, f.eventually e] with _ a b g f
  exact a.blocks b g f

variable [NormedField S]

lemma zero : Bound (0 : Ink X Y S) c := of_eventually (.of_forall fun _ => Tally.zero)

lemma id : Bound (id X : Ink X X S) 0 := of_eventually (.of_forall fun _ => Tally.one)

lemma neg (h : M.Bound c) : Bound (-M) c :=
  fun _ e => (h.eventually e).mono fun _ t => t.neg

variable [IsUltrametricDist S]

lemma add (h : M.Bound c) (k : N.Bound c) : Bound (M + N) c := by
  intro _ e
  filter_upwards [h.eventually e, k.eventually e] with _ h k
  exact h.add k

lemma sub (h : M.Bound c) (k : N.Bound c) : Bound (M - N) c :=
  sub_eq_add_neg M N ▸ h.add k.neg

lemma seq {P : Ink Y Z S} (h : M.Bound c) (k : P.Bound d) : (M.seq P).Bound (c + d) := by
  intro s e
  obtain ⟨r, g, f⟩ := exists_between (lt_sub_iff_add_lt.mpr e)
  filter_upwards [h.eventually g, k.eventually (show d < s - r by linarith)] with _ h k
  exact (k.mul h).mono (sub_add_cancel ..).le

end Bound

variable {p : ℕ} [Fact p.Prime] {M N : Ink X Y (QpBar p)}

namespace Fixed

lemma congr (h : M.Fixed) (e : ∀ᶠ l in atTop, M l = N l) : N.Fixed := by
  filter_upwards [h] with _ t
  filter_upwards [t, e] with _ t e
  rwa [← e]

lemma transpose (h : M.Fixed) : M.transpose.Fixed := by
  filter_upwards [h] with _ t
  filter_upwards [t] with _ t
  exact fun _ _ => t ..

lemma submatrix (h : M.Fixed) (i j) :
    (M.submatrix (X' := X') (Y' := Y') i j).Fixed := by
  filter_upwards [h] with _ t
  filter_upwards [t] with _ t
  exact fun _ _ => t ..

lemma blocks {B : Ink X' Y (QpBar p)} {C : Ink X Y' (QpBar p)} {D : Ink X' Y' (QpBar p)}
    (a : M.Fixed) (b : B.Fixed) (c : C.Fixed) (d : D.Fixed) : (M.blocks B C D).Fixed := by
  filter_upwards [a, b, c, d] with _ a b c d
  filter_upwards [a, b, c, d] with _ a b c d
  rintro (i | i) (j | j)
  · exact a i j
  · exact b i j
  · exact c i j
  · exact d i j

lemma zero : Fixed (0 : Ink X Y (QpBar p)) :=
  .of_forall fun E => .of_forall fun _ _ _ => E.zero_mem

lemma id : Fixed (id X : Ink X X (QpBar p)) := by
  refine .of_forall fun E => .of_forall fun _ _ _ => ?_
  rw [Ink.id, Matrix.one_apply]
  split
  · exact E.one_mem
  · exact E.zero_mem

lemma neg (h : M.Fixed) : Fixed (-M) := by
  filter_upwards [h] with E h
  filter_upwards [h] with _ h
  exact fun _ _ => E.neg_mem (h ..)

lemma add (h : M.Fixed) (k : N.Fixed) : Fixed (M + N) := by
  filter_upwards [h, k] with E h k
  filter_upwards [h, k] with _ h k
  exact fun _ _ => E.add_mem (h ..) (k ..)

lemma sub (h : M.Fixed) (k : N.Fixed) : Fixed (M - N) :=
  sub_eq_add_neg M N ▸ h.add k.neg

lemma seq {P : Ink Y Z (QpBar p)} (h : M.Fixed) (k : P.Fixed) : (M.seq P).Fixed := by
  filter_upwards [h, k] with E h k
  filter_upwards [h, k] with _ h k i j
  rw [Ink.seq, Matrix.mul_apply]
  exact sum_mem fun _ _ => E.mul_mem (k ..) (h ..)

end Fixed

namespace Small

lemma congr (h : M.Small) (e : ∀ᶠ l in atTop, M l = N l) : N.Small := by
  obtain ⟨c, t⟩ := h.bound
  exact ⟨h.fixed.congr e, c, t.congr e⟩

lemma transpose (h : M.Small) : M.transpose.Small := by
  obtain ⟨c, t⟩ := h.bound
  exact ⟨h.fixed.transpose, c, t.transpose⟩

lemma submatrix (h : M.Small) (i j) :
    (M.submatrix (X' := X') (Y' := Y') i j).Small := by
  obtain ⟨c, t⟩ := h.bound
  exact ⟨h.fixed.submatrix i j, c, t.submatrix i j⟩

lemma eventually (h : M.Small) : ∀ᶠ c in atTop, M.Bound c := by
  obtain ⟨c, t⟩ := h.bound
  filter_upwards [eventually_ge_atTop c] with _ r using t.mono r

lemma blocks {B : Ink X' Y (QpBar p)} {C : Ink X Y' (QpBar p)} {D : Ink X' Y' (QpBar p)}
    (a : M.Small) (b : B.Small) (c : C.Small) (d : D.Small) : (M.blocks B C D).Small := by
  obtain ⟨r, ⟨u, v⟩, w, z⟩ :=
    ((a.eventually.and b.eventually).and (c.eventually.and d.eventually)).exists
  exact ⟨a.fixed.blocks b.fixed c.fixed d.fixed, r, u.blocks v w z⟩

lemma zero : Small (0 : Ink X Y (QpBar p)) := ⟨.zero, 0, .zero⟩

lemma id : Small (id X : Ink X X (QpBar p)) := ⟨.id, 0, .id⟩

lemma neg (h : M.Small) : Small (-M) := by
  obtain ⟨c, t⟩ := h.bound
  exact ⟨h.fixed.neg, c, t.neg⟩

lemma add (h : M.Small) (k : N.Small) : Small (M + N) := by
  obtain ⟨c, u, v⟩ := (h.eventually.and k.eventually).exists
  exact ⟨h.fixed.add k.fixed, c, u.add v⟩

lemma sub (h : M.Small) (k : N.Small) : Small (M - N) :=
  sub_eq_add_neg M N ▸ h.add k.neg

lemma seq {P : Ink Y Z (QpBar p)} (h : M.Small) (k : P.Small) : (M.seq P).Small := by
  obtain ⟨c, u, v⟩ := (h.eventually.and k.eventually).exists
  exact ⟨h.fixed.seq k.fixed, c+c, u.seq v⟩

end Small

end Ink

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
