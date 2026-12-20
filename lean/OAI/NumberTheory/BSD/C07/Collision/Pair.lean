module

public import OAI.NumberTheory.HeckeWeil.AR.Gap
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Savings for a row pair in a filtered lattice

The lemma `OAI.NumberTheory.BSD.Collision.pair_le` works with a valuation; hypotheses
on certain inclusions only have to hold up to null length.
-/

noncomputable section
open Finset OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Collision
variable {L : Type*} [Lattice L] (v : Val L)

private def grade (X s t : L) : ℝ := v.gap X s - v.gap X t

private lemma grade_eq (X : L) {s t : L} (h : s ≤ t) :
    grade v X s t = v.gap (X ⊓ t) s := by
  rw [grade, v.gap_eq, v.gap_eq, v.gap_eq, inf_assoc, inf_eq_right.mpr h]
  ring

private lemma grade_mono {s t X Y : L} (h : s ≤ t) (hxy : X ⊓ t ≤ Y) :
    grade v X s t ≤ grade v Y s t := by
  rw [grade_eq v _ h, grade_eq v _ h]
  exact v.gap_mono_left (le_inf hxy inf_le_right) _

private lemma grade_le {s t X Y : L} (h : s ≤ t) (hxy : v.gap X (s ⊔ Y) = 0) :
    grade v X s t ≤ grade v Y s t := calc
  _ ≤ grade v (s ⊔ Y) s t := by
    rw [grade_eq v _ h, grade_eq v _ h]
    cash only [v.gap_triangle (X ⊓ t) ((s ⊔ Y) ⊓ t) s, v.gap_inf_right_le X (s ⊔ Y) t, hxy]
  _ ≤ _ := by
    rw [grade, grade, v.gap_sup']
    exact sub_le_sub_left (v.gap_mono_left le_sup_right _) _

private lemma gap_sup_zero {X Y Z : L}
    (hx : v.gap X Z = 0) (hy : v.gap Y Z = 0) :
    v.gap (X ⊔ Y) Z = 0 := by
  refine le_antisymm ?_ (v.gap_nonneg ..)
  simpa [hx, hy] using v.gap_sup_le X Y Z Z

private lemma meet_le {X Y A B : L} (hx : v.gap X A = 0) (hy : v.gap Y B = 0) :
    v X + v Y - v (X ⊔ Y) ≤ v (A ⊓ B) := by
  cash [v.gap_inf_le X Y A B, v.add X Y, v.sub_le_gap (X ⊓ Y) (A ⊓ B)]

section
variable [OrderBot L] (n : ℕ) (N U W : ℕ → L)

private lemma gap_finset_sup_zero {ι : Type*} (S : Finset ι) (f : ι → L) (Z : L)
    (h : ∀ i ∈ S, v.gap (f i) Z = 0) :
    v.gap (S.sup f) Z = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sup_empty]; exact v.gap_of_le bot_le
  | insert _ _ _ ih =>
    rw [sup_insert]
    exact gap_sup_zero v (h _ (mem_insert_self ..)) (ih fun i hi => h i (mem_insert_of_mem hi))

private lemma assemble (A : L) (mono : ∀ i j, i ≤ j → j ≤ n → N i ≤ N j)
    (ha : ∀ j ≤ n, v.gap (U j ⊓ N j) A = 0)
    (hw : ∀ i j, i < j → j ≤ n → v.gap (U j ⊓ N j) (N i ⊔ W i) = 0) :
    ∃ X : L, X ≤ N n ∧ v.gap X A = 0 ∧
      (∀ j ≤ n, U j ⊓ N j ≤ X) ∧
      (∀ i < n, v.gap X (N i ⊔ W i) = 0) := by
  refine ⟨(range (n+1)).sup fun j => U j ⊓ N j, ?_, ?_, ?_, ?_⟩
  · refine Finset.sup_le fun j hj => inf_le_right.trans (mono j n ?_ le_rfl)
    exact Nat.lt_succ_iff.mp (mem_range.mp hj)
  · exact gap_finset_sup_zero v _ _ _ fun j hj => ha j (Nat.lt_succ_iff.mp (mem_range.mp hj))
  · intro j hj
    exact Finset.le_sup (f := fun j => U j ⊓ N j) (mem_range.mpr (Nat.lt_succ_of_le hj))
  · intro i hi
    refine gap_finset_sup_zero v _ _ _ fun j hj => ?_
    rcases lt_or_ge i j with h | h
    · exact hw i j h (Nat.lt_succ_iff.mp (mem_range.mp hj))
    · exact v.gap_of_le (inf_le_right.trans ((mono _ _ h hi.le).trans le_sup_left))

/-- Pair estimate. `N` is a step filtration. We seek length of intersection
of A and B. At each time j we have a piece of A, the truncation of `U j`
to `N j`, and similarly with B, V. Both pieces are controlled from above
on each *earlier* step: modulo `N i` they lie in `W i`.

Then on each step we score (graded length of `U` plus graded length of `V`
minus graded length of `W`), using U and V from right endpoint, W from left.
In total the intersection has length at least the sum of scores. -/
private theorem pair_estimate (U V W : ℕ → L) (A B : L)
    (bot : v ⊥ = 0) (zero : v (N 0) = 0)
    (mono : ∀ i j, i ≤ j → j ≤ n → N i ≤ N j)
    (ha : ∀ j ≤ n, v.gap (U j ⊓ N j) A = 0)
    (hb : ∀ j ≤ n, v.gap (V j ⊓ N j) B = 0)
    (hu : ∀ i j, i < j → j ≤ n → v.gap (U j ⊓ N j) (N i ⊔ W i) = 0)
    (hv : ∀ i j, i < j → j ≤ n → v.gap (V j ⊓ N j) (N i ⊔ W i) = 0)
    (f : ℕ → ℝ)
    (hf : ∀ i < n, f i ≤
        (v.gap (U (i+1)) (N i) - v.gap (U (i+1)) (N (i+1))) +
        (v.gap (V (i+1)) (N i) - v.gap (V (i+1)) (N (i+1))) -
        (v.gap (W i) (N i) - v.gap (W i) (N (i+1)))) :
    ∑ i ∈ range n, f i ≤ v (A ⊓ B) := by
  obtain ⟨X, xn, xa, ux, xw⟩ := assemble v n N U W A mono ha hu
  obtain ⟨Y, yn, yb, vy, yw⟩ := assemble v n N V W B mono hb hv
  refine le_trans ?_ (meet_le v xa yb)
  have sum (Z : L) (h : Z ≤ N n) :
      v Z = ∑ i ∈ range n, grade v Z (N i) (N (i+1)) := by
    have hm : v (Z ⊓ N 0) = 0 := le_antisymm
      ((v.mono inf_le_right).trans zero.le)
      (bot.ge.trans (v.mono bot_le))
    unfold grade
    rw [sum_range_sub' (fun i => v.gap Z (N i)), v.gap_of_le h, v.gap_eq]
    simp [hm]
  rw [sum X xn, sum Y yn, sum _ (sup_le xn yn), ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  have hn := mono i (i+1) (Nat.le_succ _) hi
  exact (hf i hi).trans (sub_le_sub
    (add_le_add (grade_mono v hn (ux _ hi)) (grade_mono v hn (vy _ hi)))
    (grade_le v hn (gap_sup_zero v (xw i hi) (yw i hi))))

end

variable [OrderTop L]
open OrderDual

private def dual : Val Lᵒᵈ where
  eval x := v ⊤ - v (ofDual x)
  mono := fun _ _ h => sub_le_sub_left (v.mono h) _
  add x y := by
    simp only [_root_.ofDual_inf, _root_.ofDual_sup]
    cash only [v.add (ofDual x) (ofDual y)]

private lemma dual_gap (x y : Lᵒᵈ) : (dual v).gap x y = v.gap (ofDual y) (ofDual x) := by
  rw [Val.gap_eq, v.gap_eq_sup]
  change (v ⊤ - v (ofDual x)) - (v ⊤ - v (ofDual x ⊔ ofDual y)) = _
  rw [sup_comm]
  ring

/-- The row pair estimate in primal notation (see proof for explanation
in dual terms). The `N` filtration here is *descending*. -/
public theorem pair_le (n : ℕ) (N U V W : ℕ → L) (A B : L)
    (zero : v (N 0) = v ⊤)
    (mono : ∀ i j, i ≤ j → j ≤ n → N j ≤ N i)
    (ha : ∀ j ≤ n, v.gap A (U j ⊔ N j) = 0)
    (hb : ∀ j ≤ n, v.gap B (V j ⊔ N j) = 0)
    (hu : ∀ i j, i < j → j ≤ n → v.gap (N i ⊓ W i) (U j ⊔ N j) = 0)
    (hv : ∀ i j, i < j → j ≤ n → v.gap (N i ⊓ W i) (V j ⊔ N j) = 0)
    (f : ℕ → ℝ)
    (hf : ∀ i < n, f i ≤
        (v.gap (N i) (U (i+1)) - v.gap (N (i+1)) (U (i+1))) +
        (v.gap (N i) (V (i+1)) - v.gap (N (i+1)) (V (i+1))) -
        (v.gap (N i) (W i) - v.gap (N (i+1)) (W i))) :
    ∑ i ∈ range n, f i ≤ v ⊤ - v (A ⊔ B) := by
  have bot : dual v ⊥ = 0 := sub_self (v ⊤)
  have hz : dual v (toDual (N 0)) = 0 := sub_eq_zero.mpr zero.symm
  have h := pair_estimate (dual v) n (toDual ∘ N) (toDual ∘ U) (toDual ∘ V)
    (toDual ∘ W) (toDual A) (toDual B) bot hz mono
  simp only [dual_gap] at h
  exact h ha hb hu hv f hf

end OAI.NumberTheory.BSD.Collision
