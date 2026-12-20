module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Twist

/-!
# Triangularity of the twists

The twists are leading-order identity in distribution order, both strictly
and modulo tail (or a strip plus tail in a slot not being twisted).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

open Module
open scoped TensorProduct

variable {k C ι : Type} [Field k] [CommRing C] [Algebra k C] {q : ℕ}

namespace Stage

variable {s : Stage k C q}

/-- Unitriangular preserving the product of the indicated subspaces. -/
def Upper (P : s.D → Submodule k (U k C q ι)) (f : End k (s.W ι)) : Prop :=
  ∀ w a, (∀ b : s.D, a.deg < b.deg → w b ∈ P b) → f w a - w a ∈ P a

namespace Upper
variable {P : s.D → Submodule k (U k C q ι)} {f g : End k (s.W ι)}

lemma one : Upper P 1 := by simp [Upper]

lemma mul (hf : Upper P f) (hg : Upper P g) : Upper P (f*g) := by
  intro w a hw
  rw [End.mul_apply, ← sub_add_sub_cancel _ (g w a) _]
  refine (P a).add_mem (hf _ _ ?_) (hg _ _ hw)
  intro b hb
  rw [← sub_add_cancel (g w b) (w b)]
  exact (P b).add_mem (hg _ _ (fun _ hc => hw _ (hb.trans hc))) (hw b hb)

lemma pow (hf : Upper P f) (n : ℕ) : Upper P (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma maps (hf : Upper P f) {w} (hw : ∀ a, w a ∈ P a) (a) : f w a ∈ P a := by
  rw [← sub_add_cancel (f w a) (w a)]
  exact (P a).add_mem (hf _ _ (fun b _ => hw b)) (hw a)


lemma unit (i : Pos q)
    (h : ∀ a z b, D.Next a z b → ∀ x ∈ P b, scale (s.factor i z) x ∈ P a) :
    Upper P (s.unitShift i) := by
  intro w a hw
  rw [unit_apply, Pi.add_apply, add_sub_cancel_left, lower_apply]
  refine (P a).sum_mem fun z _ => ?_
  rcases next_or_zero (ι := ι) a z with ⟨b, hb⟩ | hz
  · rw [hb.atBag]
    exact h _ _ _ hb _ (hw b (by rw [hb.deg]; omega))
  · rw [hz]; simp

lemma undo {i : Pos q} (h : Upper P (s.unitShift i)) : Upper P (s.undo i) :=
  h.pow _

lemma twist (I) (h : ∀ i ∈ I, Upper P (s.unitShift i)) : Upper P (s.twist I) := by
  induction I using Finset.induction_on with
  | empty => rw [twist_empty]; exact one
  | @insert i I hi ih =>
    rw [twist_insert _ hi]
    simp only [Finset.forall_mem_insert] at h
    exact (h.1.pow _).mul (ih h.2)

end Upper

variable (s)

lemma factor_tail (i : Pos q) {a b : s.D} {z} (h : a.Next z b)
    {x : U k C q ι} (hx : x ∈ s.tail b.room) :
    scale (s.factor i z) x ∈ s.tail a.room := by
  apply s.scale_weight (fun j => if j = i then s.wt z else 0) _ hx
  · simp [h.room]
  · intro j
    by_cases e : j = i <;> simp [e, factor, s.zeta_mem]

lemma upper_tail (i) : Upper (fun a => s.tail a.room) (s.unitShift (ι := ι) i) :=
  Upper.unit i (fun _ _ _ h _ hx => s.factor_tail i h hx)

lemma upper_strip (P : Submodule k (ι → C)) {i j} (h : i ≠ j) :
    Upper (fun a => strip i P ⊔ s.tail a.room) (s.unitShift j) := by
  apply Upper.unit
  intro a z b hb x hx
  obtain ⟨y, hy, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (scale_mem_strip (by simp [factor, h]) hy)
    (s.factor_tail j hb ht)

/-- Order bound. -/
def Through (w : s.W ι) (n : ℕ) : Prop :=
  ∀ b : s.D, n < b.deg → w b = 0

lemma undo_lead (w : s.W ι) (i) (a : s.D) (h : s.Through w a.deg) :
    s.undo i w a = w a := by
  have hu : Upper (fun _ => ⊥) (s.undo (ι := ι) i) :=
    Upper.undo (Upper.unit i (by simp))
  exact sub_eq_zero.mp (hu w a h)

/-- Through one order higher, the first correction is given by `lower`. -/
lemma undo_next (w : s.W ι) (i) (a : s.D) (h : s.Through w (a.deg+1)) :
    s.undo i w a = w a + sign k i • s.lower i w a := by
  by_cases hi : i = 0
  · simp [undo, hi, sign, unit_apply]
  have he : s.unitShift i (s.undo i w) = w := by
    rw [undo, ite_eq_right hi, ← End.mul_apply, ← pow_succ',
      Nat.sub_add_cancel s.pos, unit_pow, End.one_apply]
  have hl : s.lower i (s.undo i w) a = s.lower i w a := by
    rw [lower_apply, lower_apply]
    apply Finset.sum_congr rfl
    intro z _
    rcases next_or_zero (ι := ι) a z with ⟨b, hb⟩ | hz
    · rw [hb.atBag, hb.atBag, undo_lead]
      rwa [hb.deg]
    · rw [hz]; simp
  rw [sign, ite_eq_right hi, neg_smul (1 : k) (s.lower i w a), one_smul, ← sub_eq_add_neg]
  apply eq_sub_of_add_eq
  rw [← hl]
  exact congrFun he a

end Stage
end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
