module

public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Regrouping of raw repetitions

Slot combinatorics for a concrete rate atlas using repetition counts. The
order in a refinement groups consecutive repetitions. To obtain coherent
`k`-fold refinement *just from a binary joining rule*, use a special binary
regrouping when combining counts `a,b` with `b = k*a`. Arrange `b` as `a`
rows of size `k` and insert one of the first block's `a` slots at the start
of each row.
-/

@[expose] public section

namespace OAI.Combinatorics.Langlands.RateSlots

variable {a b w k m : ℕ}

lemma trans (h : m * a = b) (g : k * b = w) : m * k * a = w := by
  rw [Nat.mul_comm m k, Nat.mul_assoc, h, g]

lemma step (h : k * a = b) (g : a + b = w) : (k + 1) * a = w := by
  rw [Nat.succ_mul, h, Nat.add_comm, g]

/-- Indexing slots as a row (`Fin a`) and a position (`Fin k`). -/
def idx (h : k * a = w) : Fin a × Fin k ≃ Fin w :=
  finProdFinEquiv.trans (finCongr (by rw [Nat.mul_comm, h]))

lemma idx_trans (h : m * a = b) (g : k * b = w) (x : Fin a) (j : Fin m) (i : Fin k) :
    idx g (idx h (x, j), i) = idx (trans h g) (x, finProdFinEquiv (j,i)) := by
  apply Fin.ext
  simp [idx, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
  ac_rfl

lemma idx_one (x : Fin a) : idx (Nat.one_mul a) (x, 0) = x := by
  ext; simp [idx]

def prepend : Fin a ⊕ (Fin a × Fin k) ≃ Fin a × Fin (k+1) where
  toFun := Sum.elim (fun x => (x, 0)) (fun x => (x.1, x.2.succ))
  invFun x := Fin.cases (.inl x.1) (fun i => .inr (x.1, i)) x.2
  left_inv x := by cases x <;> simp
  right_inv := by
    rintro ⟨x,i⟩
    cases i using Fin.cases <;> simp

def weave (h : k * a = b) (g : a + b = w) : Fin a ⊕ Fin b ≃ Fin w :=
  ((Equiv.refl _).sumCongr (idx h).symm).trans (prepend.trans (idx (step h g)))

/-- Binary regrouping of slots. -/
def wire (g : a + b = w) : Fin a ⊕ Fin b ≃ Fin w :=
  if h : (b / a) * a = b then weave h g
  else finSumFinEquiv.trans (finCongr g)

lemma wire_eq (h : k * a = b) (g : a + b = w) : wire g = weave h g := by
  by_cases ha : a = 0
  · subst a
    rw [Nat.mul_zero] at h
    subst b
    apply Equiv.ext
    rintro (x|x) <;> exact Fin.elim0 x
  obtain rfl := Nat.eq_div_of_mul_eq_left ha h
  exact dite_eq_left h

lemma wire_left (h : k * a = b) (g : a + b = w) (x : Fin a) :
    wire g (.inl x) = idx (step h g) (x, 0) := by
  rw [wire_eq h g]
  rfl

lemma wire_right (h : k * a = b) (g : a + b = w) (x : Fin a) (i : Fin k) :
    wire g (.inr (idx h (x,i))) = idx (step h g) (x,i.succ) := by
  rw [wire_eq h g]
  simp [weave, prepend]

variable {A B : Type*}

/-- Combining two strings. -/
def join (g : a + b = w) (A : Type*) : (Fin a → A) × (Fin b → A) ≃ (Fin w → A) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans ((wire g).arrowCongr (.refl _))

lemma join_apply (g : a + b = w) (x) (i) :
    join g A x i = Sum.elim x.1 x.2 ((wire g).symm i) := rfl

lemma map_join (g : a + b = w) (f : A → B) (x) :
    f ∘ join g A x = join g B (f ∘ x.1, f ∘ x.2) := by
  funext i
  rw [Function.comp_apply, join_apply, join_apply]
  cases (wire g).symm i <;> rfl

/-- Projection corresponding to refinement. -/
def pick (h : k * a = w) (i : Fin k) (x : Fin w → A) (j : Fin a) : A :=
  x (idx h (j,i))

lemma pick_one (x : Fin a → A) : pick (Nat.one_mul a) 0 x = x := by
  funext j
  rw [pick, idx_one]

lemma pick_zero (h : k * a = b) (g : a + b = w) (x) :
    pick (step h g) 0 (join g A x) = x.1 := by
  funext j
  rw [pick, ← wire_left h g, join_apply, Equiv.symm_apply_apply]
  rfl

lemma pick_succ (h : k * a = b) (g : a + b = w) (i : Fin k) (x) :
    pick (step h g) i.succ (join g A x) = pick h i x.2 := by
  funext j
  rw [pick, ← wire_right h g, join_apply, Equiv.symm_apply_apply]
  rfl

lemma pick_pick (h : m * a = b) (g : k * b = w) (j i) (x : Fin w → A) :
    pick h j (pick g i x) = pick (trans h g) (finProdFinEquiv (j,i)) x := by
  funext s
  rw [pick, pick, pick, idx_trans]

end OAI.Combinatorics.Langlands.RateSlots
