module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Resource accounting in an ordered additive monoid -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

/-- Monoid with real charges. Think resources. `x ≤ y` means y affords
x (even when coupled to other devices). A coin can be of either sign,
and is special in that we can cancel or move it across the inequality. -/
class Purse (A : Type*) [AddCommMonoid A] [PartialOrder A] where
  cash : ℝ →+ A
  mono : Monotone cash
  closed {x y : A} : (∀ ε : ℝ, 0 < ε → x ≤ y + cash ε) → x ≤ y

export Purse (cash)

variable {A : Type*} [AddCommMonoid A] [PartialOrder A]

section
variable [Purse A]

@[gcongr] lemma cash_le_cash {x y : ℝ} (h : x ≤ y) :
    cash x ≤ (cash y : A) := Purse.mono h

lemma cash_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ (cash x : A) := by
  simpa only [map_zero] using cash_le_cash (A:=A) h

variable [IsOrderedAddMonoid A]

lemma cash_move {x y : A} (c : ℝ) : x + cash c ≤ y ↔ x ≤ y + cash (-c) := by
  constructor
  · intro h
    simpa only [add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]
      using add_le_add_left h (cash (-c))
  · intro h
    simpa only [add_assoc, ← map_add, neg_add_cancel, map_zero, add_zero]
      using add_le_add_left h (cash c)

@[simp] lemma cash_cancel {x y : A} (c : ℝ) : x + cash c ≤ y + cash c ↔ x ≤ y := by
  rw [cash_move, add_assoc, ← map_add, add_neg_cancel, map_zero, add_zero]

omit [IsOrderedAddMonoid A] in
lemma cash_close {x y : A} {c : ℝ} (h : ∀ b : ℝ, c < b → x ≤ y + cash b) :
    x ≤ y + cash c := by
  refine Purse.closed fun ε hε => ?_
  rw [add_assoc, ← map_add]
  exact h _ (lt_add_of_pos_right c hε)

end

/-- Tokens can be discarded or duplicated. -/
class Token (x : A) : Prop where
  nonneg : 0 ≤ x
  idem : x + x = x

lemma token_nn (x : A) [Token x] : 0 ≤ x := Token.nonneg

lemma token_sq (x : A) [Token x] : x + x = x := Token.idem

instance : Token (0 : A) := ⟨le_rfl, add_zero _⟩

lemma Token.map {x : A} (h : Token x)
    {B : Type*} [AddCommMonoid B] [PartialOrder B]
    (f : A →+ B) (hf : Monotone f) :
    Token (f x) := by
  refine ⟨?_, ?_⟩
  · simpa using hf h.nonneg
  · rw [← map_add, h.idem]

/-- x can be added freely in presence of y. -/
def Free (x y : A) := y + x ≤ y

lemma free_refl (x : A) [Token x] : Free x x := (token_sq x).le

lemma free_zero (x : A) : Free 0 x := (add_zero _).le

variable [IsOrderedAddMonoid A] {x y z : A}


instance [Token x] [Token y] : Token (x + y) :=
  ⟨add_nonneg Token.nonneg Token.nonneg,
    by rw [add_add_add_comm, token_sq, token_sq]⟩

lemma Free.eq [Token x] (h : Free x y) : y + x = y := le_antisymm h
  (le_add_of_nonneg_right (token_nn x))

lemma Free.more (h : Free x y) (z : A) : Free x (y + z) := by
  unfold Free
  rw [add_right_comm]
  exact add_le_add_left h _

lemma Free.add (h : Free x z) (g : Free y z) : Free (x + y) z := by
  unfold Free
  rw [← add_assoc]
  exact (add_le_add_left h y).trans g

lemma Free.weaken (h : Free y z) (g : x ≤ y) : Free x z :=
  (add_le_add_right g _).trans h

lemma Free.le [Token y] (h : Free x y) : x ≤ y :=
  (le_add_of_nonneg_left (token_nn y)).trans h

lemma free_iff [Token y] : Free x y ↔ x ≤ y :=
  ⟨Free.le, (free_refl y).weaken⟩

lemma Free.trans [Token y] (h : Free x y) (g : Free y z) : Free x z :=
  g.weaken h.le

lemma add_le_token [Token z] (h : x ≤ z) (g : y ≤ z) : x + y ≤ z :=
  (add_le_add h g).trans_eq (token_sq z)

variable {ι : Type*} {s : Finset ι} {f : ι → A}

lemma free_sum (h : ∀ i ∈ s, Free (f i) x) : Free (∑ i ∈ s, f i) x :=
  Finset.sum_induction _ (fun z => Free z x) (fun _ _ => Free.add) (free_zero _) h

lemma sum_le_token [Token x] (h : ∀ i ∈ s, f i ≤ x) :
    ∑ i ∈ s, f i ≤ x :=
  (free_sum (fun i hi => free_iff.mpr (h i hi))).le

lemma token_sum (h : ∀ i ∈ s, Token (f i)) : Token (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (by intros; infer_instance) inferInstance h

instance [∀ i, Token (f i)] : Token (∑ i ∈ s, f i) :=
  token_sum fun _ _ => inferInstance

lemma le_token_sum [∀ i, Token (f i)] {i : ι} (hi : i ∈ s) :
    f i ≤ ∑ j ∈ s, f j :=
  Finset.single_le_sum (fun _ _ => token_nn _) hi

lemma le_token_total [Fintype ι] (f : ι → A) [∀ i, Token (f i)] (i : ι) :
    f i ≤ ∑ j, f j :=
  le_token_sum (Finset.mem_univ i)
