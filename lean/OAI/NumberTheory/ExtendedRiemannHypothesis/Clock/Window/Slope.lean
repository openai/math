module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Newton
public import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Submonoid.BigOperators

/-!
# Slope support

We first record that a grading on a ring induces a grading on its polarized series, given
weights on the colors. We use two such gradings on matrices of cells:

* Here: slope support (on either side of a given threshold), graded by a degree
  which is just the number of slots.
* Later, for the Pot credit calculation: add a second grading by credits.

We prove slope support of the two inverse factors (`fast` and `slow`) and also of the
actual factors, defined here (`fastFactor` and `slowFactor`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {α R : Type*} [Ring R]

namespace Series

variable {ι : Type*} [AddCommMonoid ι]

/-- Given a grading of the coefficient ring and weights on the colors,
this says all the coefficients have grade equal to the total weight plus an offset. -/
def Graded (G : ι → AddSubgroup R) (w : Multiset α →+ ι) (d : ι) (f : Series α R) : Prop :=
  ∀ s, coeff s f ∈ G (w s + d)

variable {G : ι → AddSubgroup R} {w : Multiset α →+ ι} {d e : ι} {f g : Series α R}

theorem Graded.sub (hf : Graded G w d f) (hg : Graded G w d g) :
    Graded G w d (f - g) := by
  intro s
  rw [map_sub]
  exact sub_mem (hf s) (hg s)

theorem graded_const {r : R} (h : r ∈ G d) : Graded G w d (const r) := by
  intro s
  rw [coeff_const]
  split
  · subst s; rwa [map_zero, zero_add]
  · exact zero_mem _

variable [SetLike.GradedMonoid G]

theorem graded_one : Graded G w 0 1 :=
  graded_const (SetLike.one_mem_graded G)

theorem Graded.mul (hf : Graded G w d f) (hg : Graded G w e g) :
    Graded G w (d + e) (f * g) := by
  intro s
  rw [coeff_mul]
  apply multiset_sum_mem
  intro _ hx
  obtain ⟨p, h, rfl⟩ := Multiset.mem_map.mp hx
  rw [← Multiset.mem_antidiagonal.mp h, map_add, add_add_add_comm]
  exact SetLike.mul_mem_graded (hf _) (hg _)

theorem Graded.mul_left (hf : Graded G w 0 f) (hg : Graded G w d g) :
    Graded G w d (f * g) := by simpa only [zero_add] using hf.mul hg

theorem Graded.mul_right (hf : Graded G w d f) (hg : Graded G w 0 g) :
    Graded G w d (f * g) := by simpa only [add_zero] using hf.mul hg

/-- If `f` has grade 0 and constant coefficient 1, so does its inverse. -/
theorem Graded.inverse (hf : Graded G w 0 f) (h₁ : coeff 0 f = 1) (h : f * g = 1) :
    Graded G w 0 g := by
  have aux (n : ℕ) : ∃ p, Graded G w 0 p ∧ Vanishes n (g - p) := by
    induction n with
    | zero => exact ⟨_, graded_one, vanishes_zero _⟩
    | succ n ih =>
      obtain ⟨p, hp, hv⟩ := ih
      refine ⟨1 - (f - 1) * p, graded_one.sub ((hf.sub graded_one).mul_left hp), ?_⟩
      have e : g - (1 - (f - 1) * p) = (1 - f) * (g - p) := by
        rw [mul_sub, sub_mul _ _ g, one_mul, h, ← neg_sub f 1, neg_mul,
          sub_neg_eq_add, sub_add]
      rw [e, Nat.add_comm]
      exact (vanishes_one.mpr (by simp [h₁])).mul hv
  intro s
  obtain ⟨p, hp, hv⟩ := aux (s.card + 1)
  have he := hv s (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  exact hp s

theorem graded_expo {T : α → R} (h : ∀ x, T x ∈ G (w {x})) :
    Graded G w 0 (expo T) := by
  have aux (l : List α) : (l.map T).prod ∈ G (w (l : Multiset α)) := by
    induction l with
    | nil => simpa using SetLike.one_mem_graded G
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, map_add]
      exact SetLike.mul_mem_graded (h x) ih
  intro s
  rw [add_zero, coeff_expo]
  simpa using aux s.toList

end Series

variable {C : Type*}

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

/-- A displacement on the allowed side. To admit the unit we also allow zero displacement
at degree zero. -/
def Side.possible (side : Side) (u : ℝ) (n : ℕ) (d : ℝ) : Prop :=
  side.allows u n d ∨ (n = 0 ∧ d = 0)

theorem Side.possible.add {side : Side} {u d d' : ℝ} {n n' : ℕ}
    (h : side.possible u n d) (h' : side.possible u n' d') :
    side.possible u (n + n') (d + d') := by
  rcases h with h | ⟨rfl, rfl⟩
  · rcases h' with h' | ⟨rfl, rfl⟩
    · left
      cases side with
      | fast => simpa only [allows, Nat.cast_add, add_mul] using add_le_add h h'
      | slow => simpa only [allows, Nat.cast_add, add_mul] using add_lt_add h h'
    · rw [add_zero, add_zero]
      exact .inl h
  · simpa using h'

/-- The slope support grading. -/
def slope (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) : AddSubgroup Mat where
  carrier := {M | ∀ i j, M i j ≠ 0 → side.possible u n (t i - t j)}
  zero_mem' _ _ h := (h rfl).elim
  neg_mem' h i j hne := h i j (by simpa using hne)
  add_mem' := by
    intro M N h h' i j hne
    by_cases hM : M i j = 0
    · exact h' i j (by simpa [hM] using hne)
    · exact h i j hM

theorem allows_of_mem_slope {side : Side} {t : C → ℝ} {u : ℝ} {n : ℕ} {M : Mat}
    (h : M ∈ slope side t u n) (hn : n ≠ 0) {i j} (hij : M i j ≠ 0) :
    side.allows u n (t i - t j) :=
  (h i j hij).resolve_right (fun h' => hn h'.1)

variable [Fintype C] [DecidableEq C]

instance (side : Side) (t : C → ℝ) (u : ℝ) :
    SetLike.GradedMonoid (slope (R := R) side t u) where
  one_mem := by
    intro i j h
    have : i = j := by
      by_contra hij
      exact h (by rw [Matrix.one_apply, ite_eq_right hij])
    exact .inr ⟨rfl, by rw [this, sub_self]⟩
  mul_mem := by
    intro n n' M N h h' i j hij
    rw [Matrix.mul_apply] at hij
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    rw [← sub_add_sub_cancel (t i) (t k) (t j)]
    exact (h i k (left_ne_zero_of_mul hk)).add (h' k j (right_ne_zero_of_mul hk))

/-- Slope support of a series. -/
abbrev OnSide (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : Ser) : Prop :=
  Graded (slope side t u) Multiset.cardHom n f

theorem onSide_cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : Ser) :
    OnSide side t u n (cut side t u n f) := by
  intro s i j h
  rw [coeff_cut, mask_apply] at h
  split at h
  · exact .inl ‹_›
  · exact (h rfl).elim

theorem OnSide.derivative {side : Side} {t : C → ℝ} {u : ℝ} {f : Ser}
    (hf : OnSide side t u 0 f) (x : α) : OnSide side t u 1 (D x f) := by
  intro s
  rw [coeff_D]
  simpa using hf (x ::ₘ s)

theorem OnSide.cut_eq {side : Side} {t : C → ℝ} {u : ℝ} {f : Ser}
    (hf : OnSide side t u 1 f) : cut side t u 1 f = f := by
  ext s i j
  rw [coeff_cut, mask_apply]
  by_cases h : coeff s f i j = 0
  · simp [h]
  · exact ite_eq_left (allows_of_mem_slope (hf s) (Nat.succ_ne_zero _) h)

theorem OnSide.cut_fast {t : C → ℝ} {u : ℝ} {f : Ser}
    (hf : OnSide .slow t u 1 f) : cut .fast t u 1 f = 0 := by
  simpa [hf.cut_eq] using cut_fast_add_slow t u 1 f

theorem OnSide.cut_slow {t : C → ℝ} {u : ℝ} {f : Ser}
    (hf : OnSide .fast t u 1 f) : cut .slow t u 1 f = 0 := by
  simpa [hf.cut_eq] using cut_fast_add_slow t u 1 f

variable (t : C → ℝ) (u : ℝ) (T : α → Matrix C C R)

/-- Actual fast factor (inverse of `fast`). -/
def fastFactor : Ser := expo T * slow t u T

/-- Actual slow factor (inverse of `slow`). -/
def slowFactor : Ser := fast t u T * expo T

theorem fast_mul_fastFactor : fast t u T * fastFactor t u T = 1 := by
  rw [fastFactor, ← mul_assoc, sandwich]

theorem fastFactor_mul_fast : fastFactor t u T * fast t u T = 1 :=
  leftRightInverse (fast_mul_fastFactor ..) (coeff_fast_empty ..)

theorem slowFactor_mul_slow : slowFactor t u T * slow t u T = 1 :=
  sandwich ..

theorem slow_mul_slowFactor : slow t u T * slowFactor t u T = 1 :=
  leftRightInverse (slowFactor_mul_slow ..) (by simp [slowFactor])

theorem factorization : expo T = fastFactor t u T * slowFactor t u T := by
  rw [slowFactor, ← mul_assoc, fastFactor_mul_fast, one_mul]

private theorem onSide_iterate (n : ℕ) :
    OnSide .fast t u 0 (iterate t u T n).1 ∧ OnSide .slow t u 0 (iterate t u T n).2 := by
  induction n with
  | zero =>
    rw [iterate]
    exact ⟨graded_one, graded_one⟩
  | succ n ih =>
    rw [iterate]
    exact ⟨(graded_one.sub (onSide_cut _ t u 0 _)).mul_left ih.1,
      ih.2.mul_left (graded_one.sub (onSide_cut _ t u 0 _))⟩

theorem onSide_fast : OnSide .fast t u 0 (fast t u T) :=
  fun s => (onSide_iterate t u T s.card).1 s

theorem onSide_slow : OnSide .slow t u 0 (slow t u T) :=
  fun s => (onSide_iterate t u T s.card).2 s

theorem onSide_fastFactor : OnSide .fast t u 0 (fastFactor t u T) :=
  (onSide_fast t u T).inverse (coeff_fast_empty ..) (fast_mul_fastFactor ..)

theorem onSide_slowFactor : OnSide .slow t u 0 (slowFactor t u T) :=
  (onSide_slow t u T).inverse (coeff_slow_empty ..) (slow_mul_slowFactor ..)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
