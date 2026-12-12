module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Cancellation

/-!
# Path credits for window coefficients

A path grading (`Pot`) on matrices induces a grading on series. If each color's matrix
has the appropriate grade, all factors and windows are graded. Windows further enjoy
a special credit gain: to get credit from one slot it is enough to use only the blocks
of displacement `≥ a` (or alternatively only those of displacement `< b`).

Suppose a color `low` splits into `lo + mid + hi` as in `WindowTest`: the middle piece
gives one credit; each side piece gives `m` credits after one of the above projections.
If at least `m` slots of a window coefficient are low, the coefficient has full (`m`)
credit. Indeed, expand those slots by multilinearity. If some side piece occurs we
get full credit by the special credit gain. Otherwise we get one credit per mid.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

variable (t : C → ℝ) (u a b : ℝ)

section

variable {T : α → Matrix C C R}

/-! ## Changing alphabet -/

section

variable {β : Type*} (hc : ∀ x y, Commute (T x) (T y)) (σ : β → α)

theorem pull_cut (side : Side) (n : ℕ) (f : Ser) :
    pull σ (cut side t u n f) = cut side t u n (pull σ f) := by
  ext; simp [coeff_cut, coeff_pull]

include hc

theorem pull_iterate (n : ℕ) :
    pull σ (iterate t u T n).1 = (iterate t u (T ∘ σ) n).1 ∧
    pull σ (iterate t u T n).2 = (iterate t u (T ∘ σ) n).2 := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate, pull_mul, pull_cut, pull_expo hc, ih]

theorem pull_fast : pull σ (fast t u T) = fast t u (T ∘ σ) := by
  ext s : 1
  simp [coeff_pull, fast, ← (pull_iterate t u hc σ s.card).1]

theorem pull_slow : pull σ (slow t u T) = slow t u (T ∘ σ) := by
  ext s : 1
  simp [coeff_pull, slow, ← (pull_iterate t u hc σ s.card).2]

theorem pull_window : pull σ (window t a b T) = window t a b (T ∘ σ) := by
  simp [window, pull_mul, pull_fast t a hc, pull_slow t b hc, pull_expo hc]

end

/-! ## Path credits -/

/-- The grading from a `Pot`, reindexed. -/
def pathGrade (p : Pot C R) (d : ℕ × ℕ) : AddSubgroup Mat := p.grade d.1 d.2

instance (p : Pot C R) : SetLike.GradedMonoid (pathGrade p) where
  one_mem := p.one_mem
  mul_mem := fun _ _ => p.mul_mem

/-- Series graded according to the score `c` for the slots
(and number of slots for the degree). -/
abbrev Scored (p : Pot C R) (c : Multiset α →+ ℕ) (d : ℕ × ℕ) (f : Ser) : Prop :=
  Graded (pathGrade p) (Multiset.cardHom.prod c) d f

variable {p : Pot C R} {c : Multiset α →+ ℕ}

theorem scored_expo (h : ∀ x, T x ∈ p.grade 1 (c {x})) : Scored p c 0 (expo T) := by
  apply graded_expo
  intro x
  change T x ∈ p.grade (Multiset.card {x}) _
  rw [Multiset.card_singleton]
  exact h x

theorem scored_cut {f : Ser} {d : ℕ × ℕ} {side : Side} {t : C → ℝ} {u : ℝ} {n : ℕ}
    (hf : Scored p c d f) : Scored p c d (cut side t u n f) :=
  fun s => p.mask_mem _ (hf s)

variable (he : Scored p c 0 (expo T))
include he

private theorem scored_iterate (n : ℕ) :
    Scored p c 0 (iterate t u T n).1 ∧ Scored p c 0 (iterate t u T n).2 := by
  induction n with
  | zero =>
    rw [iterate]
    exact ⟨graded_one, graded_one⟩
  | succ n ih =>
    rw [iterate]
    have h := ((ih.1.mul_left he).mul_left ih.2).sub graded_one
    exact ⟨(graded_one.sub (scored_cut h)).mul_left ih.1,
      ih.2.mul_left (graded_one.sub (scored_cut h))⟩

theorem scored_fast : Scored p c 0 (fast t u T) :=
  fun s => (scored_iterate t u he s.card).1 s

theorem scored_slow : Scored p c 0 (slow t u T) :=
  fun s => (scored_iterate t u he s.card).2 s

theorem scored_fastFactor : Scored p c 0 (fastFactor t u T) :=
  he.mul_left (scored_slow t u he)

theorem scored_slowFactor : Scored p c 0 (slowFactor t u T) :=
  (scored_fast t u he).mul_left he

theorem scored_window : Scored p c 0 (window t a b T) :=
  (scored_slowFactor t a he).mul_left (scored_slow t b he)

variable {a b} (hc : ∀ x y, Commute (T x) (T y)) (hab : a ≤ b) {m : ℕ}
include hc hab

/-- Credit gain for one slot, using either of the two masks. -/
theorem scored_slot {x : α}
    (h : mask (fun i j => a ≤ t i - t j) (T x) ∈ p.grade 1 m ∨
         mask (fun i j => t i - t j < b) (T x) ∈ p.grade 1 m) :
    Scored p c (1, m) (D x (window t a b T)) := by
  have hw := scored_window t a b he
  rcases h with h | h
  · rw [D_window_fast t a b hc]
    have hX {u : ℝ} (hu : a ≤ u) : Scored p c (1, m) (X t u T (T x)) := by
      rw [← X_mask t T hu, X_apply]
      exact scored_cut (((scored_slowFactor t u he).mul_left (graded_const h)).mul_right
        (scored_slow t u he))
    exact (hw.mul_left (hX hab)).sub ((hX le_rfl).mul_right hw)
  · rw [D_window_slow t a b hc]
    have hY {u : ℝ} (hu : u ≤ b) : Scored p c (1, m) (Y t u T (T x)) := by
      rw [← Y_mask t T hu, Y_apply]
      exact scored_cut (((scored_fast t u he).mul_left (graded_const h)).mul_right
        (scored_fastFactor t u he))
    exact ((hY hab).mul_right hw).sub (hw.mul_left (hY le_rfl))

private theorem full_credit_aux {low lo mid hi : α}
    (split : T lo + T mid + T hi = T low)
    (hlo : mask (fun i j => a ≤ t i - t j) (T lo) ∈ p.grade 1 m)
    (hmid : c {mid} = 1)
    (hhi : mask (fun i j => t i - t j < b) (T hi) ∈ p.grade 1 m)
    (n : ℕ) (s : Multiset α) (hs : m ≤ n + c s) :
    coeff (Multiset.replicate n low + s) (window t a b T) ∈ p.grade (n + s.card) m := by
  induction n generalizing s with
  | zero =>
    rw [zero_add] at hs
    rw [Multiset.replicate_zero, zero_add, zero_add]
    exact p.mono le_rfl hs (scored_window t a b he s)
  | succ n ih =>
    obtain ⟨_, h⟩ := window_multilinear t a b hc (Multiset.replicate n low + s)
    rw [Multiset.replicate_succ, Multiset.cons_add, h, ← split, map_add, map_add, ← h, ← h, ← h]
    have side {x : α} (hx : Scored p c (1, m) (D x (window t a b T))) :
        coeff (x ::ₘ (Multiset.replicate n low + s)) (window t a b T) ∈
        p.grade (n + 1 + s.card) m :=
      p.mono (show (Multiset.replicate n low + s).card + 1 ≤ _ by
        rw [Multiset.card_add, Multiset.card_replicate, Nat.add_right_comm])
        (Nat.le_add_left _ _) (hx _)
    refine add_mem (add_mem (side (scored_slot t he hc hab (.inl hlo))) ?_)
      (side (scored_slot t he hc hab (.inr hhi)))
    rw [← Multiset.add_cons, Nat.add_right_comm, Nat.add_assoc, ← Multiset.card_cons mid]
    apply ih
    rwa [← Multiset.singleton_add, map_add, hmid, ← Nat.add_assoc]

end

/-! ## Application in a window test -/

/-- Expanded alphabet, to allow the three extra pieces. -/
private structure Color (p : Pot C R) (pool : Set Mat) where
  val : Mat
  score : ℕ
  mem : val ∈ p.grade 1 score
  pool_mem : val ∈ pool

variable {t a b} {p : Pot C R} {B m : ℕ} {T : Letter B → Matrix C C R}
variable (test : WindowTest t a b m T p)

/-- A window coefficient gets full credit if there are at least `m` low slots for the
chosen chunk. -/
theorem full_credit (hab : a ≤ b)
    {s : Multiset (Letter B)} (hs : m ≤ s.count (.low test.chunk)) :
    coeff s (window t a b T) ∈ p.grade s.card m := by
  -- Change alphabet.
  let σ (x : Letter B) : Color p test.pool := ⟨T x, 0, test.letter_mem x, test.letter_pool x⟩
  have hc (x y : Color p test.pool) : Commute x.val y.val := test.commute x.pool_mem y.pool_mem
  let c : Multiset (Color p test.pool) →+ ℕ :=
    Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom Color.score)
  have hscore x : c {x} = x.score := by simp [c]
  have he : Scored p c 0 (expo Color.val) :=
    scored_expo (fun x => by rw [hscore]; exact x.mem)
  change coeff s (window t a b (Color.val ∘ σ)) ∈ _
  obtain ⟨r, rfl⟩ := exists_add_of_le (Multiset.le_count_iff_replicate_le.mp hs)
  rw [← pull_window t a b hc, coeff_pull, Multiset.map_add,
      Multiset.map_replicate, Multiset.card_add, Multiset.card_replicate,
      ← Multiset.card_map σ r]
  exact full_credit_aux t he hc hab
    (lo := ⟨_, _, test.lo_mem, test.lo_pool⟩)
    (mid := ⟨_, _, test.mid_mem, test.mid_pool⟩)
    (hi := ⟨_, _, test.hi_mem, test.hi_pool⟩)
    test.split test.lo_mask_mem (hscore _) test.hi_mask_mem m _ (Nat.le_add_right ..)

include test in
theorem test_scored : Scored p 0 0 (expo T) :=
  scored_expo test.letter_mem

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
