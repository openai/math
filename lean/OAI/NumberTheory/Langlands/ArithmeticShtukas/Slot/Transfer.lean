module

public import OAI.NumberTheory.Langlands.RankedGrade
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Transferring a section code

Finite quantitative algebra for building a rectangular approximation on a
central grade from simultaneous rectangular approximations at far slots,
for P5 slot interpolation.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slot

open Finset

variable {L : Type*} [Lattice L] [Ranked L]

/-- Simultaneous grading contracts total error. We take the filtration
descending, matching the denominator chain of the slots we use. -/
theorem gap_grades {k : ℕ → L} (hk : Antitone k) (x y : L) (n : ℕ) :
    ∑ i ∈ range n, gap (grCut (k (i+1)) (k i) x) (grCut (k (i+1)) (k i) y)
      ≤ gap x y := by
  refine le_trans (b := gap (grCut (k n) (k 0) x) (grCut (k n) (k 0) y)) ?_ ?_
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, add_comm]
      exact (add_le_add le_rfl ih).trans
        (gap_grCut_add (hk (Nat.le_succ n)) (hk (Nat.zero_le n)) x y)
  · simpa using gap_grCut_le (k n) (k 0) (k n) (k 0) x y

variable [OrderTop L]

theorem gap_finset_inf {ι : Type*} (x : L) (s : Finset ι) (p : ι → L) :
    gap x (s.inf p) ≤ ∑ i ∈ s, gap x (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [inf_insert, sum_insert hi]
    apply le_trans _ (add_le_add le_rfl ih)
    have h := gap_sup_add_gap_inf x x (p i) (s.inf p)
    rw [inf_idem] at h
    exact (le_add_of_nonneg_left (gap_nonneg ..)).trans h

theorem rdist_finset_inf {ι : Type*} (s : Finset ι) (p q : ι → L) :
    rdist (s.inf p) (s.inf q) ≤ ∑ i ∈ s, rdist (p i) (q i) := by
  rw [rdist]
  simp_rw [rdist, sum_add_distrib]
  refine add_le_add ((gap_finset_inf ..).trans (sum_le_sum ?_))
    ((gap_finset_inf ..).trans (sum_le_sum ?_))
  all_goals
    intro i hi
    exact gap_mono_left (inf_le hi) _

omit [OrderTop L] in
theorem rdist_rank_eq (x y : L) :
    rdist x y = gap x y + gap x y + rk y - rk x := by
  rw [rdist, gap, gap, inf_comm]
  linarith

theorem rdist_grades {k : ℕ → L} (hk : Antitone k) (k0 : k 0 = ⊤)
    (n : ℕ) (x : L) (g : ℕ → L) :
    ∑ i ∈ range n, rdist (grCut (k (i+1)) (k i) x) (g i) ≤
      2 * ∑ i ∈ range n, gap (grCut (k (i+1)) (k i) x) (g i)
        + ∑ i ∈ range n, (rk (g i) - rk (k (i+1)))
        - rk x + rk (k n) := by
  have telesc : ∑ i ∈ range n, (rk (grCut (k (i+1)) (k i) x) - rk (k (i+1))) =
      rk x - rk (x ⊓ k n) := by
    simpa only [← rk_grCut_sub (hk (Nat.le_succ _)), k0, inf_top_eq] using
      sum_range_sub' (fun i => rk (x ⊓ k i)) n
  simp only [rdist_rank_eq, sum_add_distrib, sum_sub_distrib]
  rw [sum_sub_distrib] at telesc
  linarith only [telesc, rk_mono (show x ⊓ k n ≤ k n from inf_le_right)]

/-- Replacing the code before grading. -/
theorem rdist_grades_alt {k : ℕ → L} (hk : Antitone k) (k0 : k 0 = ⊤)
    (n : ℕ) (y x : L) (g : ℕ → L) :
    ∑ i ∈ range n, rdist (grCut (k (i+1)) (k i) y) (g i) ≤
      rdist y x +
      (2 * ∑ i ∈ range n, gap (grCut (k (i+1)) (k i) x) (g i)
        + ∑ i ∈ range n, (rk (g i) - rk (k (i+1)))
        - rk x + rk (k n)) := by
  apply le_trans _ (add_le_add le_rfl (rdist_grades hk k0 n x g))
  apply (sum_le_sum fun i _ =>
    rdist_triangle _ (grCut (k (i+1)) (k i) x) (g i)).trans
  rw [sum_add_distrib]
  refine add_le_add ?_ le_rfl
  unfold rdist
  rw [sum_add_distrib]
  exact add_le_add (gap_grades hk y x n) (gap_grades hk x y n)

theorem rdist_of_far {ι : Type*} (s : Finset ι) (p q : ι → L) (x : L) :
    rdist (s.inf q) x ≤
      ∑ i ∈ s, rdist (q i) (p i) +
        (2 * ∑ i ∈ s, gap x (p i) + rk (s.inf p) - rk x) := by
  refine (rdist_triangle _ (s.inf p) _).trans (add_le_add (rdist_finset_inf ..) ?_)
  rw [rdist_comm, rdist_rank_eq]
  linarith only [gap_finset_inf x s p]

/-- Decode a good approximation on some central grade from approximations
at far slots.

`u` = section code.
`p i` = far constraint: pullback of desired far grade cutoff at slot i.
`q i` = analogous pullback from approximation.
`g i` = desired grade at central slot increment i.
`k i` = denominators along central slots.

`δ` charges the code inaccuracies per slot; `σ` charges the error in far
approximations themselves. `balance` says the code has roughly full
expected rank, as compared to the rank of all far constraints and the
expected total grading rank at center (including the uncovered residual,
`k n`).
-/
theorem decode {n : ℕ} (hn : 0 < n) {k : ℕ → L} (hk : Antitone k) (k0 : k 0 = ⊤)
    {u : L} {p q g : ℕ → L} {δ σ : ℝ}
    (far : ∀ i < n, gap u (p i) ≤ δ)
    (near : ∀ i < n, gap (grCut (k (i+1)) (k i) u) (g i) ≤ δ)
    (approx : ∀ i < n, rdist (q i) (p i) ≤ σ)
    (balance : rk ((range n).inf p)
      + ∑ i ∈ range n, (rk (g i) - rk (k (i+1)))
      + rk (k n) ≤ 2 * rk u + n * δ) :
    ∃ i < n, rdist (grCut (k (i+1)) (k i) ((range n).inf q)) (g i) ≤ σ + 5 * δ := by
  have aux {f : ℕ → ℝ} {ε : ℝ} (h : ∀ i < n, f i ≤ ε) :
      ∑ i ∈ range n, f i ≤ n * ε := by
    simpa using sum_le_sum (s := range n) fun i hi => h i (mem_range.mp hi)
  by_contra! hall
  have h := sum_lt_sum_of_nonempty
    (show (range n).Nonempty from ⟨0, mem_range.mpr hn⟩)
    (fun i hi => hall i (mem_range.mp hi))
  rw [sum_const, card_range, nsmul_eq_mul] at h
  linarith only [h, rdist_of_far (range n) p q u,
    rdist_grades_alt hk k0 n ((range n).inf q) u g, balance,
    aux far, aux near, aux approx]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slot
