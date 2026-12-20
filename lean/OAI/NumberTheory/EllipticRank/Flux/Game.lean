module
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux.Game

open Classical Finset
variable {X : Type}

/-- Round weights totalling an integer with unit error per atom. -/
private lemma round_counts (s : Finset X) (w : X → ℝ) (n : ℕ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = n) :
    ∃ c : X → ℕ, (∑ x ∈ s, c x) = n ∧ ∀ x ∈ s, |(c x : ℝ) - w x| ≤ 1 := by
  let N := ∑ x ∈ s, ⌊w x⌋₊
  have lo : N ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [← hs]
    simp only [N, Nat.cast_sum]
    exact Finset.sum_le_sum fun x hx => Nat.floor_le (hw x hx)
  have hi : n ≤ N + s.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [← hs]
    simpa [N, Finset.sum_add_distrib] using
      Finset.sum_le_sum fun x (_ : x ∈ s) => (Nat.lt_floor_add_one (w x)).le
  obtain ⟨t, -, ht, hc⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset s)
    (by simp : (∅ : Finset X).card ≤ n - N) (by omega)
  refine ⟨fun x => ⌊w x⌋₊ + if x ∈ t then 1 else 0, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    rw [show s.filter (· ∈ t) = t by ext; simp +contextual [ht]]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hc]
    exact Nat.add_sub_of_le lo
  · intro x hx
    rw [abs_le]
    dsimp only
    split <;> push_cast <;> constructor <;>
      linarith [Nat.lt_floor_add_one (w x), Nat.floor_le (hw x hx)]

/-- Vector of counts ≤ M; used to encode histograms. -/
abbrev Card (X : Type) (M : ℕ) := X → Fin (M+1)

variable {M : ℕ} [Fintype X]

/-- Finite histogram reads. -/
def Reads (deck : Card X M → Fin M → X) : Prop :=
  ∀ c, (∑ x, (c x : Fin _).val) = M → ∀ f : X → ℝ,
    (∑ i, f (deck c i)) = ∑ x, (c x).val * f x

theorem reads [Nonempty X] : ∃ deck : Card X M → Fin M → X, Reads deck := by
  have h (c : Card X M) :
      ∃ word : Fin M → X, (∑ x, (c x).val) = M → ∀ f : X → ℝ,
        (∑ i, f (word i)) = ∑ x, (c x).val * f x := by
    by_cases s : (∑ x, (c x).val) = M
    · let e : Fin M ≃ (Σ x, Fin (c x).val) :=
        Fintype.equivOfCardEq (by simp [Fintype.card_sigma,s])
      exact ⟨fun i => (e i).1,fun _ f => by rw [e.sum_comp (fun p => f p.1), Fintype.sum_sigma]; simp⟩
    · exact ⟨fun _ => Classical.ofNonempty,fun h => (s h).elim⟩
  choose deck k using h
  exact ⟨deck,k⟩

variable {deck : Card X M → Fin M → X} (d : Reads deck)
variable (u : Card X M → X → ℝ) {R : ℝ}
variable (bd : ∀ c x, |u c x| ≤ R)
variable (drop : ∀ c, ∑ i, u c (deck c i) ≤ -(Fintype.card X * R))
variable (pos : 0 < M)
include bd drop d pos

/-- Given enough drop on own deck to absorb rounding,
  can respond even to nonnegative real weights with nonpositive weighted payoff. -/
theorem pick (w : X → ℝ) (nw : ∀ x, 0 ≤ w x) :
    ∃ c, ∑ x, w x * u c x ≤ 0 := by
  rcases (sum_nonneg (s := univ) (fun x _ => nw x)).eq_or_lt with h|h
  · refine ⟨fun _ => 0, ?_⟩
    have e := (sum_eq_zero_iff_of_nonneg (fun x _ => nw x)).mp h.symm
    simp [e]
  let m : ℝ := M / ∑ x, w x
  have t : 0 < m := div_pos (by positivity) h
  obtain ⟨a,s,g⟩ := round_counts univ (fun x => m * w x) M
    (fun x _ => mul_nonneg t.le (nw x)) (by rw [← mul_sum]; exact div_mul_cancel₀ _ h.ne')
  let c : Card X M := fun x => ⟨a x, Nat.lt_succ_of_le (s ▸ single_le_sum
    (fun y _ => Nat.zero_le (a y)) (mem_univ x))⟩
  refine ⟨c,nonpos_of_mul_nonpos_right ?_ t⟩
  calc
    _ = ∑ x, m * (w x * u c x) := mul_sum ..
    _ ≤ ∑ x, ((c x).val * u c x + R) := by
      refine sum_le_sum fun x hx => ?_
      rw [← sub_le_iff_le_add', ← mul_assoc, ← sub_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_sub_comm]
      exact (mul_le_mul_of_nonneg_right (g _ hx) (abs_nonneg _)).trans
        ((one_mul _).le.trans (bd _ _))
    _ ≤ _ := by
      rw [sum_add_distrib, ← d c s, sum_const, card_univ,nsmul_eq_mul, ← le_neg_iff_add_nonpos_right]
      exact drop c

omit bd drop d pos in
private theorem phase {x y R : ℝ} (h : |y| ≤ R) :
    (max (y+x) 0)^2 ≤ (max x 0)^2 + 2*(max x 0 * y) + R^2 := by
  calc
    _ ≤ (max (y + max x 0) 0)^2 := by
      apply pow_le_pow_left₀ (le_max_right ..)
      exact max_le_max (by linarith only [le_max_left x 0]) le_rfl
    _ ≤ (y + max x 0)^2 := by
      rcases max_choice (y + max x 0) 0 with e|e
      · rw [e]
      · rw [e]; simpa using sq_nonneg _
    _ ≤ _ := by
      linarith only [sq_le_sq.mpr (h.trans (le_abs_self _))]

/-- Use positive parts of cumulative pay as weights to make the cross term nonpositive. -/
theorem play (K : ℕ) :
    ∃ c : Fin K → Card X M, ∑ x, (max (∑ i, u (c i) x) 0)^2 ≤ K * (Fintype.card X * R^2) := by
  induction K with
  | zero => exact ⟨Fin.elim0,by simp⟩
  | succ K ih =>
    obtain ⟨c,e⟩ := ih
    let w x := max (∑ i, u (c i) x) 0
    obtain ⟨a,g⟩ := pick d u bd drop pos w (fun _ => le_max_right ..)
    refine ⟨Fin.cons a c, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    apply le_trans (sum_le_sum (fun x _ => phase (bd a x)))
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one]
    unfold w at g
    linarith only [e,g]

omit bd drop d pos [Fintype X] in
/-- Universal deck of histograms. -/
theorem strategy [Finite X] [Nonempty X] (pos : 0 < M) :
    ∃ deck : Card X M → Fin M → X,
      ∀ (u : Card X M → X → ℝ) (R : ℝ) (K : ℕ),
      (∀ c x, |u c x| ≤ R) →
      (∀ c, ∑ᶠ i, u c (deck c i) ≤ -(Nat.card X * R)) →
      ∃ c : Fin K → Card X M, ∀ x, (max (∑ᶠ i, u (c i) x) 0)^2 ≤
        K * (Nat.card X * R^2) := by
  let := Fintype.ofFinite X
  simp only [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
  obtain ⟨deck,d⟩ := reads (X := X) (M := M)
  refine ⟨deck,fun u R K bd drop => ?_⟩
  obtain ⟨c,e⟩ := play d u bd drop pos K
  refine ⟨c,fun x => le_trans ?_ e⟩
  exact single_le_sum (fun y _ => sq_nonneg (max (∑ i, u (c i) y) 0)) (mem_univ x)
