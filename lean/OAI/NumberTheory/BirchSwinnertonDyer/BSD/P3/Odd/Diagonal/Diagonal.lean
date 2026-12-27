module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Diagonal

/-- Color in one scale. -/
def tag (u x : ℝ) : Fin 512 :=
  ⟨(⌊2 * x / u⌋ % 512).toNat, by omega⟩

lemma clash {u x y : ℝ} (hu : 0 < u) (hxy : u/2 ≤ y - x)
    (hyx : y - x ≤ 132 * u) : tag u x ≠ tag u y := by
  have h₁ : ⌊2 * x / u⌋ + 1 ≤ ⌊2 * y / u⌋ := by
    rw [← Int.floor_add_one]
    exact Int.floor_mono (by rw [div_add_one hu.ne', div_le_div_iff_of_pos_right hu]; linarith)
  have h₂ : ⌊2 * y / u⌋ ≤ ⌊2 * x / u⌋ + 264 := by
    rw [← Int.floor_add_intCast]
    push_cast
    exact Int.floor_mono (by field_simp; linarith)
  intro eq
  simp [tag] at eq
  omega

variable {R ι : Type*} [Ring R] [Fintype ι]

def group {C : Type*} [DecidableEq C] (p : ι → R) (c : ι → C) (x : C) :=
  ∑ i ∈ Finset.univ with c i = x, p i

variable (p : ι → R) (total : ∑ i, p i = 1)
  (orth : ∀ i j, i ≠ j → p i * p j = 0)

include total orth

lemma diagonal_group {C : Type*} [DecidableEq C] [Fintype C] (c : ι → C)
    (M : R) (d : ℕ)
    (h : ∀ i j, c i = c j → p i * (M - d) * p j = 0) :
    ∑ x, group p c x * M * group p c x = d := by
  have diag (i : ι) : p i * p i = p i := by
    conv_rhs => rw [← mul_one (p i), ← total, Finset.mul_sum]
    exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne => orth i j ne.symm)).symm
  have hij (i j : ι) (e : c i = c j) : p i * M * p j = d * (p i * p j) := by
    simpa [mul_sub, sub_mul, sub_eq_zero, (d.cast_commute (p i)).eq.symm, ← mul_assoc]
      using h i j e
  rw [show (d:R) = ∑ i, (d:R) * p i by rw [← Finset.mul_sum,total,mul_one],
    ← Finset.sum_fiberwise _ c]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [group, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hx := (Finset.mem_filter.mp hi).2
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [hij i i rfl, diag]
  · intro j hj ne
    rw [hij i j (hx.trans (Finset.mem_filter.mp hj).2.symm), orth _ _ ne.symm, mul_zero]

omit orth in
/-- Nonvanishing path through two factors. -/
lemma path (f g : R) (h : f * g ≠ 0) : ∃ i, f * p i ≠ 0 ∧ p i * g ≠ 0 := by
  by_contra! e
  apply h
  rw [← mul_one f, ← total, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases t : f * p i = 0
  · rw [t, zero_mul]
  · rw [mul_assoc, e i t, mul_zero]

variable (x : ι → ℝ) (u : ℕ → ℝ) (M : ℕ → R) (d : ℕ → ℕ)

def tags (n : ℕ) (i : ι) : Fin n → Fin 512 := fun k => tag (u k) (x i)

def mask (n : ℕ) := group p (tags x u n)

/-- Diagonal cancellation. On step k we multiply by a matrix differing from a
scalar only for shifts in [u_k/2,33u_k] (coordinate difference, measured via x). -/
lemma diagonal (n : ℕ)
    (init : M 0 = d 0)
    (step : ∀ k < n, ∃ (m : R) (w : ℕ), M (k+1) = m * M k ∧ d (k+1) = w * d k ∧
      ∀ i j, p j * (m - w) * p i ≠ 0 → u k / 2 ≤ x j - x i ∧ x j - x i ≤ 33 * u k)
    (hu : ∀ k < n, 0 < u k)
    (sparse : ∀ s ⊆ Finset.range n, s.Nonempty → ∃ k ∈ s, ∑ i ∈ s, u i ≤ 4 * u k) :
    ∑ c, mask p x u n c * M n * mask p x u n c = d n := by
  suffices h : ∀ k ≤ n, ∀ i j, p j * (M k - d k) * p i ≠ 0 →
      ∃ s ⊆ Finset.range k, s.Nonempty ∧
        (∑ l ∈ s, u l) / 2 ≤ x j - x i ∧ x j - x i ≤ 33 * ∑ l ∈ s, u l by
    apply diagonal_group p total orth
    intro j i eq
    by_contra ne
    obtain ⟨s, hs, sn, lo, hi⟩ := h n le_rfl i j ne
    obtain ⟨k,hk,h⟩ := sparse s hs sn
    have kn := Finset.mem_range.mp (hs hk)
    have kl := Finset.single_le_sum (f := u)
      (fun _ e => (hu _ (Finset.mem_range.mp (hs e))).le) hk
    exact clash (hu _ kn) (x:=x i) (y:=x j) (by linarith) (by linarith) (congrFun eq.symm ⟨k,kn⟩)
  intro k
  induction k with
  | zero => simp [init]
  | succ k ih =>
    intro kn i j ne
    obtain ⟨m,w,mul,wt,shift⟩ := step k kn
    have ss := Finset.range_mono (Nat.le_succ k)
    specialize ih (by omega)
    by_cases tail : p j * (M k - d k) * p i ≠ 0
    · obtain ⟨s,hs,h⟩ := ih _ _ tail
      exact ⟨s, hs.trans ss, h⟩
    push Not at tail
    have diff : M (k+1) - d (k+1) = w * (M k - d k) + (m - w) * M k := by
      rw [mul,wt,Nat.cast_mul,mul_sub,sub_mul]; abel
    rw [diff, mul_add, add_mul, ← mul_assoc, ← (w.cast_commute (p j)).eq,
      mul_assoc (w:R) (p j), mul_assoc (w:R), tail, mul_zero, zero_add,
      ← mul_assoc, mul_assoc] at ne
    obtain ⟨l, ne₁, ne₂⟩ := path p total _ _ ne
    have ⟨lo,hi⟩ := shift l j ne₁
    by_cases eq : l = i
    · subst l
      exact ⟨{k}, by simp, by simp, by simpa using lo, by simpa using hi⟩
    · have nz : p l * (M k - d k) * p i ≠ 0 := by
        rw [mul_sub, sub_mul, ← ((d k).cast_commute (p l)).eq, mul_assoc ((d k:R)),
          orth l i eq, mul_zero, sub_zero, mul_assoc]
        exact ne₂
      obtain ⟨s,hs,_,lo',hi'⟩ := ih i l nz
      have hk : k ∉ s := fun e => lt_irrefl k (Finset.mem_range.mp (hs e))
      exact ⟨insert k s, Finset.insert_subset (by simp) (hs.trans ss), by simp,
        by rw [Finset.sum_insert hk]; linarith,
        by rw [Finset.sum_insert hk]; linarith⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Diagonal
