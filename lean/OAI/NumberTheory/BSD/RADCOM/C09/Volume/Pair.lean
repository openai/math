module

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import OAI.NumberTheory.HeckeWeil.AR.Gap
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.LinearCombination

/-!
# Finite staircase/coupling inequalities
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


namespace Coupling

open Finset Filter
open scoped Topology

/-- Pairing of prefixes along a reverse diagonal. -/
def pair (d : ℕ) (a b : ℕ → ℝ) := ∑ i ∈ range d, a i * b (d-1-i)

section

variable (d : ℕ) (a b c : ℕ → ℝ)

lemma pair_comm : pair d a b = pair d b a := by
  unfold pair
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [show d-1-(d-1-i) = i by omega, mul_comm]

@[simp] lemma pair_zero_left : pair d 0 a = 0 := by simp [pair]

@[simp] lemma pair_zero_right : pair d a 0 = 0 := by rw [pair_comm, pair_zero_left]

@[simp] lemma pair_add_left : pair d (a+b) c = pair d a c + pair d b c := by
  simp [pair, add_mul, sum_add_distrib]

@[simp] lemma pair_sub_left : pair d (a-b) c = pair d a c - pair d b c := by
  simp [pair, sub_mul, sum_sub_distrib]

@[simp] lemma pair_sub_right : pair d a (b-c) = pair d a b - pair d a c := by
  simp [pair, mul_sub, sum_sub_distrib]

@[simp] lemma pair_smul_left (s : ℝ) : pair d (s • a) b = s * pair d a b := by
  simp [pair, mul_assoc, mul_sum]

@[simp] lemma pair_smul_right (s : ℝ) : pair d a (s • b) = s * pair d a b := by
  rw [pair_comm, pair_smul_left, pair_comm]

@[simp] lemma pair_zero : pair 0 a b = 0 := by simp [pair]

lemma pair_succ_left :
    pair (d+1) a b = pair d (fun i => a (i+1)) b + a 0 * b d := by
  unfold pair
  rw [sum_range_succ' _ d]
  rw [Nat.add_sub_cancel, Nat.sub_zero]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show d-(i+1) = d-1-i by omega]

lemma pair_const_left (s : ℝ) :
    pair d (fun _ => s) a = ∑ i ∈ range d, s * a i := by
  rw [pair_comm]
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable {a b c d}

lemma pair_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ pair d a b :=
  sum_nonneg fun _ _ => mul_nonneg (ha _) (hb _)

lemma pair_mono_left (h : a ≤ b) (hc : 0 ≤ c) : pair d a c ≤ pair d b c :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (h _) (hc _)

lemma pair_mono_right (ha : 0 ≤ a) (h : b ≤ c) : pair d a b ≤ pair d a c :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (ha _)

lemma pair_tendsto {α : Type*} {l : Filter α} {x y : α → ℕ → ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun i => pair d (x i) (y i)) l (𝓝 (pair d a b)) :=
  tendsto_finsetSum _ fun _ _ => (tendsto_pi_nhds.mp hx _).mul (tendsto_pi_nhds.mp hy _)

/-- Weighting the two directions of a coupling recursion.
`a,b` are ranks, `x,y` early losses. -/
lemma pair_bound {x y : ℕ → ℝ} {n m phi : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : a ≤ n • x) (hy : b ≤ m • y) (h : pair d x y ≤ phi)
    (hl : ((n-1)+m-1) * pair d (a-x) b ≤
      (n-1)*m*(phi - pair d x y))
    (hr : ((m-1)+n-1) * pair d (b-y) a ≤
      (m-1)*n*(phi - pair d y x)) :
    (n+m-1) * pair d a b ≤ n*m*phi := by
  by_cases hpos : 0 < n+m-2
  · have hcross : 0 ≤ pair d (n • x - a) (m • y - b) :=
      pair_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
    have hn' : 0 ≤ n := zero_le_one.trans hn
    have hm' : 0 ≤ m := zero_le_one.trans hm
    rw [pair_comm, pair_comm d y x] at hr
    simp only [pair_sub_left, pair_sub_right, pair_smul_left, pair_smul_right] at hcross hl hr
    apply le_of_mul_le_mul_left _ hpos
    linear_combination n * hl + m * hr + (n+m-2) * hcross
  · have hn' : n = 1 := by linarith
    have hm' : m = 1 := by linarith
    subst n; subst m
    rw [one_smul] at hx hy
    simpa using ((pair_mono_left (d := d) hx hb).trans (pair_mono_right (ha.trans hx) hy)).trans h

end

/-! ## Staircase rectangle inequality -/

open OAI.NumberTheory.HeckeWeil.AR
variable {L : Type*} [ValLat L]

lemma gap_chain (x : L) {a b : L} (h : a ≤ b) :
    gap x a = gap x b + gap (x ⊓ b) a := by
  rw [gap_eq, gap_eq, gap_eq, inf_assoc, inf_eq_right.mpr h]; ring

lemma gap_chain_le (x : L) {a b : L} {y : L} (h : a ≤ b) (hy : y ≤ x) (hb : y ≤ b) :
    gap x b + gap y a ≤ gap x a := by
  rw [gap_chain x h]
  exact add_le_add le_rfl (gap_mono_left (le_inf hy hb) _)

/-- Projecting mod `b` (containing the part in `a`) and continuing on `y`. -/
lemma gap_project {x a b y : L} (h : x ⊓ a ≤ b) (hy : y ≤ x) (hb : y ≤ b) :
    gap x b + gap y a ≤ gap x a := by
  calc
    _ ≤ gap x b + gap y (x ⊓ a) :=
      add_le_add le_rfl (gap_anti_right _ inf_le_right)
    _ ≤ gap x (x ⊓ a) := gap_chain_le x h hy hb
    _ = _ := gap_inf _ _

/-- Total joint image rank dominates the reverse pairing of image ranks.
No monotonicity required of input families.
-/
lemma staircase
    (A B : L) (l r : L → L)
    (hjoin : ∀ ⦃X S⦄, X ≤ A → S ≤ A → l (X ⊔ S) = l X ⊔ l S)
    (hrect : ∀ ⦃X Y S T⦄, X ≤ A → Y ≤ B → S ≤ A → T ≤ B →
      gap (l X ⊓ r Y) (l S ⊔ r T) = gap X S * gap Y T)
    (d : ℕ)
    (X Y W : ℕ → L)
    (hx : ∀ i, X i ≤ A) (hy : ∀ i, Y i ≤ B)
    (hw : ∀ i j, l (X i) ⊓ r (Y j) ≤ W (i+j))
    (S T : L) (hs : S ≤ A) (ht : T ≤ B) :
    pair d (fun i => gap (X i) S) (fun i => gap (Y i) T) ≤
      ∑ i ∈ range d, gap (W i) (l S ⊔ r T) := by
  induction d generalizing X W S with
  | zero => simp
  | succ d ih =>
    let S' := X 0 ⊔ S
    let b := fun i => gap (Y i) T
    let c := gap (X 0) S
    let Z := l S ⊔ r T
    let Z' := l S' ⊔ r T
    have hz : Z' = l (X 0) ⊔ Z := by unfold Z' Z S'; rw [hjoin (hx _) hs, sup_assoc]
    have point (i : ℕ) : gap (W i) Z' + c * b i ≤ gap (W i) Z := by
      unfold c b
      rw [← hrect (hx _) (hy _) hs ht]
      refine gap_chain_le _ (hz.symm ▸ le_sup_right) ?_ ?_
      · simpa using hw 0 i
      · rw [hz]; exact inf_le_left.trans le_sup_left
    let a := fun i => gap (X (i+1)) S'
    have low : pair d a b ≤ ∑ i ∈ range (d+1), gap (W i) Z' := by
      rw [sum_range_succ']
      refine le_trans ?_ (le_add_of_nonneg_right (gap_nonneg _ _))
      exact ih (fun i => X (i+1)) (fun i => W (i+1)) (fun i => hx _)
        (fun i j => by simpa [Nat.add_right_comm] using hw (i+1) j)
        S' (sup_le (hx _) hs)
    rw [pair_succ_left]
    calc
      _ ≤ pair d (a + fun _ => c) b + c * b d := by
        refine add_le_add (pair_mono_left (fun i => ?_) (fun _ => gap_nonneg _ _)) le_rfl
        have z := gap_triangle (X (i+1)) (X 0 ⊔ S) S
        rw [gap_sup] at z
        exact z
      _ = pair d a b + ∑ i ∈ range (d+1), c * b i := by
        rw [pair_add_left, pair_const_left, sum_range_succ, add_assoc]
      _ ≤ _ := by
        refine (add_le_add low le_rfl).trans ?_
        rw [← sum_add_distrib]
        exact sum_le_sum fun i _ => point i

end Coupling
end OAI.NumberTheory.BSD.RADCOM.C09
