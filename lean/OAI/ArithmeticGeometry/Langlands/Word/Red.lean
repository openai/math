module

public import OAI.ArithmeticGeometry.Langlands.Word.Defs
public import Mathlib.Data.Matrix.Mul

/-!
# Reduction from field coordinates to local words

`Red x w` means the scalar `x` in `K` reduces to `w : Word K n` (in particular, `x` is integral).
It is compatible with ring operations. Use similarly `RedVec` on vectors. Also provide the
function `red n x`, useful e.g. in definitions of readings of words.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Word

open NumberTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {m n : ℕ}

/-- Reduction from the field (returns zero on nonintegral inputs). -/
def red (n : ℕ) (x : K) : Word K n :=
  if h : ‖x‖ ≤ 1 then mk n ⟨x, h⟩ else 0

@[simp]
theorem red_val (x : integers K) : red n (x : K) = mk n x :=
  dite_eq_left (show ‖(x : K)‖ ≤ 1 from x.2)

/-- Reduction relation. -/
def Red (x : K) (w : Word K n) : Prop := ∃ z : integers K, (z : K) = x ∧ mk n z = w

theorem red_mk (x : integers K) : Red (x : K) (mk n x) := ⟨x, rfl, rfl⟩

theorem red_out (w : Word K n) : Red (out w : K) w := ⟨_, rfl, mk_out w⟩

theorem red_self {x : K} (hx : ‖x‖ ≤ 1) : Red x (red n x) := ⟨⟨x, hx⟩, rfl, by rw [red, dite_eq_left hx]⟩

namespace Red

variable {x y : K} {a b : Word K n}

theorem eq (h : Red x a) : red n x = a := by
  obtain ⟨z, rfl, rfl⟩ := h
  exact red_val z

theorem unique (h : Red x a) (h' : Red x b) : a = b :=
  h.eq.symm.trans h'.eq

theorem norm_le (h : Red x a) : ‖x‖ ≤ 1 := by
  obtain ⟨z, rfl, rfl⟩ := h
  exact z.2

theorem eq_iff (h : Red x a) (h' : Red y b) :
    a = b ↔ ‖x - y‖ ≤ (((resChar K).val : ℝ) ^ n)⁻¹ := by
  obtain ⟨_, rfl, rfl⟩ := h
  obtain ⟨_, rfl, rfl⟩ := h'
  exact mk_eq

theorem zero : Red (0 : K) (0 : Word K n) := ⟨0, rfl, map_zero _⟩

theorem one : Red (1 : K) (1 : Word K n) := ⟨1, rfl, map_one _⟩

theorem neg : Red x a → Red (-x) (-a) := by
  rintro ⟨z, rfl, rfl⟩
  exact ⟨-z, rfl, map_neg _ _⟩

theorem add : Red x a → Red y b → Red (x + y) (a + b) := by
  rintro ⟨z, rfl, rfl⟩ ⟨w, rfl, rfl⟩
  exact ⟨z + w, rfl, map_add _ _ _⟩

theorem sub : Red x a → Red y b → Red (x - y) (a - b) := by
  rintro ⟨z, rfl, rfl⟩ ⟨w, rfl, rfl⟩
  exact ⟨z - w, rfl, map_sub _ _ _⟩

theorem mul : Red x a → Red y b → Red (x * y) (a * b) := by
  rintro ⟨z, rfl, rfl⟩ ⟨w, rfl, rfl⟩
  exact ⟨z * w, rfl, map_mul _ _ _⟩

theorem pow (h : Red x a) (k : ℕ) : Red (x ^ k) (a ^ k) := by
  obtain ⟨z, rfl, rfl⟩ := h
  exact ⟨z ^ k, rfl, map_pow _ _ _⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → K} {g : ι → Word K n}
    (h : ∀ i ∈ s, Red (f i) (g i)) :
    Red (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (K := K) (n := n))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

theorem reduce (h : Red x a) (hm : m ≤ n) : Red x (reduce hm a) := by
  obtain ⟨z, rfl, rfl⟩ := h
  rw [reduce_mk]
  exact red_mk z

end Red

@[simp] theorem red_zero : red n (0 : K) = 0 := Red.zero.eq

@[simp] theorem red_one : red n (1 : K) = 1 := Red.one.eq

@[simp]
theorem reduce_red (h : m ≤ n) (x : K) : reduce h (red n x) = red m x := by
  unfold red
  split
  · exact reduce_mk ..
  · exact map_zero _

theorem red_eq {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    red n x = red n y ↔ ‖x - y‖ ≤ (((resChar K).val : ℝ) ^ n)⁻¹ :=
  (red_self hx).eq_iff (red_self hy)

theorem red_add {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    red n (x + y) = red n x + red n y :=
  ((red_self hx).add (red_self hy)).eq

theorem red_sub {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    red n (x - y) = red n x - red n y :=
  ((red_self hx).sub (red_self hy)).eq

theorem red_mul {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    red n (x * y) = red n x * red n y :=
  ((red_self hx).mul (red_self hy)).eq

variable {ι : Type*}

/-- Vector reduction relation, pointwise. -/
def RedVec (x : ι → K) (w : ι → Word K n) : Prop := ∀ i, Red (x i) (w i)

/-- Reduce vector entries (returns zero at nonintegral entries). -/
def redVec (n : ℕ) (x : ι → K) : ι → Word K n := fun i ↦ red n (x i)

theorem redVec_apply (x : ι → K) (i : ι) : redVec n x i = red n (x i) := rfl

theorem redVec_self [Fintype ι] {x : ι → K} (hx : ‖x‖ ≤ 1) : RedVec x (redVec n x) :=
  fun i ↦ red_self ((norm_le_pi_norm x i).trans hx)

theorem exists_redVec (w : ι → Word K n) : ∃ x, RedVec x w := ⟨_, fun i ↦ red_out (w i)⟩

namespace RedVec

variable {x y : ι → K} {a b : ι → Word K n}

theorem eq (h : RedVec x a) : redVec n x = a := funext fun i ↦ (h i).eq

theorem unique (h : RedVec x a) (h' : RedVec x b) : a = b := h.eq.symm.trans h'.eq

theorem norm_le [Fintype ι] (h : RedVec x a) : ‖x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ (h i).norm_le

theorem eq_iff [Fintype ι] (h : RedVec x a) (h' : RedVec y b) :
    a = b ↔ ‖x - y‖ ≤ (((resChar K).val : ℝ) ^ n)⁻¹ := by
  rw [funext_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  exact forall_congr' fun i ↦ (h i).eq_iff (h' i)

theorem zero : RedVec (0 : ι → K) (0 : ι → Word K n) := fun _ ↦ .zero

theorem neg (h : RedVec x a) : RedVec (-x) (-a) := fun i ↦ (h i).neg

theorem add (h : RedVec x a) (h' : RedVec y b) : RedVec (x + y) (a + b) :=
  fun i ↦ (h i).add (h' i)

theorem sub (h : RedVec x a) (h' : RedVec y b) : RedVec (x - y) (a - b) :=
  fun i ↦ (h i).sub (h' i)

theorem smul {c : K} {d : Word K n} (h : RedVec x a) (h' : Red c d) :
    RedVec (c • x) (d • a) := fun i ↦ h'.mul (h i)

theorem dot [Fintype ι] (h : RedVec x a) (h' : RedVec y b) :
    Red (x ⬝ᵥ y) (a ⬝ᵥ b) :=
  .sum fun i _ ↦ (h i).mul (h' i)

end RedVec

end OAI.ArithmeticGeometry.Langlands.Word
