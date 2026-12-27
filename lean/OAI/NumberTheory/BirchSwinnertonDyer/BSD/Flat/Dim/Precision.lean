module
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
## Precision calculus

For the tensor identities of dimension induction we use rational numbers as our
scalar type throughout (including integers and signs). `High k` means divisibility
by `2^k` (for negative powers: denominator bound). `Through k` controls error through
both low/high digits. All precision thresholds in these predicates are integers.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

def IntVal (x : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = x
def Dig (x : ℚ) : Prop := x = 0 ∨ x = 1 ∨ x = -1
def High (k : ℤ) (x : ℚ) : Prop := ∃ z : ℤ, (2 : ℚ)^k * (z : ℚ) = x
def PowBd (k : ℤ) (x : ℚ) : Prop := |x| ≤ (2 : ℚ)^k
def Through (k : ℤ) (x y : ℚ) : Prop := ∃ z : ℚ, High k z ∧ PowBd (-k) (x - y - z)

variable {ι : Type*} {k l j : ℤ} {x y z : ℚ}

namespace High

@[simp] theorem zero : High k 0 := ⟨0, by simp⟩

@[simp] theorem high_zero : High 0 x ↔ IntVal x := by simp [High, IntVal]

theorem mono (h : High k x) (hle : l ≤ k) : High l x := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨n : ℕ, hn⟩ : ∃ n : ℕ, l + n = k := ⟨(k - l).toNat, by omega⟩
  exact ⟨2^n * z, by rw [← hn, zpow_add₀ (by decide), mul_assoc]; simp⟩

theorem two_zpow : High k ((2:ℚ)^k) := ⟨1, by simp⟩

theorem one : High 0 1 := by simpa using two_zpow (k := 0)

theorem neg (h : High k x) : High k (-x) := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨-z, by simp⟩

theorem add (h : High k x) (g : High k y) : High k (x+y) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := g
  exact ⟨a+b, by simp [mul_add]⟩

theorem sub (h : High k x) (g : High k y) : High k (x-y) := by rw [sub_eq_add_neg]; exact h.add g.neg

theorem mul (h : High k x) (g : High l y) : High (k+l) (x*y) := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := g
  exact ⟨a*b, by rw [zpow_add₀ (by decide), Int.cast_mul]; ring⟩

theorem sum' {s : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ s, High k (f i)) :
    High k (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem sum [Fintype ι] {f : ι → ℚ}
    (h : ∀ i, High k (f i)) :
    High k (∑ i, f i) := sum' (fun i _ => h i)

theorem prod' {s : Finset ι} {f : ι → ℚ} {e : ι → ℤ}
    (h : ∀ i ∈ s, High (e i) (f i)) :
    High (∑ i ∈ s, e i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod [Fintype ι] {f : ι → ℚ} {e : ι → ℤ}
    (h : ∀ i, High (e i) (f i)) :
    High (∑ i, e i) (∏ i, f i) := prod' (fun i _ => h i)


end High

namespace IntVal

theorem high (h : IntVal x) : High 0 x := High.high_zero.mpr h

@[simp] theorem cast (z : ℤ) : IntVal (z : ℚ) := ⟨_, rfl⟩
@[simp] theorem natCast (n : ℕ) : IntVal (n : ℚ) := ⟨n, by simp⟩
@[simp] theorem zero : IntVal 0 := ⟨0, by simp⟩
@[simp] theorem one : IntVal 1 := ⟨1, by simp⟩

theorem neg (h : IntVal x) : IntVal (-x) := High.high_zero.mp h.high.neg
theorem add (h : IntVal x) (g : IntVal y) : IntVal (x+y) :=
  High.high_zero.mp (h.high.add g.high)
theorem sub (h : IntVal x) (g : IntVal y) : IntVal (x-y) :=
  High.high_zero.mp (h.high.sub g.high)
theorem mul (h : IntVal x) (g : IntVal y) : IntVal (x*y) :=
  High.high_zero.mp (h.high.mul g.high)

theorem sum' {s : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ s, IntVal (f i)) :
    IntVal (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem sum [Fintype ι] {f : ι → ℚ}
    (h : ∀ i, IntVal (f i)) :
    IntVal (∑ i, f i) := sum' (fun i _ => h i)

theorem prod' {s : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ s, IntVal (f i)) :
    IntVal (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one h

theorem prod [Fintype ι] {f : ι → ℚ}
    (h : ∀ i, IntVal (f i)) :
    IntVal (∏ i, f i) := prod' (fun i _ => h i)

end IntVal

namespace PowBd

@[simp] theorem zero : PowBd k 0 := by rw [PowBd, abs_zero]; exact zpow_nonneg (by decide) _

theorem mono (h : PowBd k x) (hle : k ≤ l) : PowBd l x :=
  le_trans h (zpow_right_mono₀ (by decide) hle)

theorem two_zpow : PowBd k ((2 : ℚ)^k) := by
  rw [PowBd, abs_of_nonneg (by exact zpow_nonneg (by decide) _)]

theorem one : PowBd 0 1 := by simpa using two_zpow (k := 0)

theorem neg (h : PowBd k x) : PowBd k (-x) := by rwa [PowBd, abs_neg]

theorem add (h : PowBd k x) (g : PowBd k y) : PowBd (k+1) (x+y) := by
  rw [PowBd, zpow_add₀ (by decide), zpow_one, mul_two]
  exact (abs_add_le ..).trans (add_le_add h g)

theorem sub (h : PowBd k x) (g : PowBd k y) : PowBd (k+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem mul (h : PowBd k x) (g : PowBd l y) : PowBd (k+l) (x*y) := by
  rw [PowBd, abs_mul, zpow_add₀ (by decide)]
  exact mul_le_mul h g (abs_nonneg _) (zpow_nonneg (by decide) _)

theorem prod' {s : Finset ι} {f : ι → ℚ} {e : ι → ℤ}
    (h : ∀ i ∈ s, PowBd (e i) (f i)) :
    PowBd (∑ i ∈ s, e i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod [Fintype ι] {f : ι → ℚ} {e : ι → ℤ}
    (h : ∀ i, PowBd (e i) (f i)) :
    PowBd (∑ i, e i) (∏ i, f i) := prod' (fun i _ => h i)


theorem sum' {n : ℕ} {s : Finset ι} {f : ι → ℚ}
    (hc : s.card ≤ 2^n) (h : ∀ i ∈ s, PowBd k (f i)) :
    PowBd (k+n) (∑ i ∈ s, f i) := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul, zpow_add₀ (by decide), zpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (zpow_nonneg (by decide) _)

theorem sum [Fintype ι] {n : ℕ} {f : ι → ℚ}
    (hc : Fintype.card ι ≤ 2^n) (h : ∀ i, PowBd k (f i)) :
    PowBd (k+n) (∑ i, f i) := sum' hc (fun i _ => h i)

end PowBd

namespace Dig

@[simp] theorem zero : Dig 0 := .inl rfl
@[simp] theorem one : Dig 1 := .inr (.inl rfl)
@[simp] theorem neg_one : Dig (-1) := .inr (.inr rfl)

theorem neg (h : Dig x) : Dig (-x) := by rcases h with rfl|rfl|rfl <;> simp

theorem mul (h : Dig x) (g : Dig y) : Dig (x*y) := by
  rcases h with rfl|rfl|rfl <;> simp [g,g.neg]

theorem powBd (h : Dig x) : PowBd 0 x := by rcases h with rfl|rfl|rfl <;> simp [PowBd]
theorem intVal (h : Dig x) : IntVal x := by rcases h with rfl|rfl|rfl <;> simp [IntVal.one.neg]

theorem prod' {s : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ s, Dig (f i)) :
    Dig (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one h

theorem prod [Fintype ι] {f : ι → ℚ}
    (h : ∀ i, Dig (f i)) :
    Dig (∏ i, f i) := prod' (fun i _ => h i)

end Dig

namespace Through

theorem mono (h : Through k x y) (hle : l ≤ k) : Through l x y := by
  obtain ⟨z, hz, hb⟩ := h
  exact ⟨z, hz.mono hle, hb.mono (neg_le_neg hle)⟩

@[refl, simp] theorem refl (x : ℚ) : Through k x x := ⟨0, by simp⟩

@[symm] theorem symm (h : Through k x y) : Through k y x := by
  obtain ⟨z, hz, hb⟩ := h
  refine ⟨-z, hz.neg, ?_⟩
  rw [show y-x- -z = -(x-y-z) by ring]
  exact hb.neg

theorem of_high (h : High k (x-y)) : Through k x y := ⟨_, h, by simp⟩

theorem of_small (h : PowBd (-k) (x-y)) : Through k x y := ⟨0, .zero, by simpa⟩

theorem congr {x' y' : ℚ} (h : Through k x y) (e : x'-y' = x-y) :
    Through k x' y' := by rwa [Through, e]

theorem neg (h : Through k x y) : Through k (-x) (-y) := h.symm.congr (by ring)

theorem add {x' y' : ℚ} (h : Through k x y) (g : Through k x' y') :
    Through (k-1) (x+x') (y+y') := by
  obtain ⟨z, hz, hb⟩ := h
  obtain ⟨w, hw, hd⟩ := g
  refine ⟨_, (hz.add hw).mono (by omega), ?_⟩
  rw [show x+x'-(y+y')-(z+w) = (x-y-z)+(x'-y'-w) by ring]
  exact (hb.add hd).mono (by omega)

theorem trans (h : Through k x y) (g : Through k y z) :
    Through (k-1) x z := (h.add g).congr (by ring)

theorem mul_left (h : Through k x y) (h₁ : High (-l) z) (h₂ : PowBd l z) :
    Through (k-l) (z*x) (z*y) := by
  obtain ⟨w, hw, hd⟩ := h
  refine ⟨_, (h₁.mul hw).mono (by omega), ?_⟩
  rw [← mul_sub, ← mul_sub]
  exact (h₂.mul hd).mono (by omega)

theorem mul_right (h : Through k x y) (h₁ : High (-l) z) (h₂ : PowBd l z) :
    Through (k-l) (x*z) (y*z) :=
  (h.mul_left h₁ h₂).congr (by ring)

theorem sum' {n : ℕ} {s : Finset ι} {f g : ι → ℚ}
    (hc : s.card ≤ 2^n) (h : ∀ i ∈ s, Through k (f i) (g i)) :
    Through (k-n) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  choose! z hz hb using h
  refine ⟨_, (High.sum' hz).mono (by omega), ?_⟩
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact (PowBd.sum' hc hb).mono (by omega)

theorem sum [Fintype ι] {n : ℕ} {f g : ι → ℚ}
    (hc : Fintype.card ι ≤ 2^n) (h : ∀ i, Through k (f i) (g i)) :
    Through (k-n) (∑ i, f i) (∑ i, g i) :=
  sum' hc (fun i _ => h i)

/-- Clip the power-of-two multiplier at `|j| ≤ m`, and optionally replace the
integer factor with a good enough approximation inside this interval. Choose m
covering both the required precision k and an entrywise magnitude bound. -/
theorem clip {m j : ℤ} (hk : k ≤ m) (hx : IntVal x) (h₁ : PowBd (m-k) x)
    (h₂ : |j| ≤ m → Through (k+m) x y) :
    Through k (2^j*x) (if |j| ≤ m then 2^j*y else 0) := by
  split
  next h =>
    obtain ⟨hj,hj'⟩ := abs_le.mp h
    exact ((h₂ h).mul_left (High.two_zpow.mono hj) (PowBd.two_zpow.mono hj')).mono (by omega)
  next h =>
    rw [abs_le] at h
    rcases lt_or_ge m j with h | hj
    · apply of_high
      rw [sub_zero]
      exact (High.two_zpow.mul hx.high).mono (by omega)
    · apply of_small
      rw [sub_zero]
      exact (PowBd.two_zpow.mul h₁).mono (by omega)

end Through

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
