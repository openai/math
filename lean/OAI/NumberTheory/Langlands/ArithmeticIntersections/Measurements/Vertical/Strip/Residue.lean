module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Kit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Quote

/-!
# Block and residue decomposition for endpoint caps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip

open Oscillator Literal Filter OC
open scoped NNRat

variable {s : Scale} (f : Frame s) (q : ℚ≥0)

abbrev Axis (m : ℕ) (i : s.ι) := Fin (m * f.k i + 1)
abbrev Range (n : ℕ) := Fin (n+1)
abbrev Res (i : s.ι) := Range (f.len q i - 1)

/-- Cofinal comparisons between the two cap conventions. -/
def small (m n : ℕ) : Prop := (m : ℝ) ≤ q * (n : ℝ)
def big (m n : ℕ) : Prop := (q : ℝ) * ((n : ℝ) + 1) ≤ m

variable {q}

theorem small_eventually (hq : 0 < q) (m : ℕ) : ∀ᶠ n in atTop, small q m n := by
  have h : (0 : ℝ) < q := by exact_mod_cast hq
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    ((m : ℝ) / q))] with n hn using (div_le_iff₀' h).mp hn

theorem big_exists (q : ℚ≥0) (n : ℕ) : ∃ m, big q m n :=
  ⟨_, Nat.le_ceil _⟩

structure Exact (q : ℚ≥0) (i : s.ι) : Prop where
  pos : 0 < f.len q i
  cast : (f.len q i : ℝ) = q * f.k i

theorem exact_eventually (hq : 0 < q) : ∀ᶠ i in s.U, Exact f q i := by
  filter_upwards [f.len_pos hq, f.cast_len q] with i h h' using ⟨h,h'⟩

variable (q)

abbrev Dots (n : ℕ) (i : s.ι) := Range n × Res f q i

variable {f q} {i : s.ι} {m n : ℕ}

def code (x : Dots f q n i) : ℕ :=
  x.2.val + f.len q i * x.1.val

def chop (q : ℚ≥0) (n : ℕ) (x : Axis f m i) : Dots f q n i :=
  (Fin.ofNat _ (x.val / f.len q i), Fin.ofNat _ x.val)

def pack (m : ℕ) (x : Dots f q n i) : Axis f m i :=
  Fin.ofNat _ (code x)

namespace Exact

variable (h : Exact f q i)
include h

lemma size : (f.len q i - 1) + 1 = f.len q i := by have := h.pos; omega

lemma bound (x : Res f q i) : x.val < f.len q i :=
  x.isLt.trans_eq h.size

lemma chop_ok (le : small q m n) (x : Axis f m i) :
    x.val = code (chop q n x) := by
  have b : m * f.k i ≤ n * f.len q i := by
    have : (m : ℝ) * f.k i ≤ (n : ℝ) * f.len q i := by
      rw [h.cast, ← mul_assoc, mul_comm (n:ℝ)]
      exact mul_le_mul_of_nonneg_right le (by positivity)
    exact_mod_cast this
  have d : x.val / f.len q i < n + 1 := by
    rw [Nat.div_lt_iff_lt_mul h.pos, add_mul]
    have := h.pos
    have := x.isLt
    omega
  simp [code, chop, h.size, Nat.mod_eq_of_lt d, Nat.mod_add_div]

lemma pack_ok (le : big q m n) (x : Dots f q n i) :
    (pack m x).val = code x := by
  have b : f.len q i * (n + 1) ≤ m * f.k i := by
    have : (f.len q i : ℝ) * ((n:ℝ) + 1) ≤ m * f.k i := by
      rw [h.cast, mul_right_comm]
      exact mul_le_mul_of_nonneg_right le (by positivity)
    exact_mod_cast this
  apply Nat.mod_eq_of_lt
  apply Nat.lt_succ_of_le
  refine le_trans ?_ b
  rw [mul_add, mul_one, add_comm]
  exact Nat.add_le_add (h.bound _).le (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ x.1.isLt))

lemma shift (x y : Dots f q n i) (k : ℕ) :
    code x = code y + f.len q i * k ↔ x.2 = y.2 ∧ x.1.val = y.1.val + k := by
  rw [code, code, add_assoc, ← mul_add]
  constructor
  · intro e
    have b : x.2 = y.2 := Fin.ext (by
      simpa [Nat.mod_eq_of_lt (h.bound x.2), Nat.mod_eq_of_lt (h.bound y.2)] using
        congrArg (· % f.len q i) e)
    rw [b] at e
    exact ⟨b,Nat.eq_of_mul_eq_mul_left h.pos (Nat.add_left_cancel e)⟩
  · rintro ⟨a,b⟩; rw [a,b]

lemma score (x : Dots f q n i) (c : ℝ) :
    c * f.pos i (code x) = c * f.pos i x.2 + c * q * x.1.val := by
  have : (f.k i : ℝ) ≠ 0 := by exact_mod_cast (f.k_pos i).ne'
  simp only [Frame.pos, code, Nat.cast_add, Nat.cast_mul, h.cast]
  field_simp

end Exact

variable (f) (hq : 0 < q)

abbrev resSpace (hq : 0 < q) : Space s where
  grade := 1
  basis := Res f q
  bound := by
    obtain ⟨n,hn⟩ := exists_nat_gt (q:ℝ)
    use n
    filter_upwards [exact_eventually f hq] with i h
    simp [Res, Range, h.size]
    have : (f.len q i : ℝ) ≤ n * (s.K i : ℝ) := by
      rw [h.cast]
      gcongr
      exact f.k_le _
    exact_mod_cast this

def resScores (c : ℝ) : Scores (resSpace f hq) where
  val i x := c * f.pos i x
  bound := by
    use |c| * q
    filter_upwards [exact_eventually f hq] with i h x
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [Frame.pos, abs_of_nonneg (by positivity),
      div_le_iff₀ (by exact_mod_cast (f.k_pos i)), ← h.cast]
    exact_mod_cast (h.bound x).le

abbrev resWire (t c : ℝ) :=
  Bundle.leaf (resSpace f hq) t (resScores f hq c)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Strip
