module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder

/-!
# Lexicographic comparisons

Proof combinators used by a `price` tactic plugin. Certificates:

* `Tag` says an expression is bounded above and below by rational multiples
  of a monomial.
* `Mix` represents a monomial identity.
* `Head` tells that the leading exponent is positive, and the rest have
  sufficiently bounded size for a comparison via Ladder.

We don't enforce normalization or ordering here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder

set_option autoImplicit false

public section
noncomputable section

open Epoch

/-- Monomial in the stage variables; each letter records stage and signed
exponent (p−n). Sparse. -/
inductive Word
  | nil
  | cons (stage p n : ℕ) (rest : Word)
  deriving Inhabited

/-- A single stage. -/
@[expose] def up (i : ℕ) : Word := .cons i 1 0 .nil
@[expose] def down (i : ℕ) : Word := .cons i 0 1 .nil

variable [Epoch]

private def letter (i p n : ℕ) : ℝ :=
  big i ^ p / big i ^ n

def eval : Word → ℝ
  | .nil => 1
  | .cons i p n w => letter i p n * eval w

theorem eval_cons (i p n : ℕ) (w : Word) :
    eval (.cons i p n w) = big i ^ p / big i ^ n * eval w := by rw [eval, letter]

theorem eval_nil : eval .nil = 1 := by rw [eval]

theorem eval_up (i : ℕ) : eval (up i) = big i := by simp [up, eval, letter]

theorem eval_down (i : ℕ) : eval (down i) = tiny i := by
  simp [down, eval, letter, tiny]

private theorem letter_pos (i p n : ℕ) : 0 < letter i p n :=
  div_pos (pow_pos (big_pos i) _) (pow_pos (big_pos i) _)

theorem eval_pos (w : Word) : 0 < eval w := by
  induction w with
  | nil => exact one_pos
  | cons i p n _ ih => exact mul_pos (letter_pos i p n) ih

/-- A monomial identity. -/
def Mix (r s : ℕ) (x y z : Word) : Prop :=
  (eval x ^ r / eval x ^ s) * eval y = eval z

namespace Mix

private theorem letter_pow (i p n r : ℕ) :
    letter i p n ^ r = letter i (p*r) (n*r) := by
  rw [letter, letter, div_pow, pow_mul, pow_mul]

private theorem letter_div (i p n q m : ℕ) :
    letter i p n / letter i q m = letter i (p+m) (n+q) := by
  unfold letter
  rw [pow_add, pow_add, div_eq_mul_inv (_ / _), inv_div, div_mul_div_comm]

private theorem letter_mul (i p n q m : ℕ) :
    letter i p n * letter i q m = letter i (p+q) (n+m) := by
  unfold letter
  rw [pow_add, pow_add, div_mul_div_comm]

private theorem letter_eq {i p n q m : ℕ}
    (h : p + m = q + n) : letter i p n = letter i q m :=
  (div_eq_div_iff (pow_pos (big_pos i) _).ne' (pow_pos (big_pos i) _).ne').mpr
    (by rw [← pow_add, h, pow_add])

theorem nil (r s : ℕ) (y : Word) : Mix r s .nil y y := by simp [Mix, eval_nil]

theorem one (x : Word) : Mix 1 0 x .nil x := by simp [Mix, eval_nil]

theorem cons (r s i p n q m a b : ℕ) (x y z : Word)
    (h : p*r + n*s + q + b = a + (n*r + p*s + m)) (g : Mix r s x y z) :
    Mix r s (.cons i p n x) (.cons i q m y) (.cons i a b z) := by
  unfold Mix at *
  rw [eval, eval, eval, mul_pow, mul_pow, ← div_mul_div_comm]
  rw [mul_mul_mul_comm, g, letter_pow, letter_pow, letter_div, letter_mul, letter_eq h]

theorem cancel (r s i p n q m : ℕ) (x y z : Word)
    (h : p*r + n*s + q = n*r + p*s + m) (g : Mix r s x y z) :
    Mix r s (.cons i p n x) (.cons i q m y) z := by
  have hc := cons r s i p n q m 0 0 x y z (by simpa only [Nat.add_zero, Nat.zero_add] using h) g
  unfold Mix at *
  rw [hc]
  simp [eval, letter]

theorem left (r s i p n a b : ℕ) (x y z : Word)
    (h : p*r + n*s + b = a + (n*r + p*s)) (g : Mix r s x y z) :
    Mix r s (.cons i p n x) y (.cons i a b z) := by
  have hc := cons r s i p n 0 0 a b x y z h g
  have hzero : eval (.cons i 0 0 y) = eval y := by simp [eval, letter]
  unfold Mix at *
  rwa [hzero] at hc

theorem right (r s i p n : ℕ) (x y z : Word) (g : Mix r s x y z) :
    Mix r s x (.cons i p n y) (.cons i p n z) := by
  unfold Mix at *
  rw [eval, eval, mul_left_comm, g]

end Mix

/-- Tail below a given stage, tracking total denominator degree. -/
inductive Tail (k : ℕ) : ℕ → Word → Prop
  | nil : Tail k 0 .nil
  | cons (i p n d : ℕ) (w : Word) : i.succ.ble k = true → Tail k d w →
      Tail k (n+d) (.cons i p n w)

/-- Favorable leading letter. -/
inductive Head : Word → Prop
  | good (i p d : ℕ) (w : Word) : d.ble limit = true → Tail i d w →
      Head (.cons i (p+1) 0 w)

private theorem one_big (i : ℕ) : 1 ≤ big i := Nat.one_le_cast.mpr (num_pos i)

private theorem Tail.lower {k d : ℕ} {w : Word} (g : Tail k d w) (r : ℝ)
    (hr : ∀ j, j < k → big j ≤ r) : 1 ≤ r ^ d * eval w := by
  induction g with
  | nil => simp [eval_nil]
  | cons i p n d w hi _ ih =>
    have h : 1 ≤ r ^ n * letter i p n := by
      rw [letter, ← mul_div_assoc]
      apply (one_le_div (pow_pos (big_pos i) _)).mpr
      have e := pow_le_pow_left₀ (big_pos i).le (hr i (Nat.le_of_ble_eq_true hi)) n
      have er := le_trans (pow_nonneg (big_pos i).le _) e
      exact e.trans (le_mul_of_one_le_right er (one_le_pow₀ (one_big i)))
    rw [eval, pow_add, mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le h ih

theorem Head.lower [Ladder] {w : Word} (g : Head w) : margin < eval w := by
  cases g with
  | good i p d w hd h =>
    obtain ⟨r, hr, hg, hwin⟩ := gap i
    have one : 1 ≤ r ^ limit * eval w :=
      le_trans (h.lower r hg) (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hr (Nat.le_of_ble_eq_true hd)) (eval_pos w).le)
    have bigle : big i ≤ letter i (p+1) 0 := by
      rw [letter, pow_zero, div_one, pow_succ]
      exact le_mul_of_one_le_left (big_pos i).le (one_le_pow₀ (one_big i))
    refine lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg margin) one) ?_
    rw [← mul_assoc, eval]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hwin bigle) (eval_pos w)

/-- Approximate positive monomial, lower factor a/b and upper factor c/d. -/
structure Tag (w : Word) (a b c d : ℕ) (x : ℝ) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  d_pos : 0 < d
  lo : a * eval w ≤ b * x
  hi : d * x ≤ c * eval w

namespace Tag

theorem refl (w : Word) : Tag w 1 1 1 1 (eval w) :=
  ⟨Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, le_rfl, le_rfl⟩

theorem big (i : ℕ) : Tag (up i) 1 1 1 1 (big i) := eval_up i ▸ refl _

theorem tiny (i : ℕ) : Tag (down i) 1 1 1 1 (tiny i) := eval_down i ▸ refl _

theorem one : Tag .nil 1 1 1 1 1 := eval_nil ▸ refl _

theorem pos {w : Word} {a b c d : ℕ} {x : ℝ} (h : Tag w a b c d x) : 0 < x :=
  pos_of_mul_pos_right
    (lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr h.a_pos) (eval_pos w)) h.lo)
    (Nat.cast_nonneg _)

omit [Epoch] in
private theorem scale {a b a' b' k : ℕ} {x y x' y' : ℝ}
    (h : a * x ≤ b * y) (h' : a' * x' ≤ b' * y')
    (p : 0 < x) (p' : 0 < x') :
    ((a^k*a' : ℕ) : ℝ) * (x^k * x') ≤ ((b^k*b' : ℕ) : ℝ) * (y^k * y') := by
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    mul_mul_mul_comm, ← mul_pow, mul_mul_mul_comm _ (b' : ℝ), ← mul_pow]
  have hx := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) p.le
  exact mul_le_mul (pow_le_pow_left₀ hx h k) h'
    (mul_nonneg (Nat.cast_nonneg _) p'.le) (pow_nonneg (hx.trans h) _)

theorem powMul (k : ℕ)
    {u : Word} {a b c d : ℕ} {x : ℝ} (hx : Tag u a b c d x)
    {v : Word} {a' b' c' d' : ℕ} {y : ℝ} (hy : Tag v a' b' c' d' y)
    {w : Word} (hw : Mix k 0 u v w) :
    Tag w (a^k*a') (b^k*b') (c^k*c') (d^k*d') (x^k * y) := by
  rw [Mix, pow_zero, div_one] at hw
  refine ⟨Nat.mul_pos (pow_pos hx.a_pos _) hy.a_pos,
    Nat.mul_pos (pow_pos hx.b_pos _) hy.b_pos,
    Nat.mul_pos (pow_pos hx.c_pos _) hy.c_pos,
    Nat.mul_pos (pow_pos hx.d_pos _) hy.d_pos, ?_, ?_⟩
  · rw [← hw]
    exact scale hx.lo hy.lo (eval_pos _) (eval_pos _)
  · rw [← hw]
    exact scale hx.hi hy.hi hx.pos hy.pos

theorem inv {u : Word} {a b c d : ℕ} {x : ℝ} (hx : Tag u a b c d x)
    {w : Word} (hw : Mix 0 1 u .nil w) :
    Tag w d c b a x⁻¹ := by
  rw [Mix, pow_zero, pow_one, one_div, eval_nil, mul_one] at hw
  refine ⟨hx.d_pos, hx.c_pos, hx.b_pos, hx.a_pos, ?_, ?_⟩
  all_goals rw [← hw, ← div_eq_mul_inv, ← div_eq_mul_inv]
  · exact (div_le_div_iff₀ (eval_pos u) hx.pos).mpr hx.hi
  · exact (div_le_div_iff₀ hx.pos (eval_pos u)).mpr hx.lo

theorem compare
    {w : Word} {a b c d : ℕ} {x : ℝ} (hx : Tag w a b c d x)
    {a' b' c' d' : ℕ} {y : ℝ} (hy : Tag w a' b' c' d' y) :
    ((a*d' : ℕ) : ℝ) * y ≤ ((c'*b : ℕ) : ℝ) * x := by
  rw [Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left hy.hi (Nat.cast_nonneg a))
    ((mul_left_comm _ _ _).trans_le
      (mul_le_mul_of_nonneg_left hx.lo (Nat.cast_nonneg c')))

theorem beats [Ladder] (f : ℕ)
    {u : Word} {a b c d : ℕ} {x : ℝ} (hx : Tag u a b c d x)
    {v : Word} {a' b' c' d' : ℕ} {y : ℝ} (hy : Tag v a' b' c' d' y)
    {w : Word} (hw : Mix 0 1 v u w) (g : Head w)
    (size : (b*f*c').ble margin = true) :
    f * y < x := by
  have elo : (margin : ℝ) * eval v < eval u := by
    rw [Mix, pow_zero, pow_one, one_div, mul_comm, ← div_eq_mul_inv] at hw
    exact (lt_div_iff₀ (eval_pos v)).mp (hw.symm ▸ g.lower)
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg b)
  have sz : (b : ℝ) * f * c' ≤ margin := by
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true size)
  have yy : y ≤ c' * eval v :=
    (le_mul_of_one_le_left hy.pos.le (Nat.one_le_cast.mpr hy.d_pos)).trans hy.hi
  have xx : eval u ≤ b * x :=
    (le_mul_of_one_le_left (eval_pos u).le (Nat.one_le_cast.mpr hx.a_pos)).trans hx.lo
  rw [← mul_assoc]
  calc
    _ ≤ ((b : ℝ) * f) * (c' * eval v) :=
      mul_le_mul_of_nonneg_left yy (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = ((b : ℝ) * f * c') * eval v := (mul_assoc ..).symm
    _ ≤ (margin : ℝ) * eval v := mul_le_mul_of_nonneg_right sz (eval_pos v).le
    _ < _ := elo.trans_le xx

end Tag

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder
