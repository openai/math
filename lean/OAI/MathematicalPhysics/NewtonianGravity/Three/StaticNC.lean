module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.StaticSpec
public import OAI.MathematicalPhysics.NewtonianGravity.NC.PiRuns
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.NCReal
public import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.NC.Int
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac

/-!
# Static stacks API and computability

Splitting stacks; conversion to numerators (`numer`); reversal. Bounds
on centers, boxes and placements. These facts do not require that stack
words actually fit the given lengths except in specific lemmas.

Closure rules (`nc`) for discrete operations, coordinates, placements and
layout. Widths usually have to be polynomial to compute with a whole stack.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD

section Basics

variable {x y z n i : ℕ}

lemma k_pos : 0 < k := by rw [k_val]; decide
lemma b_pos : 0 < b := by rw [b_val]; decide
lemma k_eq : k = b + 6 := by rw [k_val, b_val]

lemma alphabet_pos : 0 < alphabet := Nat.two_pow_pos _
lemma radix_pos : 0 < radix := Nat.two_pow_pos _

lemma alphabet_le_radix : alphabet ≤ radix := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)

lemma radix_eq : radix = alphabet * 64 := by rw [radix, k_eq, alphabet, Nat.pow_add]

lemma alphabet_pow (n : ℕ) : alphabet ^ n = 2 ^ (b * n) := (pow_mul ..).symm
lemma radix_pow (n : ℕ) : radix ^ n = 2 ^ (k * n) := (pow_mul ..).symm

lemma radix_cast : (radix : ℝ) = 2 ^ k := by rw [radix, Nat.cast_pow, Nat.cast_ofNat]
lemma one_le_radix : (1 : ℝ) ≤ radix := Nat.one_le_cast.mpr radix_pos
lemma radix_cast_pos : 0 < (radix : ℝ) := Nat.cast_pos.mpr radix_pos
lemma one_le_radix_pow (n : ℕ) : (1 : ℝ) ≤ radix ^ n := one_le_pow₀ one_le_radix

lemma lt_alphabet_pow : x < alphabet ^ n ↔ x.size ≤ b * n := by
  rw [alphabet_pow, Nat.size_le]

lemma top_lt (x : ℕ) : top x < alphabet := Nat.mod_lt _ alphabet_pos

lemma push_top_tail (x : ℕ) : push (top x) (tail x) = x := Nat.div_add_mod' ..

lemma top_push (hz : z < alphabet) (x : ℕ) : top (push z x) = z := by
  rw [top, push, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz]

lemma tail_push (hz : z < alphabet) (x : ℕ) : tail (push z x) = x := by
  rw [tail, push, add_comm, Nat.add_mul_div_right _ _ alphabet_pos, Nat.div_eq_of_lt hz, zero_add]

lemma drop_zero (x : ℕ) : drop 0 x = x := by rw [drop, pow_zero, Nat.div_one]

lemma drop_succ (i x : ℕ) : drop (i + 1) x = tail (drop i x) := by
  rw [tail, drop, drop, pow_succ, Nat.div_div_eq_div_mul]

lemma drop_tail (i x : ℕ) : drop i (tail x) = drop (i + 1) x := by
  rw [tail, drop, drop, pow_succ', Nat.div_div_eq_div_mul]

lemma testBit_top_drop (i x : ℕ) {j : ℕ} (hj : j < b) :
    (top (drop i x)).testBit j = x.testBit (b * i + j) := by
  rw [top, drop, alphabet_pow, alphabet, Nat.testBit_mod_two_pow, decide_eq_true hj,
    Bool.true_and, Nat.testBit_div_two_pow, add_comm]

/-- Join in stack order; the first argument should fit. -/
def join (n x y : ℕ) : ℕ := x + y * alphabet ^ n

/-- Cutoff. -/
def cut (n x : ℕ) : ℕ := x % alphabet ^ n

lemma join_cut_drop (n x : ℕ) : join n (cut n x) (drop n x) = x := Nat.mod_add_div' ..

lemma cut_size (n x : ℕ) : (cut n x).size ≤ b * n :=
  lt_alphabet_pow.mp (Nat.mod_lt _ (pow_pos alphabet_pos _))

lemma cut_eq (h : x.size ≤ b * n) : cut n x = x := Nat.mod_eq_of_lt (lt_alphabet_pow.mpr h)

lemma cut_join (h : x.size ≤ b * n) (y : ℕ) : cut n (join n x y) = x := by
  rw [cut, join, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_alphabet_pow.mpr h)]

lemma drop_join (h : x.size ≤ b * n) (y : ℕ) : drop n (join n x y) = y := by
  rw [drop, join, Nat.add_mul_div_right _ _ (pow_pos alphabet_pos _),
    Nat.div_eq_of_lt (lt_alphabet_pow.mpr h), zero_add]

lemma drop_size_iff : (drop i x).size ≤ b * n ↔ x.size ≤ b * (i + n) := by
  rw [← lt_alphabet_pow, ← lt_alphabet_pow, drop, Nat.div_lt_iff_lt_mul
    (pow_pos alphabet_pos _), add_comm, pow_add]

lemma join_size (hx : x.size ≤ b * i) (hy : y.size ≤ b * n) : (join i x y).size ≤ b * (i + n) := by
  rw [← drop_size_iff, drop_join hx]
  exact hy

lemma tail_cut (n x : ℕ) : tail (cut (n + 1) x) = cut n (tail x) := by
  rw [tail, cut, pow_succ', Nat.mod_mul_right_div_self, cut, tail]

lemma top_cut (n x : ℕ) : top (cut (n + 1) x) = top x := by
  rw [top, cut, pow_succ', Nat.mod_mul_right_mod, top]

lemma join_push (z n x y : ℕ) : join (n + 1) (push z x) y = push z (join n x y) := by
  rw [join, join, push, push, pow_succ, add_mul, mul_assoc, add_right_comm]

end Basics

section Center
variable {i n x y : ℕ}

lemma center_push (n : ℕ) {z : ℕ} (hz : z < alphabet) (x : ℕ) :
    center (n + 1) (push z x) = (z + center n x) / radix := by
  rw [center, top_push hz, tail_push hz]

lemma center_empty (n : ℕ) : center n 0 = 0 := by
  induction n with
  | zero => rw [center]
  | succ n ih =>
    rw [center, top, tail, Nat.zero_mod, Nat.zero_div, ih, Nat.cast_zero, add_zero, zero_div]

lemma center_cut (n x : ℕ) : center n (cut n x) = center n x := by
  induction n generalizing x with
  | zero => rw [center, center]
  | succ n ih => rw [center, center, top_cut, tail_cut, ih]

lemma center_nonneg (n x : ℕ) : 0 ≤ center n x := by
  induction n generalizing x with
  | zero => rw [center]
  | succ n ih => rw [center]; est [ih (tail x)]

lemma top_le (x : ℕ) : (top x : ℝ) + 1 ≤ radix / 64 := by
  rw [radix_eq, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_div_cancel_right₀ _ (by est), ← Nat.cast_add_one, Nat.cast_le]
  exact top_lt x

lemma center_le (n x : ℕ) : center n x ≤ 1 / 64 := by
  induction n generalizing x with
  | zero => rw [center]; est
  | succ n ih => rw [center]; est [top_le x, ih (tail x), radix_cast_pos]

lemma center_split (i n x : ℕ) :
    center (i + n) x = center i x + center n (drop i x) / radix ^ i := by
  induction i generalizing x with
  | zero => rw [zero_add, center, drop_zero, pow_zero, div_one, zero_add]
  | succ i ih =>
    rw [Nat.succ_add, center, ih, drop_tail, ← add_assoc, add_div, div_div,
      pow_succ, center]

lemma center_join (i n x y : ℕ) (hx : x.size ≤ b * i) :
    center (i + n) (join i x y) = center i x + center n y / radix ^ i := by
  rw [center_split, drop_join hx, ← center_cut i (join ..), cut_join hx]

lemma center_of_size (hx : x.size ≤ b * i) (hi : i ≤ n) : center n x = center i x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [center_split, drop, Nat.div_eq_of_lt (lt_alphabet_pow.mpr hx),
    center_empty, zero_div, add_zero]

lemma center_sub (x : ℕ) (hi : i ≤ n) :
    |center n x - center i x| ≤ 1 / (64 * radix ^ i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [center_split, add_sub_cancel_left]
  est [one_le_radix_pow i, center_nonneg n (drop i x), center_le n (drop i x)]

lemma or_eq_add (h : x &&& y = 0) : x ||| y = x + y := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases hx : x = 0
    · rw [hx, zero_add, Nat.zero_or]
    have hi : (x ||| y) / 2 = x / 2 + y / 2 := by
      rw [Nat.or_div_two]
      apply ih _ (by omega)
      rw [← Nat.and_div_two, h]
    have : ¬ (x % 2 = 1 ∧ y % 2 = 1) := fun hm => by
      have := Nat.and_mod_two_eq_one.mpr hm
      rw [h] at this
      contradiction
    have hor : (x ||| y) % 2 = 1 ↔ x % 2 = 1 ∨ y % 2 = 1 := Nat.or_mod_two_eq_one
    omega

lemma center_or (n : ℕ) (h : x &&& y = 0) :
    center n (x ||| y) = center n x + center n y := by
  induction n generalizing x y with
  | zero => rw [center, center, center, add_zero]
  | succ n ih =>
    have ht : top x &&& top y = 0 := Nat.and_mod_two_pow.symm.trans (by rw [h, Nat.zero_mod])
    have hu : tail x &&& tail y = 0 := Nat.and_div_two_pow.symm.trans (by rw [h, Nat.zero_div])
    rw [center, center, center, show top (x ||| y) = top x ||| top y from Nat.or_mod_two_pow,
      show tail (x ||| y) = tail x ||| tail y from Nat.or_div_two_pow,
      or_eq_add ht, ih hu, Nat.cast_add, add_add_add_comm, add_div]

end Center

section Big
open Finset

/-- Digit from the low end. -/
def digit (m x i : ℕ) := x / m ^ i % m

/-- Big-endian packing. -/
def big (m n : ℕ) (x : ℕ → ℕ) : ℕ := ∑ i ∈ range n, x i * m ^ (n - 1 - i)

variable {m n i x y : ℕ} {f : ℕ → ℕ}

lemma big_zero (m : ℕ) (f) : big m 0 f = 0 := sum_range_zero _

lemma big_succ (m n : ℕ) (f) : big m (n + 1) f = big m n f * m + f n := by
  simp only [big, Nat.add_sub_cancel]
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, sum_mul]
  refine congrArg (· + _) (sum_congr rfl fun i hi => ?_)
  rw [show n - i = (n - 1 - i) + 1 from by have := mem_range.mp hi; omega, pow_succ, mul_assoc]

lemma big_lt (h : ∀ i < n, f i < m) : big m n f < m ^ n := by
  induction n with
  | zero => rw [big_zero, pow_zero]; decide
  | succ n ih =>
    rw [big_succ, pow_succ]
    refine lt_of_lt_of_le (Nat.add_lt_add_left (h n (by omega)) _) ?_
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

lemma digit_lt (hm : 0 < m) (x i : ℕ) : digit m x i < m := Nat.mod_lt _ hm

lemma digit_zero (m x : ℕ) : digit m x 0 = x % m := by rw [digit, pow_zero, Nat.div_one]

lemma digit_succ (m x i : ℕ) : digit m x (i + 1) = digit m (x / m) i := by
  rw [digit, digit, pow_succ', Nat.div_div_eq_div_mul]

lemma digit_big (h : ∀ i < n, f i < m) (hi : i < n) :
    digit m (big m n f) i = f (n - 1 - i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have ht := h n (Nat.lt_succ_self n)
    rw [big_succ, add_comm, Nat.add_sub_cancel]
    cases i with
    | zero => rw [digit_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht, Nat.sub_zero]
    | succ i =>
      rw [digit_succ, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt ht),
        Nat.div_eq_of_lt ht, zero_add, ih (fun j hj => h j (by omega)) (by omega),
        show n - 1 - i = n - (i + 1) from by omega]

lemma eq_mod_of_digits (h : ∀ i < n, digit m x i = digit m y i) :
    x % m ^ n = y % m ^ n := by
  induction n generalizing x y with
  | zero => rw [pow_zero, Nat.mod_one, Nat.mod_one]
  | succ n ih =>
    rw [pow_succ', Nat.mod_mul, Nat.mod_mul, ← digit_zero, ← digit_zero m y, h 0 (by omega)]
    congr 2
    exact ih fun i hi => by rw [← digit_succ, ← digit_succ, h (i + 1) (by omega)]

end Big

section Numer

/-- The center times its standard denominator. -/
def numer (n x : ℕ) : ℕ := big radix n (digit alphabet x)

/-- From a center numerator, read back a stack. On arbitrary input this extracts
the **low bits** of each radix digit. -/
def denumer (n x : ℕ) : ℕ := big alphabet n fun i => digit radix x i % alphabet

lemma numer_lt (n x : ℕ) : numer n x < radix ^ n :=
  big_lt fun i _ => (digit_lt alphabet_pos _ i).trans_le alphabet_le_radix

lemma denumer_size (n x : ℕ) : (denumer n x).size ≤ b * n :=
  lt_alphabet_pow.mp (big_lt fun _ _ => Nat.mod_lt _ alphabet_pos)

lemma digit_numer (n x i : ℕ) (hi : i < n) :
    digit radix (numer n x) i = digit alphabet x (n - 1 - i) :=
  digit_big (fun _ _ => (digit_lt alphabet_pos ..).trans_le alphabet_le_radix) hi

lemma digit_denumer (n x i : ℕ) (hi : i < n) :
    digit alphabet (denumer n x) i = digit radix x (n - 1 - i) % alphabet :=
  digit_big (f := fun j => digit radix x j % alphabet) (fun _ _ => Nat.mod_lt _ alphabet_pos) hi

lemma denumer_numer (n x : ℕ) : denumer n (numer n x) = cut n x := by
  rw [← cut_eq (denumer_size ..)]
  refine eq_mod_of_digits (fun i hi => ?_)
  rw [digit_denumer _ _ _ hi, digit_numer _ _ _ (by omega), show n - 1 - (n - 1 - i) = i from by omega,
    Nat.mod_eq_of_lt (digit_lt alphabet_pos ..)]

lemma center_mul (n x : ℕ) : center n x * radix ^ n = numer n x := by
  unfold numer
  induction n with
  | zero => rw [center, zero_mul, big_zero, Nat.cast_zero]
  | succ n ih =>
    rw [center_split, center, center, add_zero, big_succ, Nat.cast_add, Nat.cast_mul,
      pow_succ, show top (drop n x) = digit alphabet x n from rfl]
    rw [add_mul, ← mul_assoc, ih]
    congr 1
    est [radix_cast_pos, one_le_radix_pow n]

lemma center_eq (n x : ℕ) : center n x = numer n x / (radix : ℝ) ^ n :=
  (eq_div_iff (pow_ne_zero _ radix_cast_pos.ne')).mpr (center_mul ..)

end Numer

section Reverse

/-- Reverse the given initial segment (ignores any tail). -/
def rev (n x : ℕ) : ℕ := big alphabet n (digit alphabet x)

lemma rev_size (n x : ℕ) : (rev n x).size ≤ b * n :=
  lt_alphabet_pow.mp (big_lt fun _ _ => digit_lt alphabet_pos ..)

lemma rev_zero (x : ℕ) : rev 0 x = 0 := big_zero ..

lemma rev_succ (n x : ℕ) : rev (n + 1) x = push (top (drop n x)) (rev n x) := big_succ ..

lemma revCenter_succ (n x : ℕ) :
    revCenter (n + 1) x = (top (drop n x) + revCenter n x) / radix := by
  rw [revCenter, Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one, add_div, add_comm]
  congr 1
  rw [revCenter, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [div_div, ← pow_succ, show n + 1 - i = n - i + 1 from by omega]

lemma revCenter_eq (n x : ℕ) : revCenter n x = center n (rev n x) := by
  induction n with
  | zero => rw [center, revCenter, Finset.sum_range_zero]
  | succ n ih => rw [revCenter_succ, ih, rev_succ, center_push _ (top_lt _)]

end Reverse

end OAI.MathematicalPhysics.NewtonianGravity.Three.CD

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

lemma Knobs.tablet_pos (K : Knobs) (n : ℕ) : 0 < K.tablet n :=
  inv_pos.mpr (pow_pos (by est) _)

lemma Knobs.tablet_le_one (K : Knobs) (n : ℕ) : K.tablet n ≤ 1 := by
  rw [tablet]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by est))

namespace CD

variable {d : ℕ} (K : Knobs) (n : ℕ)

lemma room_pos (h : ℕ) : 0 < room K n h := by
  unfold room
  est [K.tablet_pos n, one_le_radix_pow h]

lemma room_le (h : ℕ) : room K n h ≤ K.tablet n / 8 := by
  unfold room
  est [K.tablet_pos n, one_le_radix_pow h]

lemma room_anti : Antitone (room K n) := by
  intro i j hij
  unfold room
  est [K.tablet_pos n, one_le_radix_pow i, pow_le_pow_right₀ one_le_radix hij]

lemma room_add (i j : ℕ) : room K n (i + j) * radix ^ j = room K n i := by
  rw [room, room, pow_add, ← mul_assoc, ← div_div, div_mul_cancel₀]
  exact pow_ne_zero _ radix_cast_pos.ne'

lemma box_le {l : Lens d} {z : Pairs d ℂ} (hz : z ∈ box K n l) :
    ‖z‖ ≤ K.tablet n / 8 :=
  (pi_norm_le_iff_of_nonneg (by est [K.tablet_pos n])).mpr fun a =>
    (hz a).trans (room_le ..)

lemma anchors_le (l : Lens d) (s : Stacks d) (a : Axis d) :
    |anchors K n l s a| ≤ K.tablet n / 64 := by
  unfold anchors
  est [center_nonneg (l a) (s a), center_le (l a) (s a), K.tablet_pos n]

lemma place_f (l : Lens d) (s : Stacks d) (z : Pairs d ℂ) (a : Axis d) :
    (place K n l s).f z a = z a + (anchors K n l s a : ℂ) := rfl

lemma place_le (l : Lens d) (s : Stacks d) {z : Pairs d ℂ} (hz : z ∈ box K n l) :
    ‖(place K n l s).f z‖ ≤ K.tablet n := by
  refine (pi_norm_le_iff_of_nonneg (K.tablet_pos n).le).mpr fun a => ?_
  rw [place_f]
  est [hz a, room_le K n (l a), anchors_le K n l s a, Complex.norm_real
    (anchors K n l s a), Real.norm_eq_abs (anchors K n l s a)]

lemma after_le (h : ℕ) (s : Stacks d) (g : Drivers d) (a : Axis d) :
    |after K n h s g a| ≤ K.tablet n / 64 := by
  have hbase (i x) : |K.tablet n * center i x| ≤ K.tablet n / 64 := by
    est [center_nonneg i x, center_le i x, K.tablet_pos n]
  unfold after
  cases g.selected a
  · cases g.selected a.swap
    · exact hbase ..
    · rw [Bool.cond_false, Bool.cond_true, revCenter_eq, ← center_join _ _ _ _ (rev_size ..)]
      exact hbase ..
  · rw [Bool.cond_true]
    est [K.tablet_pos n]

/-- Logarithmic gain on the specified axis. -/
def gain (j : Fin d → ℤ) : Axis d → ℤ := Sum.elim j (fun i => -j i)

lemma diag_f (j : Fin d → ℤ) (z : Pairs d ℂ) (a : Axis d) :
    (CB.diag j).f z a = 2 ^ gain j a * z a := by
  cases a with
  | inl => exact CB.diag_f_q ..
  | inr i =>
    rw [CB.diag_f_p, ← zpow_neg]
    rfl

lemma diag_norm (j : Fin d → ℤ) (z : Pairs d ℂ) (a : Axis d) :
    ‖(CB.diag j).f z a‖ = 2 ^ gain j a * ‖z a‖ := by
  rw [diag_f, norm_mul, norm_zpow, Complex.norm_ofNat]

lemma gain_le (j : Fin d → ℤ) (b : ℤ) (h : ∀ i, |j i| ≤ b) (a : Axis d) :
    gain j a ≤ b := by
  cases a with
  | inl i => exact (le_abs_self _).trans (h i)
  | inr i => exact (neg_le_abs _).trans (h i)

lemma drained_f (h : ℕ) (s : Stacks d) (g : Drivers d) (z : Pairs d ℂ) (a : Axis d) :
    (drained K n h s g).f z a =
      (CB.diag (g.expo h)).f z a + (after K n h s g a : ℂ) := rfl

lemma Drivers.expo_le (g : Drivers d) (h : ℕ) (i : Fin d) :
    |g.expo h i| ≤ k * (h : ℤ) := by
  have hh : 0 ≤ k * (h : ℤ) := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  unfold expo
  split <;> simp only [abs_zero, abs_neg, abs_of_nonneg hh, le_refl, hh]

lemma two_gain_le (g : Drivers d) (h : ℕ) (a : Axis d) :
    (2 : ℝ) ^ gain (g.expo h) a ≤ radix ^ h := by
  rw [radix_cast, ← pow_mul, ← zpow_natCast, Int.natCast_mul]
  exact zpow_le_zpow_right₀ (by est) (gain_le _ _ (g.expo_le h) a)

lemma drained_le (h : ℕ) (s : Stacks d) (g : Drivers d) {z : Pairs d ℂ}
    (hz : z ∈ box K n (fun _ => h)) : ‖(drained K n h s g).f z‖ ≤ K.tablet n := by
  refine (pi_norm_le_iff_of_nonneg (K.tablet_pos n).le).mpr fun a => ?_
  have hz' := hz a
  change ‖z a‖ ≤ K.tablet n / (8 * radix ^ h) at hz'
  rw [drained_f]
  refine (norm_add_le ..).trans ?_
  rw [diag_norm, Complex.norm_real, Real.norm_eq_abs]
  est [after_le K n h s g a, hz', one_le_radix_pow h, two_gain_le g h a]

end CD
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-! ## Closure rules -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open NC Filter
variable {α : Type*} {m : Mode} {C : Ctx α} (K : Knobs)
variable {f : Filter α} {u n x y i : α → ℕ}

namespace CD

@[nc] lemma runs_top (hx : Runs m C x) :
    Runs m C (fun a => top (x a)) := by
  unfold top
  nc

@[nc] lemma runs_tail (hx : Runs m C x) :
    Runs m C (fun a => tail (x a)) := by
  unfold tail
  nc

@[nc] lemma runs_push (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => push (x a) (y a)) := by
  unfold push
  nc

@[nc] lemma runs_join (hn : Runs m C n) (pn : C.Poly n) (hx : Runs m C x) (hy : Runs m C y) :
    Runs m C (fun a => join (n a) (x a) (y a)) := by
  unfold join
  nc

private lemma digit_high (n x : ℕ) {j : ℕ} (h : x.size < j) : digit n x j = 0 := by
  unfold digit
  rcases n with _ | _ | n
  · rw [zero_pow (by omega), Nat.div_zero, Nat.zero_mod]
  · rw [Nat.mod_one]
  rw [Nat.div_eq_of_lt, Nat.zero_mod]
  exact (Nat.size_le.mp h.le).trans_le (Nat.pow_le_pow_left (by omega) _)

@[nc] lemma runs_digit (hn : Runs m C n) (hx : Runs m C x) (hi : Runs m C i) :
    Runs m C (fun a => digit (n a) (x a) (i a)) := by
  have he : (fun a => digit (n a) (x a) (i a)) =
      (fun a => digit (n a) (x a) (min (i a) ((x a).size + 1))) := by
    funext a
    rcases le_total (i a) ((x a).size + 1) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, digit_high _ _ h, digit_high _ _ (Nat.lt_succ_self _)]
  rw [he]
  unfold digit
  nc [show C.Poly (fun a => min (i a) ((x a).size + 1)) from
    hx.polySize.succ.mono (.of_forall fun _ => min_le_right ..)]

@[nc] lemma runs_cut (hn : Runs m C n) (hx : Runs m C x) :
    Runs m C (fun a => cut (n a) (x a)) := by
  simp only [cut, alphabet_pow]
  exact hx.low ((Runs.const _).mul hn)

@[nc] lemma runs_drop (hn : Runs m C n) (hx : Runs m C x) :
    Runs m C (fun a => drop (n a) (x a)) := by
  simp only [drop, alphabet_pow]
  exact hx.div_two_pow ((Runs.const _).mul hn)

attribute [local nc] IsPoly.sub in
@[nc] lemma runs_big {z : α → ℕ → ℕ}
    (hx : Runs m C x) (hn : Runs m C n) (pn : C.Poly n) (hz : Each m C n z) :
    Runs m C (fun a => big (x a) (n a) (z a)) := by
  unfold big
  nc

@[nc] lemma runs_numer (hn : Runs m C n) (pn : C.Poly n) (hx : Runs m C x) :
    Runs m C (fun a => numer (n a) (x a)) := by
  unfold numer
  nc

@[nc] lemma runs_denumer (hn : Runs m C n) (pn : C.Poly n) (hx : Runs m C x) :
    Runs m C (fun a => denumer (n a) (x a)) := by
  unfold denumer
  nc

@[nc] lemma runs_rev (hn : Runs m C n) (pn : C.Poly n) (hx : Runs m C x) :
    Runs m C (fun a => rev (n a) (x a)) := by
  unfold rev
  nc

@[nc] lemma runsQ_center (hn : Runs m C n) (pn : C.Poly n) (hx : Runs m C x) :
    RunsQ m C (fun a => center (n a) (x a)) := by
  simp only [center_eq]
  nc

@[nc] lemma runsR_center (hn : Runs m C n) (pn : C.Poly n) (hx : Runs m C x) :
    RunsR m C (fun a => center (n a) (x a)) :=
  (runsQ_center hn pn hx).runsR

@[nc] lemma runsQ_revCenter (hn : Runs m C n) (pn : C.Poly n) (hx : Runs m C x) :
    RunsQ m C (fun a => revCenter (n a) (x a)) := by
  simp only [revCenter_eq]
  nc

@[nc] lemma runsR_revCenter (hn : Runs m C n) (pn : C.Poly n) (hx : Runs m C x) :
    RunsR m C (fun a => revCenter (n a) (x a)) :=
  (runsQ_revCenter hn pn hx).runsR

@[nc] lemma runs_tabBits (hn : Runs m C n) :
    Runs m C (fun a => Knobs.tabBits K (n a)) := by
  unfold Knobs.tabBits
  nc

@[nc] lemma poly_tabBits (pn : IsPoly f u n) :
    IsPoly f u (fun a => Knobs.tabBits K (n a)) := by
  unfold Knobs.tabBits
  nc

@[nc] lemma runsQ_tablet (hn : Runs m C n) (pn : C.Poly n) :
    RunsQ m C (fun a => Knobs.tablet K (n a)) := by
  unfold Knobs.tablet
  nc

@[nc] lemma runsR_tablet (hn : Runs m C n) (pn : C.Poly n) :
    RunsR m C (fun a => Knobs.tablet K (n a)) :=
  (runsQ_tablet K hn pn).runsR

@[nc] lemma runsQ_room (hn : Runs m C n) (pn : C.Poly n) (hx : Runs m C x) (px : C.Poly x) :
    RunsQ m C (fun a => room K (n a) (x a)) := by
  unfold room
  nc

@[nc] lemma runsR_room (hn : Runs m C n) (pn : C.Poly n) (hx : Runs m C x) (px : C.Poly x) :
    RunsR m C (fun a => room K (n a) (x a)) :=
  (runsQ_room K hn pn hx px).runsR

variable {d : ℕ} {s : α → Stacks d} {l : α → Lens d} {g : α → Drivers d}
  {j : α → Axis d} {h : α → ℕ}

@[nc] lemma runs_selected (hg : Runs m C g) :
    Runs m C (fun a => Drivers.selected (g a)) :=
  hg.finite _

@[nc] lemma runsR_anchors (hn : Runs m C n) (pn : C.Poly n) (hl : Runs m C l)
    (pl : ∀ i, C.Poly (fun a => l a i)) (hs : Runs m C s) :
    RunsR m C (fun a => anchors K (n a) (l a) (s a)) := by
  unfold anchors
  nc

@[nc] lemma runs_place (hn : Runs m C n) (pn : C.Poly n) (hl : Runs m C l)
    (pl : ∀ i, C.Poly (fun a => l a i)) (hs : Runs m C s) :
    RunsLift m C (fun a => place K (n a) (l a) (s a)) := by
  unfold place
  nc

@[nc] lemma runsQ_after (hn : Runs m C n) (pn : C.Poly n) (hh : Runs m C h) (ph : C.Poly h)
    (hs : Runs m C s) (hg : Runs m C g) (hj : Runs m C j) :
    RunsQ m C (fun a => after K (n a) (h a) (s a) (g a) (j a)) := by
  unfold after
  simp only [Bool.cond_eq_ite]
  nc

@[nc] lemma runsR_after (hn : Runs m C n) (pn : C.Poly n) (hh : Runs m C h) (ph : C.Poly h)
    (hs : Runs m C s) (hg : Runs m C g) :
    RunsR m C (fun a => after K (n a) (h a) (s a) (g a)) := by
  apply RunsR.pi
  intro j
  exact (runsQ_after K hn pn hh ph hs hg (.const j)).runsR

@[nc] lemma runs_expo (hg : Runs m C g) (hh : Runs m C h) :
    Runs m C (fun a => (g a).expo (h a)) := by
  apply hg.finite_bind (g := fun a g => g.expo (h a))
  intro g
  apply Runs.pi
  intro j
  unfold Drivers.expo
  rcases g j with (_ | (_ | _)) <;> dsimp <;> nc

@[nc] lemma poly_expo (ph : IsPoly f u h) (v : α → Fin d) :
    IsPoly f u (fun a => ((g a).expo (h a) (v a)).natAbs) := by
  refine ((IsPoly.const k).mul ph).mono (.of_forall fun a => ?_)
  rw [← Int.ofNat_le, Int.natCast_mul, Int.natCast_natAbs]
  exact Drivers.expo_le ..

@[nc] lemma runs_drained (hn : Runs m C n) (pn : C.Poly n) (hh : Runs m C h) (ph : C.Poly h)
    (hs : Runs m C s) (hg : Runs m C g) :
    RunsLift m C (fun a => drained K (n a) (h a) (s a) (g a)) := by
  unfold drained
  nc

end CD

namespace CK

@[nc] lemma runs_trim (hn : Runs m C n) :
    Runs m C (fun a => trim K (n a)) := by
  unfold trim
  nc

@[nc] lemma poly_trim (pn : IsPoly f u n) :
    IsPoly f u (fun a => trim K (n a)) := by
  unfold trim
  nc

@[nc] lemma runs_depth (hn : Runs m C n) :
    Runs m C (fun a => depth K (n a)) := by
  unfold depth
  nc

@[nc] lemma poly_depth (pn : IsPoly f u n) :
    IsPoly f u (fun a => depth K (n a)) := by
  unfold depth
  nc

@[nc] lemma runs_capacity (hn : Runs m C n) :
    Runs m C (fun a => capacity K (n a)) := by
  unfold capacity
  nc

@[nc] lemma poly_capacity (pn : IsPoly f u n) :
    IsPoly f u (fun a => capacity K (n a)) := by
  unfold capacity
  nc

@[nc] lemma runs_unitD (hn : Runs m C n) :
    Runs m C (fun a => unitD K (n a)) := by
  unfold unitD
  nc

@[nc] lemma poly_unitD (pn : IsPoly f u n) :
    IsPoly f u (fun a => unitD K (n a)) := by
  unfold unitD
  nc

@[nc] lemma runs_unitB (hn : Runs m C n) :
    Runs m C (fun a => unitB K (n a)) := by
  unfold unitB
  nc

@[nc] lemma poly_unitB (pn : IsPoly f u n) :
    IsPoly f u (fun a => unitB K (n a)) := by
  unfold unitB
  nc

variable {D : Dim} {s : α → Setting D}
  {w : α → Bool → ℕ} {q : α → Bool} {W : α → Bool → Fin D.d → ℕ}
  {ss : α → CD.Stacks D.d} {h : α → Header D}

@[nc] lemma runs_stripe (hn : Runs m C n) (pn : C.Poly n) (hs : Runs m C s) :
    Runs m C (fun a => stripe K (n a) (s a)) := by
  unfold stripe qWord pWord msb massCol
  nc

@[nc] lemma runs_getMass (hn : Runs m C n) (pn : C.Poly n) (hw : Runs m C w) (hq : Runs m C q) :
    Runs m C (fun a => getMass K (n a) (w a) (q a)) := by
  unfold getMass source
  nc

@[nc] lemma runs_unpack (hn : Runs m C n) (pn : C.Poly n) (hh : Runs m C h) (hW : Runs m C W) :
    Runs m C (fun a => unpack K (n a) (h a) (W a)) := by
  unfold unpack yawLane
  nc

@[nc] lemma runs_layout (hn : Runs m C n) (pn : C.Poly n) (hs : Runs m C s) :
    Runs m C (fun a => layout K (n a) (s a)) := by
  apply Runs.pi
  intro j
  cases j <;> simp only [layout] <;> nc

@[nc] lemma runs_recover (hn : Runs m C n) (pn : C.Poly n) (hh : Runs m C h) (hss : Runs m C ss) :
    Runs m C (fun a => recover K (n a) (h a) (ss a)) := by
  unfold recover
  nc

end CK
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Tablet routine preliminaries

Standard size discipline (`Large` supplies `nc` with the size), bounds on
tablet units and available exponents in a format, sizes and lengths in
the static routines.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CD
open CB NC Filter

variable {α β : Type} {C : Ctx α} {D : Ctx β} {n : α → ℕ}

attribute [nc_pred] Large

namespace Large

lemma eq (h : Large C n) : n = C.n := funext h.1

lemma tendsto (h : Large C n) : Tendsto n C.l atTop := h.2

lemma eventually (h : Large C n) {p : ℕ → Prop} (hx : ∀ᶠ i in atTop, p i) :
    ∀ᶠ a in C.l, p (n a) :=
  h.2.eventually hx

@[nc_forward] lemma lift {p} (h : Large C n) (e : Ext C D p) :
    Large D (fun b => n (p b)) :=
  ⟨fun b => (h.1 _).trans (e.n b), h.2.comp e.tendsto⟩

@[nc_via] lemma runs {m} (h : Large C n) : Runs m C n := h.eq.symm ▸ Runs.n

@[nc_via] lemma poly (h : Large C n) : C.Poly n := h.eq.symm ▸ IsPoly.self

end Large

variable {d : ℕ} {A : Alphabet d} (E : Engine A) (K : Knobs)

/-- The format as a function of size. -/
abbrev fmt (n : ℕ) := E.fmt (K.width n)

lemma rate_shift {f : Filter α} : RateBound f n (E.a * K.ν) (fun a => (fmt E K (n a)).shift) :=
  K.rate_width.nsmul E.a

/-- Enough separation of tablet and header scales. -/
structure Ready : Prop where
  pos : 1 ≤ E.a
  sep : 6 * (E.a * K.ν) < 0.00001 * K.A

variable {E K}

lemma eventually_ready (h : E.Spec) : ∀ᶠ K in hierarchy, Ready E K := by
  have hpos := h.a
  filter_upwards [show ∀ᶠ K in hierarchy, 6 * ((E.a : ℝ) * K.ν) < 0.00001 * K.A from by knobs] with K hk
  exact ⟨(by decide : 1 ≤ 2).trans hpos, hk⟩

namespace Ready

lemma width_le_shift (h : Ready E K) (i : ℕ) :
    K.width i ≤ (fmt E K i).shift :=
  Nat.le_mul_of_pos_left _ h.pos

lemma tendsto_shift (h : Ready E K) : Tendsto (fun n => (fmt E K n).shift) atTop atTop :=
  tendsto_atTop_mono h.width_le_shift K.tendsto_width

lemma tabBits (h : Ready E K) (c : ℕ) :
    ∀ᶠ i in atTop, 6 * (fmt E K i).shift + c ≤ K.tabBits i := by
  have hs := ((rate_shift E K (f := atTop) (n := fun i => i)).nsmul 6).add_zero
    (RateBound.const c)
  rw [Nat.cast_ofNat] at hs
  filter_upwards [hs.eventually_lt_mul tendsto_id h.sep] with i hi
  exact Nat.cast_le.mp (hi.le.trans (Nat.le_ceil _))

lemma tablet (h : Ready E K) (c : ℝ) :
    ∀ᶠ i in atTop, c * K.tablet i ≤ (fmt E K i).unit ^ 3 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (show (1 : ℝ) < 2 from one_lt_two)
  filter_upwards [h.tabBits n] with i hi
  rw [Format.unit, Knobs.tablet, inv_pow, ← pow_mul, mul_right_comm (2 : ℕ)]
  have hi' := pow_le_pow_right₀ (by est : (1 : ℝ) ≤ 2) hi
  rw [pow_add] at hi'
  change _ ≤ ((2 : ℝ) ^ (6 * (fmt E K i).shift))⁻¹
  est [hn, hi', pow_pos (by est : (0 : ℝ) < 2) (6 * (fmt E K i).shift),
    pow_pos (by est : (0 : ℝ) < 2) (K.tabBits i)]

lemma tablet_eps (h : Ready E K) (c : ℝ) :
    ∀ᶠ i in atTop, c * K.tablet i ≤ (fmt E K i).eps := by
  filter_upwards [h.tablet c] with i hi
  est [hi, (fmt E K i).unit_pos, (fmt E K i).unit_le, (fmt E K i).eps_le_one]

end Ready

lemma width_multiple (K : Knobs) (c : ℕ) : ∃ R : ℕ, ∀ i, c * i ≤ R * K.width i := by
  obtain ⟨R, hR⟩ := exists_nat_ge (c / K.ν)
  refine ⟨R, fun i => ?_⟩
  have : (c : ℝ) * i ≤ R * (K.width i : ℝ) := by
    have : K.ν * i ≤ (K.width i : ℝ) := Nat.le_ceil _
    est [this, hR, show 0 < K.ν from by positivity]
  exact_mod_cast this

lemma width_sq (K : Knobs) (c : ℕ) :
    ∀ᶠ i in atTop, c * i ≤ K.width i ^ 2 := by
  obtain ⟨R, hR⟩ := width_multiple K c
  filter_upwards [K.tendsto_width.eventually (eventually_ge_atTop R)] with i hi
  rw [sq]
  exact (hR i).trans (Nat.mul_le_mul_right _ hi)

lemma Ready.multiple (h : Ready E K) (c : ℕ) :
    ∃ R : ℕ, ∀ i, c * i ≤ R * (fmt E K i).shift := by
  obtain ⟨R, hR⟩ := width_multiple K c
  exact ⟨R, fun i => (hR i).trans (Nat.mul_le_mul_left _ (h.width_le_shift i))⟩

lemma tabBits_le (K : Knobs) (i : ℕ) : K.tabBits i ≤ i := by
  apply Nat.ceil_le.mpr
  est [show K.A ≤ 1 from K.lo_le_one _]

variable (K E)

lemma qLen_pos (i : ℕ) : 0 < qLen K i := Nat.two_pow_pos _
lemma drainLen_pos (i : ℕ) : 0 < drainLen K i := Nat.two_pow_pos _

lemma rate_qLen {f : Filter α} :
    RateBound f n (K.lo 32970) (fun a => (qLen K (n a)).size) :=
  (RateBound.ceil_mul (by positivity)).size_two_pow

lemma rate_drainLen {f : Filter α} :
    RateBound f n (K.lo 32950) (fun a => (drainLen K (n a)).size) :=
  (RateBound.ceil_mul (by positivity)).size_two_pow

variable {m : Mode} {f : Filter α} {u : α → ℕ}

@[nc] lemma runs_fmt (hn : Runs m C n) :
    Runs m C (fun a => fmt E K (n a)) := by
  unfold fmt
  nc

@[nc] lemma runs_cap (hn : Runs m C n) :
    Runs m C (fun a => cap K (n a)) := by
  unfold cap
  nc

@[nc] lemma poly_cap (pn : IsPoly f u n) :
    IsPoly f u (fun a => cap K (n a)) := by
  exact ((IsPoly.const _).mul (K.poly_width pn)).div _

@[nc] lemma runs_qLen (hn : Runs m C n) (pn : C.Poly n) :
    Runs m C (fun a => qLen K (n a)) := by
  unfold qLen
  nc

@[nc] lemma runs_drainLen (hn : Runs m C n) (pn : C.Poly n) :
    Runs m C (fun a => drainLen K (n a)) := by
  unfold drainLen
  nc

@[nc] lemma poly_shift (hn : IsPoly f u n) :
    IsPoly f u (fun a => (E.fmt (n a)).shift) :=
  (IsPoly.const _).mul hn

@[nc] lemma poly_fmtWidth (hn : IsPoly f u n) :
    IsPoly f u (fun a => (E.fmt (n a)).width) := hn

lemma cap_le_width (i : ℕ) : cap K i ≤ K.width i := by
  rw [cap]
  omega

lemma tendsto_cap : Tendsto (cap K) atTop atTop := by
  refine tendsto_atTop.mpr fun i => ?_
  filter_upwards [K.tendsto_width.eventually (eventually_ge_atTop (2 * i))] with j hj
  show i ≤ 2 * K.width j / 3
  omega

lemma testBit_blank (t x i : ℕ) : (blank t x).testBit i = if i = t then false else x.testBit i := by
  rw [blank, Rev.testBit_toggle]
  split
  · subst i; simp
  · rw [decide_eq_false (by assumption), Bool.and_false, Bool.xor_false]

lemma size_blank (t x : ℕ) : (blank t x).size ≤ x.size := by
  rw [Nat.size_le]
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_blank, testBit_of_size_le hi, ite_self]

@[nc] lemma runs_blank {t x : α → ℕ} (ht : Runs m C t) (hx : Runs m C x) :
    Runs m C (fun a => blank (t a) (x a)) := by
  refine Runs.of_testBit (hx.small.mono (.of_forall fun a => size_blank (t a) (x a))) ?_
  intro β D p e i hi _
  simp only [code_nat, testBit_blank]
  nc

end OAI.MathematicalPhysics.NewtonianGravity.Three.CD
