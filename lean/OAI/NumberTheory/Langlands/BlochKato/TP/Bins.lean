module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Bin thresholds and quadratic height separation

Real arithmetic for the Y independence argument. For a unit cube divided
into short bins, take each coordinate and bin. Compare that bin with the
union of those at least two steps higher. Translating far in
the coordinate, their quadratic heights have separated ranges.
Similarly those at least two steps lower (translate opposite).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Bins

/-- Bin scale for resolution parameter `g`. -/
def width (g : ℕ) : ℝ := 1 / (2 * g)

def bin (g : ℕ) (x : ℝ) : ℤ := ⌊x / width g⌋

def thresholds (g : ℕ) : Finset ℤ := Finset.Icc (-(2 * (g : ℤ))) (2 * (g : ℤ))

def farther (u : Bool) (m k : ℤ) : Prop :=
  if u then k + 2 ≤ m else m + 2 ≤ k

variable {g : ℕ} {x : ℝ}

theorem width_pos (hg : 0 < g) : 0 < width g :=
  one_div_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr hg))

theorem width_eq (hg : 0 < g) : 2 * g * width g = 1 :=
  mul_one_div_cancel (mul_pos (by norm_num) (Nat.cast_pos.mpr hg)).ne'

theorem bin_mem (hg : 0 < g) (hx : |x| ≤ 1) : bin g x ∈ thresholds g := by
  have hw := width_pos hg
  obtain ⟨lo, hi⟩ := abs_le.mp hx
  refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ((le_div_iff₀ hw).mpr ?_), ?_⟩
  · push_cast
    rwa [neg_mul, width_eq hg]
  · rw [← Int.lt_add_one_iff, bin, Int.floor_lt]
    apply (div_lt_iff₀ hw).mpr
    push_cast
    rw [add_mul, width_eq hg, one_mul]
    exact hi.trans_lt (lt_add_of_pos_right _ hw)

theorem interval (hg : 0 < g) (x : ℝ) :
    (bin g x : ℝ) * width g ≤ x ∧ x < ((bin g x : ℝ) + 1) * width g :=
  ⟨(le_div_iff₀ (width_pos hg)).mp (Int.floor_le _),
    (div_lt_iff₀ (width_pos hg)).mp (Int.lt_floor_add_one _)⟩

/-- Integer origin for a bin in scaled coordinates. -/
def center (g : ℕ) (r : ℝ) (k : ℤ) : ℤ :=
  ⌈(k : ℝ) * width g / r⌉

theorem recenter (hg : 0 < g) {r T : ℝ} (hr : 0 < r) (hT : 1 / 2 ≤ r * T) (t : ℤ) :
    |((t - center g r (bin g (r * t)) : ℤ) : ℝ)| < T / g := by
  let k := bin g (r * t)
  let c := center g r k
  obtain ⟨lo, hi⟩ := interval hg (r * t)
  have le : c ≤ t :=
    Int.ceil_le.mpr ((div_le_iff₀ hr).mpr (lo.trans_eq (mul_comm ..)))
  have off : r * ((t : ℝ) - c) < width g := by
    have h : (k : ℝ) * width g ≤ (c : ℝ) * r :=
      (div_le_iff₀ hr).mp (Int.le_ceil _)
    linarith
  have gp := Nat.cast_pos (α := ℝ) |>.mpr hg
  change |((t - c : ℤ) : ℝ)| < _
  rw [Int.cast_sub, abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr le))]
  apply (mul_lt_mul_iff_right₀ hr).mp
  rw [← mul_div_assoc]
  exact off.trans_le ((le_div_iff₀ gp).mpr (by linarith [width_eq hg]))

/-- Sign corresponding to side `u` (positive if lower). -/
def orient (u : Bool) (x : ℝ) : ℝ := if u then -x else x

def endpoint (g : ℕ) (u : Bool) (m : ℤ) : ℝ :=
  if u then -((m : ℝ) * width g) else ((m : ℝ) + 1) * width g

theorem near (hg : 0 < g) {m : ℤ} (hs : bin g x = m) (u : Bool) :
    orient u x ≤ endpoint g u m := by
  subst m
  cases u
  · exact (interval hg x).2.le
  · exact neg_le_neg (interval hg x).1

theorem far (hg : 0 < g) {u : Bool} {m : ℤ} (hs : farther u m (bin g x)) :
    endpoint g u m + width g ≤ orient u x := by
  obtain ⟨lo,hi⟩ := interval hg x
  cases u
  · have hs : m + 2 ≤ bin g x := hs
    have le : (m : ℝ) + 2 ≤ bin g x := by exact_mod_cast hs
    simp [endpoint,orient]
    linarith [mul_le_mul_of_nonneg_right le (width_pos hg).le]
  · have hs : bin g x + 2 ≤ m := hs
    have le : (bin g x : ℝ) + 2 ≤ m := by exact_mod_cast hs
    simp [endpoint,orient]
    linarith [mul_le_mul_of_nonneg_right le (width_pos hg).le]

variable {ι : Type} [Fintype ι]

/-- Numeric data for threshold separation in dimension `card ι`,
with required height clearance `W`. -/
structure Shift (ι : Type) [Fintype ι] (g : ℕ) (W : ℝ) where
  L : ℕ
  positive : 0 < g
  big : max W 0 < 4 * ((L : ℝ) ^ 2 - 2 * L)
  gap : W + 4 * Fintype.card ι < 8 * L * width g

theorem Shift.exists (hg : 0 < g) (W : ℝ) : Nonempty (Shift ι g W) := by
  let T := (W + 4 * Fintype.card ι) / (8 * width g)
  obtain ⟨L, hL⟩ := exists_nat_gt (max (max W 0 + 3) T)
  obtain ⟨ha, hb⟩ := max_lt_iff.mp hL
  refine ⟨⟨L, hg, ?_, ?_⟩⟩
  · have h₃ : (3 : ℝ) < L := by linarith [le_max_right W 0]
    nlinarith
  · have := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) (width_pos hg))).mp hb
    linarith

namespace Shift

variable {W : ℝ} (s : Shift ι g W)

/-- Signed translation in one coordinate. -/
def step (u : Bool) : ℤ := if u then -(s.L : ℤ) else s.L

def height [DecidableEq ι] (u : Bool) (i : ι) (x : ι → ℝ) : ℝ :=
  4 * ∑ j, (x j + if j = i then (s.step u : ℝ) else 0) ^ 2

def fee (y : ℝ) : ℝ := 4 * (Fintype.card ι + ((s.L : ℝ) ^ 2 + 2 * s.L * y))

def ceiling : ℝ := s.fee 1

def cap (u : Bool) (m : ℤ) : ℝ :=
  min s.ceiling (max 0 (s.fee (endpoint g u m)))

theorem ceiling_nonneg : 0 ≤ s.ceiling := by
  unfold ceiling fee
  exact mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _) <|
    add_nonneg (sq_nonneg _) <|
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) zero_le_one)

theorem cap_nonneg (u m) : 0 ≤ s.cap u m :=
  le_min s.ceiling_nonneg (le_max_left ..)

theorem cap_le (u m) : s.cap u m ≤ s.ceiling := min_le_left ..

variable [DecidableEq ι]

theorem height_eq (u i) (x : ι → ℝ) :
    s.height u i x = 4 * ((∑ j, x j ^ 2) + ((s.L : ℝ) ^ 2 + 2 * s.L * orient u (x i))) := by
  let K := (s.L : ℝ) ^ 2 + 2 * s.L * orient u (x i)
  have aux (j : ι) :
      (x j + if j = i then (s.step u : ℝ) else 0) ^ 2 =
      x j ^ 2 + if j = i then K else 0 := by
    split
    · subst j
      cases u <;> simp [K, orient, step] <;> ring
    · simp
  simp only [height, aux, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, K]

variable {u : Bool} {i : ι} {v : ι → ℝ} {m : ℤ}

theorem big_height (hv : ∀ j, |v j| ≤ 1) (u i) : max W 0 < s.height u i v := by
  rw [s.height_eq]
  apply s.big.trans_le
  have lo : -1 ≤ orient u (v i) := by
    cases u <;> simp [orient] <;> linarith [(abs_le.mp (hv i)).1, (abs_le.mp (hv i)).2]
  have nn : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg (by intros; exact sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) s.L)]

theorem height_le_fee (hv : ∀ j, |v j| ≤ 1) {y : ℝ} (hy : orient u (v i) ≤ y) :
    s.height u i v ≤ s.fee y := by
  have each (j) : v j ^ 2 ≤ 1 := by
    obtain ⟨lo, hi⟩ := abs_le.mp (hv j)
    nlinarith
  have sum : ∑ j, v j ^ 2 ≤ (Fintype.card ι : ℝ) := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ => each j)
  rw [height_eq, fee]
  linarith [mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) s.L)]

theorem height_le (hv : ∀ j, |v j| ≤ 1) (u i) :
    s.height u i v ≤ s.ceiling := by
  apply s.height_le_fee hv
  obtain ⟨lo, hi⟩ := abs_le.mp (hv i)
  cases u <;> simp [orient] <;> linarith

/-- Near side fits its fee cap. -/
theorem height_le_cap (hv : ∀ j, |v j| ≤ 1)
    (hs : bin g (v i) = m) : s.height u i v ≤ s.cap u m :=
  le_min (s.height_le hv ..)
    ((s.height_le_fee hv (near s.positive hs u)).trans (le_max_right ..))

/-- Far side requires more than that cap plus the global width. -/
theorem cap_lt_height (hv : ∀ j, |v j| ≤ 1)
    (hs : farther u m (bin g (v i))) :
    W + s.cap u m < s.height u i v := by
  have sc := mul_le_mul_of_nonneg_left (far s.positive hs) (Nat.cast_nonneg (α := ℝ) s.L)
  have nn : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg (by intros; exact sq_nonneg _)
  rw [add_comm, ← lt_sub_iff_add_lt, cap]
  apply (min_le_right ..).trans_lt
  refine max_lt_iff.mpr ⟨sub_pos.mpr ((le_max_left ..).trans_lt (s.big_height hv ..)), ?_⟩
  rw [height_eq, fee]
  linarith [s.gap]

end Shift

end OAI.NumberTheory.Langlands.BlochKato.TP.Bins
