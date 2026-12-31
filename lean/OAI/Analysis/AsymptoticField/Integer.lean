module

public import OAI.Analysis.AsymptoticField.Scalar
public import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.Sequence
import OAI.Analysis.AsymptoticField.Representatives
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Hyperintegers and trigonometry in Col

The hyperintegers are used for both long “finite” sums (ranges `irange`,
summation `isum`; API in ISum) and for periodicity, e.g. in the centered
residue `cbar` (regular on the open branch; see Saw) and the exact period
lattice for `wave`.

Use a subring `cInt` of `𝓡` — thus, moderate hyperintegers, as Col
points. This avoids coercions and makes it easy to allow non-integral
endpoints. Integer representatives are unique up to eventual equality.
Summation ranges are represented by sequences of finite integer intervals.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Set Filter
open scoped Topology FastCol

variable [Scale]

/-! ## The subring -/

/-- Integer representative of a Col point. -/
abbrev RepInt (I : RepresentativeSequence ℤ) (k : 𝓡) := Represents (fun i => (I i : ℝ)) k

variable {k j a b x y p : 𝓡} {I J A B : RepresentativeSequence ℤ}

theorem RepInt.add (hk : RepInt I k) (hj : RepInt J j) : RepInt (I + J) (k + j) := by
  simpa only [RepInt, Pi.add_apply, Int.cast_add] using Represents.add hk hj

theorem RepInt.neg (hk : RepInt I k) : RepInt (-I) (-k) := by
  simpa only [RepInt, Pi.neg_apply, Int.cast_neg] using Represents.neg hk

theorem RepInt.sub (hk : RepInt I k) (hj : RepInt J j) : RepInt (I - J) (k - j) := by
  simpa only [sub_eq_add_neg] using hk.add hj.neg

theorem RepInt.mul (hk : RepInt I k) (hj : RepInt J j) : RepInt (I * J) (k * j) := by
  simpa only [RepInt, Pi.mul_apply, Int.cast_mul] using Represents.mul hk hj

theorem RepInt.zero : RepInt 0 0 := by
  simp only [RepInt, Pi.zero_apply, Int.cast_zero]
  exact Represents.zero

theorem RepInt.one : RepInt 1 1 := by
  simp only [RepInt, Pi.one_apply, Int.cast_one]
  exact Represents.one

/-- The hyperintegers. -/
def cInt : Subring 𝓡 where
  carrier := {k | ∃ K : RepresentativeSequence ℤ, Represents (fun i => (K i : ℝ)) k}
  zero_mem' := ⟨_, RepInt.zero⟩
  one_mem' := ⟨_, RepInt.one⟩
  add_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, RepInt.add h g⟩
  neg_mem' := by rintro _ ⟨_, h⟩; exact ⟨_, RepInt.neg h⟩
  mul_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, RepInt.mul h g⟩

theorem RepInt.mem (h : RepInt I k) : k ∈ cInt := ⟨_, h⟩

theorem mem_cInt_iff : k ∈ cInt ↔ ∃ I, RepInt I k := Iff.rfl

theorem RepInt.lt_iff (hk : RepInt I k) (hj : RepInt J j) :
    k < j ↔ Ev i, I i < J i := by
  constructor
  · simpa only [Int.cast_lt] using fun h => Represents.lt hk hj h
  intro h
  apply lt_of_lt_of_le (lt_add_one _)
  apply Represents.le (hk.add RepInt.one) hj
  internal i
  rw [Int.cast_le]
  exact h

theorem RepInt.le_iff (hk : RepInt I k) (hj : RepInt J j) :
    k ≤ j ↔ Ev i, I i ≤ J i := by
  simp only [← not_lt, hj.lt_iff hk, holds_not]

theorem RepInt.eq_iff (hk : RepInt I k) (hj : RepInt J j) :
    k = j ↔ Ev i, I i = J i := by
  simp only [le_antisymm_iff, hk.le_iff hj, hj.le_iff hk, holds_and]

theorem cInt_succ_le_iff (hk : k ∈ cInt) (hj : j ∈ cInt) :
    k + 1 ≤ j ↔ k < j := by
  obtain ⟨I, hk⟩ := mem_cInt_iff.mp hk
  obtain ⟨J, hj⟩ := mem_cInt_iff.mp hj
  simp [(hk.add RepInt.one).le_iff hj, hk.lt_iff hj]

theorem cInt_lt_succ_iff (hk : k ∈ cInt) (hj : j ∈ cInt) :
    k < j + 1 ↔ k ≤ j := by simp only [← not_le, cInt_succ_le_iff hj hk, not_not]

theorem cInt_fin (hk : k ∈ cInt) {n : ℕ} (lo : 0 ≤ k) (hi : k < n) :
    ∃ i : Fin n, (i.val : 𝓡) = k := by
  induction n with
  | zero =>
    rw [Nat.cast_zero] at hi
    exact (hi.not_ge lo).elim
  | succ n ih =>
    rw [Nat.cast_succ, cInt_lt_succ_iff hk (natCast_mem _ _)] at hi
    rcases hi.eq_or_lt with e | h
    · exact ⟨Fin.last n, e.symm⟩
    · obtain ⟨i, e⟩ := ih h
      exact ⟨i.castSucc, e⟩

theorem cInt_standard (hk : k ∈ cInt) {n : ℕ} (h : |k| ≤ n) :
    ∃ m : ℤ, k = m := by
  have h' := abs_le.mp h
  rcases le_total 0 k with l | l
  · obtain ⟨i, e⟩ := cInt_fin hk (n := n + 1) l (by simpa using h'.2.trans_lt (lt_add_one _))
    exact ⟨i.val, by simpa using e.symm⟩
  · obtain ⟨i, e⟩ := cInt_fin (neg_mem hk) (n := n + 1) (neg_nonneg.mpr l)
      (by simpa using (neg_le.mp h'.1).trans_lt (lt_add_one _))
    exact ⟨-(i.val : ℤ), by simp [e]⟩

theorem one_le_int (hx : x ∈ cInt) (hp : 0 < x) : 1 ≤ x := by
  simpa using (cInt_succ_le_iff cInt.zero_mem hx).mpr hp

theorem one_le_abs_int (hx : x ∈ cInt) (hne : x ≠ 0) : 1 ≤ |x| :=
  one_le_int (by rcases abs_choice x with e | e <;> simpa [e]) (abs_pos.mpr hne)

theorem one_le_norm_int (hx : x ∈ cInt) (hne : x ≠ 0) : 1 ≤ ‖x‖ := by
  simpa only [norm_one, norm_abs_eq_norm] using norm_mono zero_le_one (one_le_abs_int hx hne)

theorem cInt_eq_zero (hx : x ∈ cInt) (h : |x| < 1) : x = 0 := by
  by_contra hne
  exact h.not_ge (one_le_abs_int hx hne)

theorem cInt_eq (hx : x ∈ cInt) (hy : y ∈ cInt) (h : |x - y| < 1) : x = y :=
  sub_eq_zero.mp (cInt_eq_zero (sub_mem hx hy) h)

/-! ## Rounding -/

/-- Taking the floor of representatives gives the right floor or,
at a cut point, possibly its predecessor. -/
theorem Represents.floor {X : RepresentativeSequence ℝ} {x : 𝓡} (hx : Represents X x) :
    ∃ k, RepInt (fun i => ⌊X i⌋) k ∧ x ∈ Set.Icc k (k + 1) := by
  obtain ⟨k, ⟨lo, hi⟩, hk⟩ := (hx.sub Represents.one).capture_Icc hx
    (x := fun i => (⌊X i⌋ : ℝ)) (holds_of_all fun _ =>
      ⟨sub_le_iff_le_add.mpr (Int.lt_floor_add_one _).le, Int.floor_le _⟩)
  exact ⟨k, hk, hi, sub_le_iff_le_add.mp lo⟩

/-- Unambiguous nearest-integer rounding descends. -/
theorem repInt_round_near {x : RepresentativeSequence ℝ} {a : 𝓡} (hx : Represents x a)
    (hk : k ∈ cInt) (h : |a - k| < 1 / 2) :
    RepInt (fun i => ⌊x i + (1 : ℝ) / 2⌋) k := by
  obtain ⟨j, hj, lo, hi⟩ := (hx.add (Represents.one.div (Represents.ofNat 2) two_ne_zero)).floor
  have e : j = k := cInt_eq hj.mem hk (abs_lt.mpr (by
    rw [abs_lt] at h; constructor <;> linarith))
  exact e ▸ hj

/-- Rounding a representative of a hyperinteger to its nearest integer
gives an integer representative. -/
theorem repInt_round {x : RepresentativeSequence ℝ} (hx : Represents x k) (hk : k ∈ cInt) :
    RepInt (fun i => ⌊x i + (1 : ℝ) / 2⌋) k :=
  repInt_round_near hx hk (by rw [sub_self, abs_zero]; exact one_half_pos)

/-- Floor as a hyperinteger (not a standard integer). -/
def cfloor (x : 𝓡) := Classical.epsilon fun k => k ∈ cInt ∧ k ≤ x ∧ x < k + 1

private theorem cfloor_spec (x : 𝓡) :
    cfloor x ∈ cInt ∧ cfloor x ≤ x ∧ x < cfloor x + 1 := by
  unfold cfloor
  apply Classical.epsilon_spec (p := fun k => k ∈ cInt ∧ k ≤ x ∧ x < k + 1)
  obtain ⟨X, hx⟩ := exists_represents x
  obtain ⟨k, hk, h₁, h₂⟩ := hx.floor
  rcases h₂.eq_or_lt with he | h
  · rw [he]
    exact ⟨_, (hk.add RepInt.one).mem, le_rfl, lt_add_one _⟩
  · exact ⟨k, hk.mem, h₁, h⟩

@[simp] theorem cfloor_mem (x : 𝓡) : cfloor x ∈ cInt := (cfloor_spec x).1
theorem cfloor_le (x : 𝓡) : cfloor x ≤ x := (cfloor_spec x).2.1
theorem lt_cfloor_add_one (x : 𝓡) : x < cfloor x + 1 := (cfloor_spec x).2.2

theorem le_cfloor (hk : k ∈ cInt) : k ≤ cfloor x ↔ k ≤ x :=
  ⟨fun h => h.trans (cfloor_le x), fun h =>
    (cInt_lt_succ_iff hk (cfloor_mem x)).mp (h.trans_lt (lt_cfloor_add_one x))⟩

theorem cfloor_eq_self (hk : k ∈ cInt) : cfloor k = k :=
  le_antisymm (cfloor_le k) ((le_cfloor hk).mpr le_rfl)

theorem cfloor_eq_of_Ico {k x : 𝓡} (hk : k ∈ cInt) (h : x ∈ Set.Ico k (k + 1)) :
    cfloor x = k :=
  le_antisymm ((cInt_lt_succ_iff (cfloor_mem x) hk).mp <| (cfloor_le x).trans_lt h.2)
    ((le_cfloor hk).mpr h.1)

theorem sub_cfloor_mem (x : 𝓡) : x - cfloor x ∈ Set.Ico 0 1 :=
  ⟨sub_nonneg.mpr (cfloor_le x), sub_lt_iff_lt_add'.mpr (lt_cfloor_add_one x)⟩

def cceil (x : 𝓡) := -cfloor (-x)

@[simp] theorem cceil_mem (x : 𝓡) : cceil x ∈ cInt := neg_mem (cfloor_mem _)
theorem le_cceil (x : 𝓡) : x ≤ cceil x := le_neg.mpr (cfloor_le _)
theorem cceil_lt_add_one (x : 𝓡) : cceil x < x + 1 := by
  unfold cceil; linarith [lt_cfloor_add_one (-x)]

theorem cceil_le (hk : k ∈ cInt) : cceil x ≤ k ↔ x ≤ k := by
  rw [cceil, neg_le, le_cfloor (neg_mem hk), neg_le_neg_iff]

theorem cceil_eq_self (hk : k ∈ cInt) : cceil k = k :=
  le_antisymm ((cceil_le hk).mpr le_rfl) (le_cceil k)

theorem norm_cceil_eq (hx : 0 ≤ x) (hn : 1 ≤ ‖x‖) :
    ‖cceil x‖ = ‖x‖ := by
  refine le_antisymm ?_ (norm_mono hx (le_cceil x))
  exact (norm_mono (hx.trans (le_cceil x)) (cceil_lt_add_one x).le).trans
    ((IsUltrametricDist.norm_add_le_max ..).trans (by simpa))

theorem exists_int_norm (r : ℝ) (hr : 1 ≤ r) :
    ∃ k ∈ cInt, 0 < k ∧ ‖k‖ = r := by
  let x := cpowN (Real.log r)
  have hx : 0 < x := cpowN_pos _
  have e : ‖x‖ = r := norm_cpowN_log (zero_lt_one.trans_le hr)
  exact ⟨cceil x, cceil_mem _, hx.trans_le (le_cceil x),
    (norm_cceil_eq hx.le (hr.trans_eq e.symm)).trans e⟩

/-! ## Summation -/

/-- Hyperfinite (closed) summation range. -/
def irange (a b : 𝓡) : Set 𝓡 := {k | k ∈ cInt ∧ a ≤ k ∧ k ≤ b}

theorem mem_irange {a b k : 𝓡} :
    k ∈ irange a b ↔ k ∈ cInt ∧ a ≤ k ∧ k ≤ b := Iff.rfl

@[simp] theorem irange_round (a b : 𝓡) : irange (cceil a) (cfloor b) = irange a b := by
  ext k
  simp only [mem_irange]
  exact and_congr_right fun hk => by rw [le_cfloor hk, cceil_le hk]

theorem mem_irange_iff_ev (ha : RepInt A (cceil a)) (hb : RepInt B (cfloor b)) (hk : RepInt I k) :
    k ∈ irange a b ↔ Ev i, I i ∈ Finset.Icc (A i) (B i) := by
  simp only [mem_irange, hk.mem, true_and, Finset.mem_Icc]
  rw [← cceil_le hk.mem, ← le_cfloor hk.mem, ha.le_iff hk, hk.le_iff hb, holds_and]

theorem exists_mem_irange (ha : RepInt A (cceil a)) (hb : RepInt B (cfloor b))
    (hi : Ev i, I i ∈ Finset.Icc (A i) (B i)) :
    ∃ k ∈ irange a b, RepInt I k := by
  obtain ⟨k, _, hk⟩ := ha.capture_Icc hb (x := fun i => (I i : ℝ)) (by
    simpa only [mem_Icc, Int.cast_le, ← Finset.mem_Icc])
  exact ⟨k, (mem_irange_iff_ev ha hb hk).mpr hi, hk⟩

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [AddCommGroup E]

/-- The hyperfinite sum of f, specified by a nearly-internal primitive. -/
def HasISum (a b : 𝓡) (f : 𝓡 → E) (s : E) : Prop :=
  ∃ F : 𝓡 → E, NearlyInternalOn F (irange (cceil a) (cfloor b + 1)) ∧
    (∀ k ∈ irange a b, F (k + 1) - F k = f k) ∧
    F (max (cfloor b + 1) (cceil a)) - F (cceil a) = s

/-- Hyperfinite sum, endpoints may be nonintegral; the specification
`HasISum` pins it down on near-internal families in suitable spaces (see ISum). -/
def isum (a b : 𝓡) (f : 𝓡 → E) : E := Classical.epsilon (HasISum a b f)
end

/-! ## Division with remainder -/

variable {n : 𝓡}

/-- Hyperinteger quotient: for a positive divisor,
the remainder `irem` lies in the half-open interval. -/
def iquot (k n : 𝓡) : 𝓡 := cfloor (k / n)

def irem (k n : 𝓡) : 𝓡 := k - iquot k n * n

@[simp] theorem iquot_mem (k n : 𝓡) : iquot k n ∈ cInt := cfloor_mem _

theorem irem_mem (hk : k ∈ cInt) (hn : n ∈ cInt) : irem k n ∈ cInt :=
  sub_mem hk (mul_mem (iquot_mem _ _) hn)

@[simp] theorem iquot_mul_add_irem (k n : 𝓡) : iquot k n * n + irem k n = k :=
  add_sub_cancel _ _

theorem le_iquot {j : 𝓡} (hj : j ∈ cInt) (hn : 0 < n) :
    j ≤ iquot k n ↔ j * n ≤ k :=
  (le_cfloor hj).trans (le_div_iff₀ hn)

theorem iquot_lt {j : 𝓡} (hj : j ∈ cInt) (hn : 0 < n) :
    iquot k n < j ↔ k < j * n := by
  rw [← not_le, le_iquot hj hn, not_le]

theorem iquot_eq {j : 𝓡} (hj : j ∈ cInt) (hn : 0 < n) :
    iquot k n = j ↔ j * n ≤ k ∧ k < (j + 1) * n := by
  rw [← le_iquot hj hn, ← iquot_lt (add_mem hj (one_mem _)) hn,
    cInt_lt_succ_iff (iquot_mem _ _) hj, ← le_antisymm_iff, eq_comm]

theorem iquot_sub_eq (hk : k ∈ cInt) (hp : 0 < p) :
    iquot (x - a) p = k ↔ x - k * p ∈ Ico a (a + p) := by
  rw [iquot_eq hk hp, mem_Ico, le_sub_comm, sub_lt_iff_lt_add', sub_lt_iff_lt_add',
    add_one_mul, add_left_comm]

theorem sub_iquot_mul_mem (hp : 0 < p) (x a : 𝓡) :
    x - iquot (x - a) p * p ∈ Ico a (a + p) :=
  (iquot_sub_eq (iquot_mem _ _) hp).mp rfl

theorem irem_mem_Ico (hp : 0 < p) (x : 𝓡) : irem x p ∈ Ico 0 p := by
  simpa only [irem, sub_zero, zero_add] using sub_iquot_mul_mem hp x 0

theorem irem_nonneg (k : 𝓡) (hn : 0 < n) : 0 ≤ irem k n :=
  (irem_mem_Ico hn k).1

theorem irem_lt (k : 𝓡) (hn : 0 < n) : irem k n < n :=
  (irem_mem_Ico hn k).2

theorem exists_period_lift (hp : 0 < p) (x : 𝓡) :
    ∃ y ∈ Icc 0 p, (x - y) / p ∈ cInt := by
  refine ⟨_, Ico_subset_Icc_self (irem_mem_Ico hp x), ?_⟩
  rw [irem, sub_sub_cancel, mul_div_cancel_right₀ _ hp.ne']
  exact iquot_mem _ _

theorem RepInt.iquot {K N : RepresentativeSequence ℤ}
    (hK : RepInt K k) (hN : RepInt N n) (hn : 0 < n) :
    RepInt (fun i => K i / N i) (iquot k n) := by
  obtain ⟨J, hJ⟩ := mem_cInt_iff.mp (iquot_mem k n)
  have hNpos := (RepInt.zero.lt_iff hN).mp hn
  obtain ⟨hl, hr⟩ := (iquot_eq (iquot_mem k n) hn).mp rfl
  have e := ((hJ.mul hN).le_iff hK).mp hl
  have e' := (hK.lt_iff ((hJ.add RepInt.one).mul hN)).mp hr
  apply hJ.congr
  filter_upwards [hNpos, e, e'] with i h l r
  rw [Int.cast_inj]
  change 0 < N i at h
  exact le_antisymm ((Int.le_ediv_iff_mul_le h).mpr l)
    (Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul h r))

/-! ## Centered residues -/

/-- Centered residue mod p. The zero period is convenient for treating estimates
on the line and periodic estimates uniformly. -/
def cbar (p x : 𝓡) : 𝓡 := if 0 < p then x - cfloor ((x + p / 2) / p) * p else x

@[simp] theorem cbar_zero (x : 𝓡) : cbar 0 x = x := ite_eq_right (lt_irrefl _)

theorem cbar_of_nonpos (hp : p ≤ 0) (x : 𝓡) : cbar p x = x := ite_eq_right hp.not_gt

theorem cbar_mem (hp : 0 < p) (x : 𝓡) : cbar p x ∈ Ico (-(p / 2)) (p / 2) := by
  rw [cbar, ite_eq_left hp, ← iquot]
  simpa only [sub_neg_eq_add, neg_add_eq_sub, sub_half] using sub_iquot_mul_mem hp x (-(p / 2))

theorem cbar_eq_add (p x : 𝓡) : ∃ k ∈ cInt, cbar p x = x + k * p := by
  rw [cbar]
  split
  · exact ⟨_, neg_mem (cfloor_mem _), by rw [neg_mul, sub_eq_add_neg]⟩
  · exact ⟨0, zero_mem _, by simp⟩

theorem cbar_eq (hp : 0 < p) (hk : k ∈ cInt)
    (hx : x + k * p ∈ Ico (-(p / 2)) (p / 2)) : cbar p x = x + k * p := by
  have e : iquot (x + p / 2) p = -k := by
    rw [← sub_neg_eq_add, iquot_sub_eq (neg_mem hk) hp, neg_mul, sub_neg_eq_add,
      neg_add_eq_sub, sub_half]
    exact hx
  rw [cbar, ite_eq_left hp, ← iquot, e, neg_mul, sub_neg_eq_add]

theorem cbar_of_mem (hx : x ∈ Ico (-(p / 2)) (p / 2)) : cbar p x = x := by
  rcases le_or_gt p 0 with hp | hp
  · exact cbar_of_nonpos hp _
  · simpa using cbar_eq hp (zero_mem _) (x := x) (by simpa)

@[simp]
theorem cbar_of_zero (p : 𝓡) : cbar p 0 = 0 := by
  rcases le_or_gt p 0 with h | h
  · exact cbar_of_nonpos h _
  · exact cbar_of_mem ⟨neg_nonpos.mpr (half_pos h).le, half_pos h⟩

theorem cbar_add_int (hp : 0 ≤ p) (x : 𝓡) (hk : k ∈ cInt) :
    cbar p (x + k * p) = cbar p x := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  obtain ⟨m, hm, h⟩ := cbar_eq_add p x
  have e : x + k * p + (m - k) * p = cbar p x := by rw [h]; ring
  exact (cbar_eq hp (sub_mem hm hk) (by rw [e]; exact cbar_mem hp _)).trans e

theorem cbar_periodic (hp : 0 ≤ p) : Function.Periodic (cbar p) p := fun x => by
  simpa using cbar_add_int hp x (one_mem _)

@[simp]
theorem cbar_cbar_add (p x y : 𝓡) : cbar p (cbar p x + y) = cbar p (x + y) := by
  rcases le_total p 0 with h | h
  · rw [cbar_of_nonpos h x]
  · obtain ⟨k, hk, e⟩ := cbar_eq_add p x
    rw [e, add_right_comm]
    exact cbar_add_int h _ hk

@[simp]
theorem cbar_add_cbar (p x y : 𝓡) : cbar p (x + cbar p y) = cbar p (x + y) := by
  rw [add_comm, cbar_cbar_add, add_comm]

@[simp]
theorem cbar_cbar (p x : 𝓡) : cbar p (cbar p x) = cbar p x := by
  simpa only [add_zero] using cbar_cbar_add p x 0

theorem abs_cbar_le_half (hp : 0 < p) (x : 𝓡) : |cbar p x| ≤ p / 2 :=
  abs_le.mpr ⟨(cbar_mem hp _).1, (cbar_mem hp _).2.le⟩

theorem abs_cbar_le (p x : 𝓡) : |cbar p x| ≤ |x| := by
  rcases le_or_gt p 0 with h | h
  · rw [cbar_of_nonpos h x]
  rcases lt_or_ge |x| (p / 2) with hx | hx
  · obtain ⟨hl, hr⟩ := abs_lt.mp hx
    rw [cbar_of_mem ⟨hl.le, hr⟩]
  · exact (abs_cbar_le_half h _).trans hx

theorem norm_cbar_le (p x : 𝓡) : ‖cbar p x‖ ≤ ‖x‖ :=
  norm_le_norm_of_abs_le_abs (abs_cbar_le p x)

theorem norm_cbar_add_le (p x y : 𝓡) :
    ‖cbar p (x + y)‖ ≤ max ‖cbar p x‖ ‖cbar p y‖ := by
  rw [← cbar_cbar_add, ← cbar_add_cbar]
  exact (norm_cbar_le ..).trans (IsUltrametricDist.norm_add_le_max _ _)

theorem cbar_local (hx : |cbar p x| < p / 2) :
    cbar p =ᶠ[𝓝 x] (fun z => z + (cbar p x - x)) := by
  obtain ⟨l, r⟩ := abs_lt.mp hx
  have h : Tendsto (fun z => cbar p x + (z - x)) (𝓝 x) (𝓝 (cbar p x)) := by
    simpa using tendsto_const_nhds (x := cbar p x) |>.add
      ((continuous_id.tendsto x).sub_const x)
  filter_upwards [h (Ioo_mem_nhds l r)] with z hz
  have hm : cbar p x + (z - x) ∈ Ioo _ _ := hz
  have e := cbar_of_mem ⟨hm.1.le, hm.2⟩
  rw [cbar_cbar_add, add_sub_cancel] at e
  rw [e]; ring

theorem exists_cInt_shift (x : 𝓡) (hp : 0 < p) : ∃ k ∈ cInt, |x - p * k| ≤ p / 2 := by
  obtain ⟨k, hk, e⟩ := cbar_eq_add p x
  refine ⟨-k, neg_mem hk, ?_⟩
  rw [mul_neg, sub_neg_eq_add, mul_comm, ← e]
  exact abs_cbar_le_half hp _

theorem exists_nearest_cInt (a : 𝓡) : ∃ b ∈ cInt, |a - b| ≤ 1 / 2 := by
  simpa only [one_mul] using exists_cInt_shift a zero_lt_one

/-! ## Trigonometry -/

def cpi : 𝓡 := fixed Real.pi
def csin (x : 𝓡) := cim (wave x)
def ccos (x : 𝓡) := cre (wave x)

theorem represents_cpi : Represents (fun _ => Real.pi) cpi := represents_fixed _

theorem cpi_pos : 0 < cpi := fixed_pos_iff.mpr Real.pi_pos

@[simp] theorem cpi_ne_zero : cpi ≠ 0 := cpi_pos.ne'

@[simp] theorem norm_cpi : ‖cpi‖ = 1 := norm_fixed Real.pi_ne_zero

theorem one_lt_cpi : 1 < cpi := by
  simpa [cpi] using fixed_lt.mpr (one_lt_two.trans_le Real.two_le_pi)

theorem two_mul_cpi_pos : 0 < 2 * cpi := mul_pos zero_lt_two cpi_pos

theorem norm_two_mul_cpi : ‖2 * cpi‖ = 1 := by simp [norm_mul]

theorem norm_coe_two_mul_cpi : ‖((2 * cpi : 𝓡) : 𝓒)‖ = 1 := by
  rw [norm_algebraMap', norm_two_mul_cpi]

variable {X : RepresentativeSequence ℝ}

theorem Represents.csin (hx : Represents X x) : Represents (fun i => Real.sin (X i)) (csin x) := by
  simpa [AsymptoticField.csin, Complex.exp_mul_I] using! hx.wave.cim

theorem Represents.ccos (hx : Represents X x) : Represents (fun i => Real.cos (X i)) (ccos x) := by
  simpa [AsymptoticField.ccos, Complex.exp_mul_I] using! hx.wave.cre

theorem csin_fixed (x : ℝ) : csin (fixed x) = fixed (Real.sin x) :=
  (represents_fixed x).csin.eq (represents_fixed _)

theorem ccos_fixed (x : ℝ) : ccos (fixed x) = fixed (Real.cos x) :=
  (represents_fixed x).ccos.eq (represents_fixed _)

theorem wave_trig (x : 𝓡) : wave x = (ccos x : 𝓒) + csin x * cI :=
  (cre_add_cim _).symm

@[simp] theorem csin_zero : csin 0 = 0 := by simp [csin]
@[simp] theorem ccos_zero : ccos 0 = 1 := by simp [ccos]

@[simp] theorem csin_cpi : csin cpi = 0 := by simp [cpi, csin_fixed]
@[simp] theorem ccos_cpi : ccos cpi = -1 := by simp [cpi, ccos_fixed, fixed_neg]

@[simp] theorem wave_cpi : wave cpi = -1 := by
  simp [cpi, wave_fixed, fixed_neg]

theorem csin_add (x y : 𝓡) : csin (x + y) = csin x * ccos y + ccos x * csin y := by
  rw [csin, wave_add, cim_mul, add_comm]
  rfl

theorem ccos_add (x y : 𝓡) : ccos (x + y) = ccos x * ccos y - csin x * csin y :=
  by rw [ccos, wave_add, cre_mul]; rfl

@[simp] theorem csin_neg (x : 𝓡) : csin (-x) = -csin x := by
  rw [csin, ← star_wave, cim_star]; rfl

@[simp] theorem ccos_neg (x : 𝓡) : ccos (-x) = ccos x := by
  rw [ccos, ← star_wave, cre_star]; rfl

theorem csin_sub (x y : 𝓡) : csin (x - y) = csin x * ccos y - ccos x * csin y := by
  rw [sub_eq_add_neg, csin_add, ccos_neg, csin_neg, mul_neg (ccos x) (csin y), sub_eq_add_neg]

theorem ccos_sub (x y : 𝓡) : ccos (x - y) = ccos x * ccos y + csin x * csin y := by
  rw [sub_eq_add_neg, ccos_add, ccos_neg, csin_neg, mul_neg (csin x) (csin y), sub_neg_eq_add]

theorem csin_sq_add_ccos_sq (x : 𝓡) : csin x ^ 2 + ccos x ^ 2 = 1 := by
  rw [sq, sq, add_comm, ← ccos_sub, sub_self, ccos_zero]

theorem abs_csin_le_one (x : 𝓡) : |csin x| ≤ 1 :=
  (represents_reprSeq x).csin.abs.le Represents.one (holds_of_all fun _ => Real.abs_sin_le_one _)

theorem abs_ccos_le_one (x : 𝓡) : |ccos x| ≤ 1 :=
  (represents_reprSeq x).ccos.abs.le Represents.one (holds_of_all fun _ => Real.abs_cos_le_one _)

theorem norm_csin_le_one (x : 𝓡) : ‖csin x‖ ≤ 1 := by
  simpa [csin] using norm_cim_le (wave x)

theorem norm_ccos_le_one (x : 𝓡) : ‖ccos x‖ ≤ 1 := by
  simpa [ccos] using norm_cre_le (wave x)

theorem abs_csin_le_abs (x : 𝓡) : |csin x| ≤ |x| :=
  (represents_reprSeq x).csin.abs.le (represents_reprSeq x).abs
    (holds_of_all fun _ => Real.abs_sin_le_abs)

theorem one_sub_sq_div_two_le_ccos (x : 𝓡) : 1 - x ^ 2 / 2 ≤ ccos x :=
  (Represents.one.sub (((represents_reprSeq x).pow 2).div (Represents.ofNat 2) two_ne_zero)).le
    (represents_reprSeq x).ccos
    (holds_of_all fun _ => Real.one_sub_sq_div_two_le_cos)

theorem ccos_le_one_sub_mul_sq (hx : |x| ≤ cpi) :
    ccos x ≤ 1 - 2 / cpi ^ 2 * x ^ 2 := by
  obtain ⟨X, hX, hr⟩ := represents_cpi.neg.hit_Icc represents_cpi
    (holds_of_all fun _ => (neg_nonpos.mpr Real.pi_pos.le).trans Real.pi_pos.le)
    (abs_le.mp hx)
  exact hr.ccos.le (Represents.one.sub
    (((Represents.ofNat 2).div (represents_cpi.pow 2) (pow_ne_zero _ cpi_ne_zero)).mul (hr.pow 2)))
    (hX.mono fun _ hi => Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr hi))

theorem norm_one_sub_ccos (hx : |x| ≤ cpi) :
    ‖1 - ccos x‖ = ‖x‖ ^ 2 := by
  have lo := le_sub_comm.mp (ccos_le_one_sub_mul_sq hx)
  have hi := sub_le_comm.mp (one_sub_sq_div_two_le_ccos x)
  have nonneg : 0 ≤ 2 / cpi ^ 2 * x ^ 2 :=
    mul_nonneg (div_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _)
  apply le_antisymm
  · simpa only [norm_div, norm_pow, norm_ofNat_col, div_one] using
      norm_mono (nonneg.trans lo) hi
  · simpa only [norm_mul, norm_div, norm_pow, norm_ofNat_col, norm_cpi, one_pow, div_one,
      one_mul] using norm_mono nonneg lo

theorem norm_wave_sub_one (hx : |x| ≤ cpi) :
    ‖wave x - 1‖ = ‖x‖ := by
  have eq : (wave x - 1) * star (wave x - 1) = ((2 * (1 - ccos x) : 𝓡) : 𝓒) := by
    rw [star_sub, star_one, sub_mul, mul_sub, star_wave, ← wave_add,
      add_neg_cancel, wave_zero, mul_one, one_mul, ← star_wave]
    apply cext <;> simp only [map_sub, cre_ofReal, cim_ofReal, cre_star, cim_star, cre_one,
      cim_one, ccos, two_mul] <;> abel
  have := congrArg norm eq
  rw [norm_mul, norm_star, ← sq, norm_algebraMap', norm_mul,
    norm_one_sub_ccos hx, show ‖(2 : 𝓡)‖ = 1 by simp, one_mul] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

/-! ### The period lattice -/

theorem wave_two_pi_mul (hx : x ∈ cInt) : wave (2 * cpi * x) = 1 := by
  obtain ⟨I, hI⟩ := hx
  apply ((((Represents.ofNat 2).mul represents_cpi).mul hI).wave.congr ?_).eq Represents.one
  exact holds_of_all fun i => by
    push_cast
    rw [mul_comm _ (I i : ℂ), mul_assoc, Complex.exp_int_mul_two_pi_mul_I]

theorem wave_two_pi_mul_eq_one : wave (2 * cpi * x) = 1 ↔ x ∈ cInt := by
  refine ⟨fun h => ?_, wave_two_pi_mul⟩
  obtain ⟨k, hk, hs⟩ := exists_cInt_shift (2 * cpi * x) two_mul_cpi_pos
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hs
  have e := (norm_wave_sub_one hs).symm
  rw [wave_sub, h, wave_two_pi_mul hk, div_one, sub_self, norm_zero] at e
  have : x = k := mul_left_cancel₀ two_mul_cpi_pos.ne' (sub_eq_zero.mp (norm_eq_zero.mp e))
  exact this.symm ▸ hk

theorem wave_eq_wave : wave x = wave y ↔ (x - y) / (2 * cpi) ∈ cInt := by
  rw [← wave_two_pi_mul_eq_one, mul_div_cancel₀ _ two_mul_cpi_pos.ne',
    wave_sub, div_eq_one_iff_eq (wave_ne_zero _)]

theorem wave_periodic : Function.Periodic wave (2 * cpi) := fun x => by
  rw [wave_add, show wave (2 * cpi) = 1 by simpa using wave_two_pi_mul (one_mem _), mul_one]

theorem csin_periodic : Function.Periodic csin (2 * cpi) := fun x => congrArg cim (wave_periodic x)
theorem ccos_periodic : Function.Periodic ccos (2 * cpi) := fun x => congrArg cre (wave_periodic x)

/-! ## Characters -/

/-- The cyclic character t ↦ exp(2πikt/P). -/
def cchar (P k t : 𝓡) : 𝓒 := wave (2 * cpi * k / P * t)

/-- Periodic Fourier coefficient. -/
def pcf (P : 𝓡) (f : 𝓡 → 𝓒) (k : 𝓡) : 𝓒 :=
  P⁻¹ • intervalIntegral 0 P (fun t => cchar P (-k) t * f t)

@[simp] theorem norm_cchar (P k t : 𝓡) : ‖cchar P k t‖ = 1 := norm_wave _
@[simp] theorem cchar_ne_zero (P k t : 𝓡) : cchar P k t ≠ 0 := wave_ne_zero _
@[simp] theorem cchar_zero (P k : 𝓡) : cchar P k 0 = 1 := by simp [cchar]

theorem cchar_symm (P k t : 𝓡) : cchar P k t = cchar P t k := by unfold cchar; congr 1; ring

@[simp] theorem cchar_zero_left (P t : 𝓡) : cchar P 0 t = 1 := by rw [cchar_symm, cchar_zero]

theorem cchar_add (P k x y : 𝓡) : cchar P k (x + y) = cchar P k x * cchar P k y := by
  unfold cchar; rw [mul_add, wave_add]

theorem cchar_add_left (P j k x : 𝓡) : cchar P (j + k) x = cchar P j x * cchar P k x := by
  rw [cchar_symm, cchar_add, cchar_symm P x j, cchar_symm P x k]

theorem cchar_neg (P k x : 𝓡) : cchar P k (-x) = (cchar P k x)⁻¹ := by
  unfold cchar; rw [mul_neg (2 * cpi * k / P) x, wave_neg]

theorem cchar_neg_left (P k x : 𝓡) : cchar P (-k) x = (cchar P k x)⁻¹ := by
  rw [cchar_symm, cchar_neg, cchar_symm P x k]

theorem star_cchar (P k x : 𝓡) : star (cchar P k x) = cchar P (-k) x := by
  rw [cchar_neg_left]; unfold cchar; rw [star_wave, wave_neg]

theorem cchar_period (P : 𝓡) (hk : k ∈ cInt) : cchar P k P = 1 := by
  by_cases h : P = 0
  · simp [h]
  · rw [cchar, div_mul_cancel₀ _ h, wave_two_pi_mul hk]

theorem cchar_periodic (P : 𝓡) (hk : k ∈ cInt) : Function.Periodic (cchar P k) P :=
  fun x => by rw [cchar_add, cchar_period P hk, mul_one]

end AsymptoticField

end

end OAI.Analysis
