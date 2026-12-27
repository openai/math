module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Ruler
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

/-- Data for one cutoff lowering. -/
structure Drop where
  k : ℕ
  a : ℝ
  k_ge : 2 ≤ k
  a_pos : 0 < a

namespace Drop
variable (d : Drop)

lemma k_pos : 0 < (d.k : ℝ) := by
  have := d.k_ge; exact_mod_cast (by omega : 0 < d.k)

lemma ratio_pos : 0 < d.a / d.k := div_pos d.a_pos d.k_pos
lemma ratio_le : d.a / d.k ≤ d.a :=
  div_le_self d.a_pos.le (by exact_mod_cast (one_le_two.trans d.k_ge))

def r : Ruler where
  m := d.k
  s := d.a / d.k
  e := d.a / d.k / 8
  m_pos := one_le_two.trans d.k_ge
  e_pos := by linarith [d.ratio_pos]
  e_le := by linarith [d.ratio_pos]

lemma s_eq : d.r.s = d.a / d.k := rfl
lemma s_le : d.r.s ≤ d.a := d.ratio_le
lemma mul_s : (d.k : ℝ) * d.r.s = d.a := by rw [s_eq, mul_div_cancel₀ _ d.k_pos.ne']
lemma e_eq : d.r.e = d.r.s / 8 := rfl

def interval : NonemptyInterval ℝ := ⟨(d.r.s,d.a), d.s_le⟩
lemma upper : d.a + d.r.e ≤ d.r.band.snd := by
  change _ ≤ (d.k + 1 : ℝ) * d.r.s - d.r.e
  rw [add_mul, d.mul_s]; linarith [d.r.e_le]

lemma interval_le : d.interval ≤ d.r.band :=
  ⟨le_rfl, (le_add_of_nonneg_right d.r.e_pos.le).trans d.upper⟩

lemma cells_pos : 0 < d.k-1 := by have := d.k_ge; omega

lemma step : d.interval.length / (↑(d.k-1 : ℕ) : ℝ) = d.r.s := by
  rw [div_eq_iff (Nat.cast_pos.mpr d.cells_pos).ne',
      Nat.cast_sub (one_le_two.trans d.k_ge), mul_comm, sub_mul, d.mul_s, Nat.cast_one, one_mul]
  rfl

/-- Slightly enlarge each cell at the right end.
Thus *every* short interval (straddling cells or not)
is entirely in one of the regions of guaranteed interpolation. -/
def target (i : Fin (d.k-1)) : NonemptyInterval ℝ where
  toProd := ((d.interval.cell i).fst, (d.interval.cell i).snd + d.r.e)
  fst_le_snd := (d.interval.cell i).fst_le_snd.trans (le_add_of_nonneg_right d.r.e_pos.le)

lemma cover {I : NonemptyInterval ℝ} (h : I ≤ d.interval) (hlen : I.length ≤ d.r.e) :
    ∃ i, I ≤ d.target i := by
  obtain ⟨i,hl,hr⟩ := d.interval.cell_cover d.cells_pos
    (x := I.fst) ⟨h.1, I.fst_le_snd.trans h.2⟩
  refine ⟨i, hl, ?_⟩
  change _ ≤ (d.interval.cell i).snd + d.r.e
  unfold NonemptyInterval.length at hlen
  linarith

def hue (i : Fin (d.k-1)) : Bool := i.val % 2 == 0

lemma away {i j : Fin (d.k-1)} (c : d.hue i = d.hue j) (ne : i ≠ j) :
    d.r.Away (d.target i) (d.target j) := by
  simp [hue] at c
  have h := d.interval.cell_gap (by omega) ne
  rw [d.step] at h
  change (d.interval.cell i).snd + d.r.e + d.r.e ≤ (d.interval.cell j).fst ∨
    (d.interval.cell j).snd + d.r.e + d.r.e ≤ (d.interval.cell i).fst
  exact h.imp (fun _ => by linarith [d.r.e_le]) (fun _ => by linarith [d.r.e_le])

variable (i : Fin (d.k-1))

lemma target_le : d.target i ≤ d.r.band :=
  ⟨(d.interval.cell_le i).1, (add_le_add_left (d.interval.cell_le i).2 _).trans d.upper⟩

lemma left_pos : 0 < (d.target i).fst :=
  d.r.s_pos.trans_le (d.target_le i).1

lemma left_le : (d.target i).fst ≤ d.a :=
  (d.interval.cell i).fst_le_snd.trans (d.interval.cell_le i).2

lemma right_eq : (d.target i).snd = (d.target i).fst + d.r.s + d.r.e := by
  have h := (d.interval.length_cell i).trans d.step
  unfold NonemptyInterval.length at h
  rw [← h]
  simp [target]

lemma slope_lo : (d.target i).fst*3/4 ≤ (d.target i).fst - d.r.e := by
  have h : d.r.s ≤ (d.target i).fst := (d.target_le i).1
  linarith [d.e_eq,d.left_pos i]

lemma slope_hi : (d.target i).snd + d.r.e ≤ (d.target i).fst*3 := by
  have h : d.r.s ≤ (d.target i).fst := (d.target_le i).1
  linarith [d.right_eq i,d.r.e_le]

/-- Dyadic exponent for interpolation on this cell. -/
def power (D : ℝ) : ℕ := ⌈(3 * D * d.a / (d.target i).fst) / Real.log 2⌉₊

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

lemma power_bound {D : ℝ} (hD : 0 ≤ D) : d.power i D ≤ ⌈3 * D * d.k / Real.log 2⌉₊ := by
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  rw [div_le_iff₀ (d.left_pos i), mul_assoc (3*D)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact d.mul_s.ge.trans (mul_le_mul_of_nonneg_left (d.target_le i).1 d.k_pos.le)

lemma power_lower (D : ℝ) : 3 * D * d.a ≤ (d.target i).fst * (d.power i D * Real.log 2) := by
  rw [mul_comm (d.target i).fst, ← div_le_iff₀ (d.left_pos i), ← div_le_iff₀ log_two_pos]
  exact Nat.le_ceil _

lemma power_upper {D : ℝ} (hD : 1 ≤ D) :
    (d.target i).fst * (d.power i D * Real.log 2) ≤ 4 * D * d.a := by
  have hi := d.left_pos i
  have ha := d.a_pos
  have hD' := zero_lt_one.trans_le hD
  have hj : (d.power i D - 1 : ℝ) ≤ (3 * D * d.a / (d.target i).fst) / Real.log 2 :=
    sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (by positivity)).le
  rw [le_div_iff₀ log_two_pos, le_div_iff₀ hi] at hj
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hh : Real.log 2 * (d.target i).fst ≤ D * d.a := by
    gcongr
    · exact hl.trans hD
    · exact d.left_le i
  linarith

lemma charge_arch {D C N : ℝ} (hD : 0 ≤ D) (hC : C ≤ D/4) (hN : N ≤ D) :
    d.a * C + d.r.charge (d.target i) (N - d.power i D * Real.log 2) ≤ -D * d.a := by
  have mul : (d.target i).fst * (N - d.power i D * Real.log 2) ≤ -2 * D * d.a := by
    linarith [d.power_lower i D, mul_le_mul hN (d.left_le i) (d.left_pos i).le hD]
  have hx : N - d.power i D * Real.log 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (mul.trans (by nlinarith [d.a_pos])) (d.left_pos i)
  unfold Ruler.charge
  rw [max_eq_left (mul_le_mul_of_nonpos_right _ hx)]
  · linarith [mul_le_mul_of_nonpos_right (d.slope_lo i) hx,
      mul_le_mul_of_nonneg_left hC d.a_pos.le, mul_nonneg hD d.a_pos.le]
  · linarith [(d.target i).fst_le_snd, d.r.e_pos]

lemma charge_two {D x : ℝ} (hD : 1 ≤ D) (hx : x ≤ d.power i D * Real.log 2) :
    d.r.charge (d.target i) x ≤ 16 * D * d.a := by
  have h : d.r.charge (d.target i) x ≤ 12 * D * d.a := by
    have hy : 0 ≤ d.power i D * Real.log 2 := by positivity
    apply (d.r.charge_mono (d.target_le i) hx).trans
    unfold Ruler.charge
    rw [max_eq_right (mul_le_mul_of_nonneg_right (d.r.slope_le _) hy)]
    linarith [d.power_upper i hD, mul_le_mul_of_nonneg_right (d.slope_hi i) hy]
  have D0 : 0 ≤ D := by linarith
  linarith [mul_nonneg D0 d.a_pos.le]

end Drop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd
