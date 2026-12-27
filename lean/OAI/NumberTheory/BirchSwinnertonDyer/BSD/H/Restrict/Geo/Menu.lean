module
public import Mathlib.Data.Sigma.Order
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Center

/-!
# Prefix menu and chair padding
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset
open scoped Classical BigOperators

namespace BSD.H.Restrict.Geo

variable {ι : Type} {r : Round ι}

/-- Number of chairs in each block. -/
def seats (r : Round ι) := r.N ^ 6

abbrev Chair (r : Round ι) := Σₗ _ : r.Bin, Fin (seats r)

/-- One menu choice for a block. -/
abbrev Entry (r : Round ι) := Fin (r.turns+1) × r.Bin × r.Bin

namespace Entry
variable (a : Entry r)

def time := a.1.val
def fraction : ℝ := ((a.2.1 : ℕ)+1 : ℝ) / r.k
def bin := a.2.2
def width := r.sweep a.time

/-- Mass of the main prefix. -/
def mass (i : WithBot ι) : ℝ :=
  a.fraction * r.depth i a.time *
    if i = ⊥ then (1-r.ε) * a.width / r.W * r.tint else 1

/-- Fill these many chairs with this prefix, the others with a much shallower one. -/
def copies (i) := ⌊r.ε * (1-2*r.ε) / a.mass i⌋₊

def boost (i : WithBot ι) (t : ℕ) : ℝ := if t < a.copies i then 1 else 1 / (r.N:ℝ)^10

def depth (i) (t : ℕ) := a.boost i t * (a.fraction * r.depth i a.time)

def p (i) (t) := a.boost i t * a.mass i

lemma time_le : a.time ≤ r.turns := Nat.lt_succ_iff.mp a.1.2

lemma fraction_lo : r.ε ≤ a.fraction := by
  rw [Round.ε, fraction]
  gcongr
  linarith

lemma fraction_pos : 0 < a.fraction := r.ε_pos.trans_le a.fraction_lo

lemma fraction_hi : a.fraction ≤ 1 := by
  rw [fraction, div_le_one (by exact_mod_cast r.k_pos)]
  exact_mod_cast a.2.1.2

lemma width_pos : 0 < a.width := r.sweep_pos _

variable [Fintype ι] (hr : r.Ok) (i : WithBot ι)
include hr

lemma boost_spec (t) : a.boost i t ∈ Set.Icc (1/(r.N:ℝ)^10) 1 := by
  have : 1/(r.N:ℝ)^10 ≤ 1 :=
    one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ hr.one_le_N) |>.trans (by norm_num)
  unfold boost
  split
  · exact ⟨this,le_rfl⟩
  · exact ⟨le_rfl,this⟩

lemma boost_pos (t) : 0 < a.boost i t := by
  have := hr.N_pos
  exact (lt_of_lt_of_le (by positivity) (a.boost_spec hr i t).1)

lemma depth_pos (t) : 0 < a.depth i t :=
  mul_pos (a.boost_pos hr i _) (mul_pos a.fraction_pos (r.depth_pos _ _))

lemma depth_le (t) : a.depth i t ≤ r.depth i a.time := by
  unfold depth
  have := r.depth_pos i a.time
  exact (mul_le_of_le_one_left (mul_pos a.fraction_pos this).le (a.boost_spec hr i t).2).trans
    (mul_le_of_le_one_left this.le a.fraction_hi)

lemma mass_lo : 1/(r.N:ℝ)^6 ≤ a.mass i := by
  round_pos hr
  have : 0 < (r.k:ℝ) := by exact_mod_cast r.k_pos
  have hf := a.fraction_lo
  rw [Round.ε] at hf
  have he : 1/r.L ≤ 1-r.ε := by
    linarith [one_div_le_one_div_of_le (by norm_num) hr.L_ge, r.ε_le]
  unfold mass width
  have := r.one_sub_pos
  have := a.fraction_pos
  have := r.sweep_pos a.time
  have := r.depth_pos i a.time
  have hl := hr.k_L
  have hn := hr.L_N
  have ho := hr.one_le_L
  cases i with
  | bot =>
    rw [_root_.ite_eq_left rfl]
    have hd := hr.depth_bot_lo a.time
    have hw := hr.sweep_lo a.time
    have ht := hr.tint_lo
    have hv := hr.W_hi
    powerlog hf he hl hn ho hd hw ht hv ⊢
    linarith only [hf,he,hl,hn,ho,hd,hw,ht,hv]
  | coe i =>
    rw [_root_.ite_eq_right WithBot.coe_ne_bot]
    have hd := hr.depth_coe_lo i a.time
    powerlog hf hl hn ho hd ⊢
    linarith only [hf,hl,hn,ho,hd]

lemma mass_pos : 0 < a.mass i := by
  have := hr.N_pos
  exact lt_of_lt_of_le (by positivity) (a.mass_lo hr i)

section
variable {s : Stage r}

omit [Fintype ι] hr in
lemma depth_sep (h : a.time < s.turn i) : r.depth i a.time ≤ r.ε^2 * s.depth i := by
  have := r.pad_pos
  have := r.ratio_pos
  have := r.den_pos
  unfold Stage.depth
  cases i with
  | bot =>
    rw [r.depth_bot, r.depth_bot, ← mul_div_assoc, ← mul_assoc]
    gcongr
    exact Round.Ok.scale_sep _ h
  | coe i =>
    rw [r.depth_coe, r.depth_coe, ← mul_div_assoc]
    gcongr
    exact Round.Ok.scale_sep _ h

omit [Fintype ι] hr in
lemma width_sep (h : a.time < s.turn ⊥) : a.width ≤ r.ε^2 * s.ℓ := by
  have := r.pad_pos
  have := r.ratio_pos
  have := r.den_pos
  rw [width, Stage.ℓ, r.sweep_def, r.sweep_def, ← mul_div_assoc,
    ← mul_assoc (r.ε^2), ← mul_assoc (r.ε^2)]
  gcongr
  exact Round.Ok.scale_sep _ h

omit [Fintype ι] hr in
lemma depth_bound (h : a.time ≤ s.turn i) : r.depth i a.time ≤ s.depth i := by
  rcases h.eq_or_lt with h|h
  · rw [h, Stage.depth]
  exact (a.depth_sep i h).trans (mul_le_of_le_one_left (s.depth_pos i).le
    (pow_le_one₀ r.ε_pos.le r.ε_lt.le))

omit [Fintype ι] hr in
lemma width_bound (h : a.time ≤ s.turn ⊥) : a.width ≤ s.ℓ := by
  rcases h.eq_or_lt with h|h
  · rw [width,h,Stage.ℓ]
  exact (a.width_sep h).trans (mul_le_of_le_one_left s.ℓ_pos.le
    (pow_le_one₀ r.ε_pos.le r.ε_lt.le))

lemma mass_bound (h : a.time ≤ s.turn i) : a.mass i ≤ s.v i := by
  have hf := (mul_le_of_le_one_left (r.depth_pos i a.time).le a.fraction_hi).trans
    (a.depth_bound i h)
  unfold mass
  cases i with
  | coe i => rw [_root_.ite_eq_right WithBot.coe_ne_bot,mul_one]; exact hf
  | bot =>
    round_pos hr
    have := a.width_pos
    have := r.one_sub_pos
    have := s.h_pos
    rw [_root_.ite_eq_left rfl,s.v_bot, mul_div_assoc s.h, mul_assoc s.h]
    gcongr
    · exact hf
    exact (mul_le_of_le_one_left a.width_pos.le r.one_sub_le).trans (a.width_bound h)

end

lemma mass_hi : a.mass i ≤ r.ε^2 := by
  have ht : 0 < r.turns := NeZero.pos _
  let s : Stage r := ⟨fun _ ↦ ⟨r.turns - 1, by omega⟩⟩
  have h : a.time ≤ s.turn i := by
    change a.time ≤ r.turns - 1 + 1
    simpa [Nat.sub_add_cancel ht] using a.time_le
  exact (a.mass_bound hr i h).trans (hr.v_le s i)

lemma p_lo (t) : 1/(r.N:ℝ)^16 ≤ a.p i t := by
  rw [p, show 16 = 10+6 from rfl, pow_add, ← one_div_mul_one_div]
  exact mul_le_mul (a.boost_spec hr i t).1 (a.mass_lo hr i) (by positivity)
    (a.boost_pos hr i t).le

lemma p_pos (t) : 0 < a.p i t :=
  mul_pos (a.boost_pos hr i t) (a.mass_pos hr i)

lemma copies_mass :
    (a.copies i : ℝ) * a.mass i ∈ Set.Icc (r.ε * (1-3*r.ε)) (r.ε * (1-2*r.ε)) := by
  have hp := a.mass_pos hr i
  have h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (r.ε * (1-2*r.ε) / a.mass i))
  unfold copies
  constructor
  · linarith [a.mass_hi hr i]
  exact (le_div_iff₀ hp).mp (Nat.floor_le
    (div_nonneg (mul_nonneg r.ε_pos.le (by linarith [r.ε_le])) hp.le))

lemma copies_fit : a.copies i ≤ seats r := by
  have h : (a.copies i : ℝ) ≤ (r.N:ℝ)^6 := by
    apply le_of_mul_le_mul_right _ (a.mass_pos hr i)
    have h := (div_le_iff₀' (pow_pos hr.N_pos _)).mp (a.mass_lo hr i)
    nlinarith [(a.copies_mass hr i).2, r.ε_pos.le,r.ε_le]
  unfold seats
  exact_mod_cast h

lemma copies_sum (c : ℝ) :
    (∑ t : Fin (seats r), if t.val < a.copies i then c else 0) = (a.copies i : ℝ) * c := by
  rw [← Finset.sum_range (f := fun t ↦ if t < a.copies i then c else 0), ← sum_filter,
    show ((range (seats r)).filter fun t ↦ t < a.copies i) = range (a.copies i) by
      ext k; simp; exact fun h ↦ h.trans_le (a.copies_fit hr i)]
  simp

lemma p_budget :
    (∑ t : Fin (seats r), a.p i t) ∈ Set.Icc (r.ε * (1-3*r.ε)) (r.ε * (1-r.ε)) := by
  have hm := a.copies_mass hr i
  rw [← a.copies_sum hr i] at hm
  constructor
  · refine hm.1.trans (sum_le_sum fun t _ ↦ ?_)
    split
    · rename_i h
      rw [p,boost,_root_.ite_eq_left h,one_mul]
    exact (a.p_pos hr i t).le
  calc
    _ ≤ ∑ t : Fin (seats r),
          ((if t.val < a.copies i then a.mass i else 0) + (1/(r.N:ℝ)^10) * a.mass i) := by
      have := a.mass_pos hr i
      refine sum_le_sum fun t _ ↦ ?_
      rw [p,boost]
      split
      · rw [one_mul]
        exact le_add_of_nonneg_right (by positivity)
      · rw [zero_add]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, ← mul_assoc]
      have he : (seats r : ℝ) * (1/(r.N:ℝ)^10) ≤ 1 := by
        rw [seats, Nat.cast_pow, ← mul_div_assoc, mul_one,
          div_le_one (pow_pos hr.N_pos _)]
        exact pow_le_pow_right₀ hr.one_le_N (by decide)
      have := mul_le_of_le_one_left (a.mass_pos hr i).le he
      linarith [hm.2,a.mass_hi hr i]


omit [Fintype ι] hr in
lemma depth_rat (t) : InRat (a.depth i t) := by
  have hf : InRat a.fraction :=
    .div (.add (.natCast _) .one) (.natCast _)
  apply InRat.mul _ (hf.mul (r.depth_rat i _))
  rw [boost]
  split
  · exact .one
  · exact .div .one (.pow (.natCast _) _)

end Entry

end BSD.H.Restrict.Geo

end OAI.NumberTheory.BirchSwinnertonDyer
