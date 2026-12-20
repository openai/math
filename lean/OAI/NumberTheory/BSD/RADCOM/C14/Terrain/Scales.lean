module

public import OAI.NumberTheory.BSD.RADCOM.C14.Param

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Terrain

open OAI.NumberTheory.ShaFiniteness Real Set Filter

variable (p : Param)

/-- Horizontal marker width. -/
@[money_unfold] def A : ℝ := p.A0

/-- Upper cone-test threshold. -/
@[money_unfold] def gate : ℝ := p.P ^ (-0.2 : ℝ)

/-- Grid sector depth at marker width w. -/
@[money_unfold] def grain (w : ℝ) : ℝ := w / (p.D : ℝ)^2

/-- Total grid sector depth on the horizontal side. -/
@[money_unfold] def baseD : ℝ := p.d * grain p (A p)

/-- Score range height. -/
@[money_unfold] def height (w : ℝ) : ℝ := p.P * p.d * grain p w

/-- Relative width loss. -/
@[money_unfold] def loss (w c : ℝ) : ℝ := p.d * A p * c / w

/-- Cone-test increment corresponding to one age step. -/
@[money_unfold] def tick (n : ℕ) : ℝ := 2 / p.P / n

/-- Total vertical mesh rounding allowance. -/
@[money_unfold] def bump (w : ℝ) (m : ℕ) : ℝ := p.d * (grain p w / m)

/-- Vertical width works for weight c. -/
structure Wide (w c H : ℝ) : Prop where
  pos : 0 < w
  weight : 0 < c
  budget : 0 < H
  width : 1e8 * (p.d : ℝ)^2 * A p * c ≤ w
  ok : 20 * loss p w c ≤ c / (height p w + H)

/-- Meshes also work. -/
structure Fine (w c H : ℝ) (n m : ℕ) : Prop extends Wide p w c H where
  steps : 0 < n
  bins : 0 < m
  age : 1 / (n : ℝ) ≤ loss p w c
  mesh : bump p w m ≤ c * tick p n / 100

/-- Any threshold in range (chosen later). -/
def ZoneOK (e : ℝ) : Prop := e ∈ Icc (gate p / 2) (gate p)

lemma A_pos : 0 < A p := Nat.cast_pos.mpr p.A0_pos

lemma gate_pos : 0 < gate p := Real.rpow_pos_of_pos p.P_pos _

lemma gate_small : gate p ≤ A p / 1e6 := by money

lemma base_pos : 0 < baseD p := by money

lemma base_small : baseD p ≤ gate p / 1000 := by money

lemma err : p.P ^ (-0.1 : ℝ) ≤ 1 / p.L ^ 5 := by money

lemma grain_pos {w : ℝ} (hw : 0 < w) : 0 < grain p w := by money

lemma grain_small {w : ℝ} (hw : 0 < w) : grain p w ≤ w / 1000 := by money

lemma height_pos {w : ℝ} (hw : 0 < w) : 0 < height p w := by money

lemma tick_pos {n : ℕ} (hn : 0 < n) : 0 < tick p n := by money

lemma whole_small : 2 / p.P ≤ gate p / 1000 := by money

lemma tick_small {n : ℕ} (hn : 0 < n) : tick p n ≤ gate p / 1000 := by money

lemma wide {c H : ℝ} (hc : 0 < c) (hH : 0 < H) :
    ∀ᶠ w in atTop, Wide p w c H := by
  filter_upwards [eventually_gt_atTop 0,
    eventually_ge_atTop (1e8 * (p.d : ℝ)^2 * A p * c),
    eventually_ge_atTop (100 * p.d * A p * H)] with w hw width bound
  exact ⟨hw, hc, hH, width, by money⟩

variable {p} {w c H e : ℝ} {n m : ℕ}

lemma Wide.loss_pos (h : Wide p w c H) : 0 < loss p w c := by
  money only [h.pos, h.weight]

lemma Wide.loss_le (h : Wide p w c H) : loss p w c ≤ 1/100 := by
  money only [h.pos, h.weight, h.width]

lemma Wide.aw (h : Wide p w c H) : A p * c ≤ w := by
  money only [h.pos, h.weight, h.width]

lemma Wide.fine (h : Wide p w c H) :
    ∀ᶠ n in atTop, ∀ᶠ m in atTop, Fine p w c H n m := by
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / loss p w c))]
    with n hn hnl
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1000 * p.d * grain p w / (c * tick p n)))]
    with m hm hmb
  exact ⟨h, hn, hm, by money only [hn, hnl, h.pos, h.weight],
    by money only [hn, hm, hmb, h.pos, h.weight]⟩

lemma fines (p : Param) (s : Finset ℝ) (hs : ∀ c ∈ s, 0 < c) (hH : 0 < H) :
    ∀ᶠ w in atTop, ∃ n m, ∀ c ∈ s, Fine p w c H n m := by
  have aux : ∀ᶠ w in atTop, ∀ c ∈ s, Wide p w c H :=
    (eventually_all_finset s).mpr (fun c hc => wide p (hs c hc) hH)
  filter_upwards [aux] with w hw
  have aux : ∀ᶠ n in atTop, ∀ c ∈ s, ∀ᶠ m in atTop, Fine p w c H n m :=
    (eventually_all_finset s).mpr (fun c hc => (hw c hc).fine)
  obtain ⟨n, hn⟩ := aux.exists
  have aux : ∀ᶠ m in atTop, ∀ c ∈ s, Fine p w c H n m :=
    (eventually_all_finset s).mpr hn
  exact ⟨n, aux.exists⟩

lemma ZoneOK.pos (he : ZoneOK p e) : 0 < e := by money only [he.1]

variable (p)

/-- Horizontal depth for lifting from an age prefix at step j. -/
def pass (n : ℕ) (e : ℝ) (j : ℕ) : ℝ :=
  e - (j+2) * tick p n

/-- Horizontal depth for the converse rank bound at age step j. -/
def over (n : ℕ) (e : ℝ) (j : ℕ) : ℝ :=
  e - (j:ℝ) * tick p n + tick p n

lemma over_anti (hn : 0 < n) : Antitone (over p n e) := by
  intro i j h
  unfold over
  have := tick_pos p hn
  gcongr

lemma pass_ok (he : ZoneOK p e) {j : ℕ} (hj : j < n) :
    pass p n e j ∈ Icc (baseD p) (gate p) := by
  have hn : 0 < n := by omega
  have ht := tick_pos p hn
  constructor
  · have : (j:ℝ) * tick p n ≤ gate p / 1000 := by
      refine le_trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le (α := ℝ) |>.mpr hj.le) ht.le) ?_
      rw [tick, mul_div_cancel₀ _ (by positivity)]
      exact whole_small p
    unfold pass
    linarith [tick_small p hn, he.1, base_small p]
  · exact (sub_le_self _ (by positivity)).trans he.2

lemma over_shift (j : ℕ) : over p n e (j+3) = pass p n e j := by
  unfold over pass
  push_cast
  ring

open scoped BigOperators

lemma over_le (n : ℕ) (e : ℝ) (f : ℝ → ℝ) (hf : ∀ t, f t ∈ Icc 0 1) :
    (𝔼 j : Fin n, f (over p n e j)) ≤
      (𝔼 j : Fin n, f (pass p n e j)) + 3/n := by
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fin,
    ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Fin.sum_univ_eq_sum_range (fun j => f (over p n e j)),
      Fin.sum_univ_eq_sum_range (fun j => f (pass p n e j))]
  calc
    _ ≤ ∑ j ∈ Finset.range (3+n), f (over p n e j) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) (fun j _ _ => (hf _).1)
    _ ≤ _ := by
      rw [Finset.sum_range_add, add_comm]
      refine add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_
      · rw [Nat.add_comm, over_shift]
      · exact (Finset.sum_le_sum fun j _ => (hf _).2).trans (by simp)

/-- Slightly enlarged vertical depth pool. -/
def slack (w c : ℝ) : ℝ := w + 2 * c * A p

/-- Fraction ratio from using slack vertical depth. -/
def stretch (w c : ℝ) : ℝ := (slack p w c / w)^p.d

variable {p}

lemma Wide.slack_pos (h : Wide p w c H) : 0 < slack p w c :=
  add_pos h.pos (mul_pos (mul_pos (by norm_num) h.weight) (A_pos p))

lemma Wide.stretch_pos (h : Wide p w c H) : 0 < stretch p w c :=
  pow_pos (div_pos h.slack_pos h.pos) _

lemma Wide.stretch_le (h : Wide p w c H) :
    stretch p w c ≤ 1 + 3 * loss p w c := by
  have hratio : slack p w c / w ≤ exp (2*c*A p / w) := by
    rw [slack, add_div, div_self h.pos.ne', add_comm]
    exact add_one_le_exp _
  have hl := h.loss_pos
  have hh := h.loss_le
  refine (pow_le_pow_left₀ (div_pos h.slack_pos h.pos).le hratio p.d).trans ?_
  rw [← Real.exp_nat_mul,
    show (p.d : ℝ) * (2*c*A p/w) = 2 * loss p w c by unfold loss; ring]
  refine (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - 2 * loss p w c)]
  nlinarith

lemma Fine.ratio (h : Fine p w c H n m) (e : ℝ)
    (f : ℝ → ℝ) (hf : ∀ t, f t ∈ Icc 0 1) :
    stretch p w c * (𝔼 j : Fin n, f (over p n e j)) ≤
      (𝔼 j : Fin n, f (pass p n e j)) + c / (height p w + H) := by
  refine (mul_le_mul_of_nonneg_right h.stretch_le
    (Finset.expect_nonneg fun j _ => (hf _).1)).trans ?_
  rw [add_mul, one_mul]
  have : NeZero n := ⟨h.steps.ne'⟩
  refine (add_le_add (over_le p n e f hf) (mul_le_mul_of_nonneg_left
    (Finset.expect_le Finset.univ_nonempty fun j _ => (hf _).2)
    (by linarith [h.loss_pos]))).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl (le_trans ?_ h.ok)
  rw [show (3:ℝ)/n = 3 * (1/n) by ring]
  linarith [h.age, h.loss_pos]

variable (p)

/-- Logarithmic parameter in amplified cost. -/
def powCount : ℕ := (100 * Param.B) * p.t

lemma powers : 1e10 * (p.d : ℝ)^3 * A p ≤ 2 ^ powCount p * gate p := by
  have : (p.D : ℝ) = 2 ^ powCount p := by
    rw [p.D_dyadic, powCount]; push_cast; rfl
  rw [← this]
  money

lemma amplified {C : ℝ} (h : C ≤ (p.t : ℝ)) :
    C * (3 + (10/p.P + gate p) * (powCount p + 1 : ℝ)^2) ≤ p.L := by
  rw [powCount]
  push_cast
  money

end OAI.NumberTheory.BSD.RADCOM.C14.Terrain
