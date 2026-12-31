module

public import OAI.NumberTheory.Langlands.Degree.DegreeSlice
public import OAI.NumberTheory.Langlands.Degree.OptInterval

/-!
# Optimizer inequalities at finite-degree cuts

Real-valued gain and upside/downside are convenient for some mixed
rank and degree estimates, on the finite-degree sublattice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

variable {L : Type*} [CompleteLattice L] [Ranked L]
variable (D : Degree L) {a b c x y : L}

/-- A cut has finite degree. -/
abbrev Paid (x : L) : Prop := D x ≠ ⊥

/-- Gain (finite reward). -/
def gain (t : ℝ) (x : L) : ℝ := (D x).toReal + t * rk x

/-- Capacity relative to the left endpoint. -/
def upside (a b : L) (t : ℝ) : ℝ :=
  (D.optVal a b t).toReal - D.gain t a

/-- Capacity relative to the right endpoint. -/
def downside (a b : L) (t : ℝ) : ℝ :=
  (D.optVal a b t).toReal - D.gain t b

theorem paid_bot : D.Paid ⊥ := D.bot_ne_bot

theorem paid_top : D.Paid ⊤ := D.top_ne_bot

variable {D} in
theorem Paid.sup (hx : D.Paid x) (hy : D.Paid y) : D.Paid (x ⊔ y) :=
  (D.finite_sup_inf hx hy).1

variable {D} in
theorem Paid.inf (hx : D.Paid x) (hy : D.Paid y) : D.Paid (x ⊓ y) :=
  (D.finite_sup_inf hx hy).2

theorem coe_gain (t : ℝ) (hx : D.Paid x) :
    (D.gain t x : EReal) = D.reward t x := by
  rw [gain, EReal.coe_add, D.coe_of_ne_bot hx]
  rfl

theorem gain_sup_inf [CutOK L] (t : ℝ) (hx : D.Paid x) (hy : D.Paid y) :
    D.gain t x + D.gain t y ≤ D.gain t (x ⊔ y) + D.gain t (x ⊓ y) := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add,
    D.coe_gain t hx, D.coe_gain t hy, D.coe_gain t (hx.sup hy),
    D.coe_gain t (hx.inf hy)]
  exact D.reward_supermod t x y

theorem gain_shift (t s : ℝ) (x : L) :
    D.gain t x = D.gain s x + (t - s) * rk x := by
  rw [gain, gain]
  ring

variable [CutOK L]

@[simp] theorem gain_bot (t : ℝ) : D.gain t ⊥ = 0 := by simp [gain]

theorem gain_le_val (t : ℝ) (hx : D.Paid x) (ha : a ≤ x) (hb : x ≤ b) :
    D.gain t x ≤ (D.optVal a b t).toReal := by
  rw [← EReal.coe_le_coe_iff, D.coe_gain _ hx,
    EReal.coe_toReal (D.optVal_ne_top a b t) (D.optVal_ne_bot ⟨ha, hb⟩ hx t)]
  exact D.reward_le_optVal ⟨ha, hb⟩ t

theorem val_witness (t : ℝ) (hx : D.Paid x) (ha : a ≤ x) (hb : x ≤ b) :
    ∃ y, D.Paid y ∧ a ≤ y ∧ y ≤ b ∧ (D.optVal a b t).toReal = D.gain t y := by
  obtain ⟨⟨h, k⟩, he⟩ := D.botOpt_mem (ha.trans hb) t
  have hv := D.optVal_ne_bot ⟨ha, hb⟩ hx t
  rw [← he, ne_eq, reward_eq_bot] at hv
  refine ⟨_, hv, h, k, ?_⟩
  rw [← he, ← D.coe_gain _ hv, EReal.toReal_coe]

theorem le_upside (t : ℝ) (hx : D.Paid x) (ha : a ≤ x) (hb : x ≤ b) :
    D.gain t x - D.gain t a ≤ D.upside a b t :=
  sub_le_sub (D.gain_le_val t hx ha hb) le_rfl

theorem le_downside (t : ℝ) (hx : D.Paid x) (ha : a ≤ x) (hb : x ≤ b) :
    D.gain t x - D.gain t b ≤ D.downside a b t :=
  sub_le_sub (D.gain_le_val t hx ha hb) le_rfl

theorem upside_nonneg (t : ℝ) (ha : D.Paid a) (hab : a ≤ b) :
    0 ≤ D.upside a b t := by
  simpa only [sub_self] using D.le_upside t ha le_rfl hab

theorem downside_nonneg (t : ℝ) (hb : D.Paid b) (hab : a ≤ b) :
    0 ≤ D.downside a b t := by
  simpa only [sub_self] using D.le_downside t hb hab le_rfl

theorem upside_le {t r : ℝ} (ha : D.Paid a) (hab : a ≤ b)
    (h : ∀ x, D.Paid x → a ≤ x → x ≤ b → D.gain t x - D.gain t a ≤ r) :
    D.upside a b t ≤ r := by
  obtain ⟨x, hx, hx₁, hx₂, e⟩ := D.val_witness t ha le_rfl hab
  rw [upside, e]
  exact h x hx hx₁ hx₂

theorem downside_le {t r : ℝ} (hb : D.Paid b) (hab : a ≤ b)
    (h : ∀ x, D.Paid x → a ≤ x → x ≤ b → D.gain t x - D.gain t b ≤ r) :
    D.downside a b t ≤ r := by
  obtain ⟨x, hx, hx₁, hx₂, e⟩ := D.val_witness t hb hab le_rfl
  rw [downside, e]
  exact h x hx hx₁ hx₂

omit [CutOK L] in
theorem downside_eq_upside (a b : L) (t : ℝ) :
    D.downside a b t = D.upside a b t + D.gain t a - D.gain t b := by
  rw [downside, upside]
  ring

theorem downside_antitone (hb : D.Paid b) (hab : a ≤ b) :
    Antitone (D.downside a b) := by
  intro s t h
  apply D.downside_le hb hab
  intro x hx ha hb
  rw [D.gain_shift t s x, D.gain_shift t s b]
  linarith only [D.le_downside s hx ha hb,
    mul_le_mul_of_nonneg_left (rk_mono hb) (sub_nonneg.mpr h)]

theorem downside_split (t : ℝ) (hb : D.Paid b) (hab : a ≤ b) (hbc : b ≤ c) :
    D.downside a c t ≤ D.downside a b t + D.downside b c t := by
  obtain ⟨x, hx, hax, hxc, h⟩ := D.val_witness t hb hab hbc
  rw [downside, h]
  linarith only [D.gain_sup_inf t hx hb,
    D.le_downside t (hx.inf hb) (le_inf hax hab) inf_le_right,
    D.le_downside t (hx.sup hb) le_sup_right (sup_le hxc hbc)]

@[simp] theorem upside_bot (b : L) (t : ℝ) :
    D.upside ⊥ b t = D.capacity b t := by
  rw [upside, optVal_bot, EReal.toReal_coe, gain_bot, sub_zero]

theorem downside_bot (b : L) (t : ℝ) :
    D.downside ⊥ b t = D.capacity b t - D.gain t b := by
  rw [downside, optVal_bot, EReal.toReal_coe]

theorem gain_le_capacity (t : ℝ) (hx : D.Paid x) (hb : x ≤ b) :
    D.gain t x ≤ D.capacity b t := by
  simpa only [gain_bot, sub_zero, upside_bot] using D.le_upside t hx bot_le hb

/-- The cost of adjoining a paid cut is at most its absolute downside. -/
theorem gain_sup_le (t : ℝ) (hx : D.Paid x) (hy : D.Paid y) :
    D.gain t x ≤ D.gain t (x ⊔ y) + D.downside ⊥ y t := by
  linarith only [D.le_downside t (hx.inf hy) bot_le inf_le_right,
    D.gain_sup_inf t hx hy]

end OAI.NumberTheory.Langlands.Degree
