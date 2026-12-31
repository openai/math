module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Light
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.LocalBasic

/-!
# Rounded leg index and band equations

Local frequency cursors for TP envelope placement and leg jets.
Our bands are open-left closed-right: normalize a ray to `exp(-t)` at
time `0 ≤ t < log p`; as t increases each local leg frequency decreases,
entering the band at its upper endpoint. Thus membership is a
right-continuous step, convenient for ray rasterization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Local BKF

variable (p : ℕ) [Fact p.Prime]

private theorem one_p : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
private theorem pos_p : 0 < (p : ℝ) := lt_trans zero_lt_one (one_p p)

variable {p}

private theorem one_le_ph (r : Ray p) : 1 ≤ (p : ℝ) * r.h := by
  rw [mul_comm, ← div_le_iff₀ (pos_p p), one_div]
  exact r.inv_lt_h.le

private theorem freq_mono (r : Ray p) {i j : ℤ} (h : i ≤ j) :
    (p : ℝ) ^ i * r.h ≤ (p : ℝ) ^ j * r.h :=
  mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (one_p p).le h) r.h_pos.le

private theorem from_bounds (r : Ray p) {a : ℝ} (i : ℤ)
    (h : (p : ℝ) ^ i * r.h ≤ a) (H : a < (p : ℝ) ^ (i + 1) * r.h) (k : ℤ) :
    (k : Cut) < (↑(i + 1 : ℤ) : Cut) ↔ (p : ℝ) ^ k * r.h ≤ a := by
  rw [WithBot.coe_lt_coe]
  constructor
  · intro e; exact (freq_mono r (show k ≤ i by omega)).trans h
  · contrapose!
    exact fun e ↦ H.trans_le (freq_mono r e)

variable (p)

theorem staircase (a : ℝ) :
    ∃ f : Steps (Ray p) Cut, ∀ r k, (↑(k : ℤ) : Cut) < f r ↔ (p : ℝ) ^ k * r.h ≤ a := by
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨Steps.const ⊥, fun r k ↦ ⟨fun h ↦ (not_lt_bot h).elim, fun H ↦ ?_⟩⟩
    exact False.elim <| (mul_pos (zpow_pos (pos_p p) k) r.h_pos).not_ge (H.trans ha)
  obtain ⟨i, hi, hi'⟩ := exists_mem_Ico_zpow ha (one_p p)
  classical
  let U : Sector p := (Sector.speedLe (a / (p : ℝ) ^ (i + 1)))ᶜ
  let v (b : Prop) : Cut := if b then ↑(i + 1 : ℤ) else ↑(i + 1 + 1 : ℤ)
  refine ⟨⟨_, U.step.map v⟩, fun r k ↦ ?_⟩
  have m : r ∈ U ↔ a < (p : ℝ) ^ (i + 1) * r.h := by
    simp [U, div_lt_iff₀ (zpow_pos (pos_p p) _), mul_comm]
  change (k : Cut) < v (r ∈ U) ↔ _
  unfold v
  split
  next hr =>
    exact from_bounds r i ((mul_le_of_le_one_right (zpow_pos (pos_p p) i).le
      r.h_le_one).trans hi) (m.mp hr) k
  next hr =>
    refine from_bounds r (i + 1) (le_of_not_gt (hr ∘ m.mpr)) (hi'.trans_le ?_) k
    conv_rhs => rw [zpow_add_one₀ (pos_p p).ne', mul_assoc]
    exact le_mul_of_one_le_right (zpow_pos (pos_p p) _).le (one_le_ph r)

/-- Local index breaking just to the right of `a`: frequency `p^k · r.h` is
in the band (a,b] iff `ix p a r ≤ k < ix p b r`. -/
def ix (a : ℝ) : Steps (Ray p) Cut := (staircase p a).choose

variable {p} {r : Ray p} {a b : ℝ} {k : ℤ}

theorem lt_ix : (k : Cut) < ix p a r ↔ (p : ℝ) ^ k * r.h ≤ a :=
  (staircase p a).choose_spec r k

theorem ix_le : ix p a r ≤ (k : Cut) ↔ a < (p : ℝ) ^ k * r.h := by
  rw [← not_lt, lt_ix, not_le]

theorem cut_le {x y : Cut} (h : ∀ k : ℤ, (k : Cut) < x → (k : Cut) < y) : x ≤ y := by
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe x =>
    have hx : (↑(x - 1 : ℤ) : Cut) < y := h _ (WithBot.coe_lt_coe.mpr (by omega))
    induction y using WithBot.recBotCoe with
    | bot => exact (not_lt_bot hx).elim
    | coe y =>
      rw [WithBot.coe_lt_coe] at hx
      exact WithBot.coe_le_coe.mpr (by omega)

@[simp] theorem ix_bot : ix p a r = ⊥ ↔ a ≤ 0 := by
  constructor
  · intro h
    by_contra! ha
    obtain ⟨k, hk, -⟩ := exists_mem_Ico_zpow ha (one_p p)
    have : (k : Cut) < ix p a r := lt_ix.mpr
      ((mul_le_of_le_one_right (zpow_pos (pos_p p) k).le r.h_le_one).trans hk)
    rw [h] at this
    exact not_lt_bot this
  · intro h
    refine bot_unique (cut_le (fun i hi ↦ False.elim ?_))
    exact (mul_pos (zpow_pos (pos_p p) i) r.h_pos).not_ge ((lt_ix.mp hi).trans h)

@[simp] theorem ix_zero (r : Ray p) : ix p 0 r = ⊥ := ix_bot.mpr le_rfl

theorem ix_mono (r : Ray p) (h : a ≤ b) : ix p a r ≤ ix p b r :=
  cut_le fun _ hi ↦ lt_ix.mpr ((lt_ix.mp hi).trans h)

theorem ix_coe (r : Ray p) (ha : 0 < a) : ∃ k : ℤ, ix p a r = k := by
  have h := mt (@ix_bot p _ r a).mp ha.not_ge
  generalize ix p a r = x at *
  induction x using WithBot.recBotCoe <;> simp_all

/-- Frequency at a positive cutoff. -/
theorem ix_freq (r : Ray p) (ha : 0 < a) :
    hz p (ix p a r) * r.h ∈ Set.Ioc a ((p : ℝ) * a) := by
  obtain ⟨k, hk⟩ := ix_coe r ha
  rw [hk, hz_coe]
  refine ⟨ix_le.mp hk.le, ?_⟩
  have : (↑(k - 1 : ℤ) : Cut) < ix p a r := by
    rw [hk, WithBot.coe_lt_coe]; omega
  have h := mul_le_mul_of_nonneg_left (lt_ix.mp this) (pos_p p).le
  rwa [← mul_assoc, mul_comm (p : ℝ) ((p : ℝ) ^ (k - 1)), ← zpow_add_one₀ (pos_p p).ne',
    sub_add_cancel] at h

theorem ix_hz (r : Ray p) (a) :
    hz p (ix p a r) ≤ (p : ℝ) ^ 2 * max a 0 := by
  rcases le_or_gt a 0 with h | h
  · rw [ix_bot.mpr h, hz_bot, max_eq_right h, mul_zero]
  · apply le_of_mul_le_mul_right _ r.h_pos
    refine (ix_freq r h).2.trans ?_
    rw [max_eq_left h.le, sq, mul_assoc (p : ℝ), mul_comm (p : ℝ) ((p : ℝ) * a), mul_assoc]
    exact le_mul_of_one_le_right (mul_pos (pos_p p) h).le (one_le_ph r)

theorem ix_scale (r : Ray p) (a) (m : ℤ) :
    ix p ((p : ℝ) ^ m * a) r = ix p a r + (m : Cut) := by
  have h (i : ℤ) : (i : Cut) < ix p a r + (m : Cut) ↔
      (↑(i - m : ℤ) : Cut) < ix p a r := by
    generalize ix p a r = x
    induction x using WithBot.recBotCoe with
    | bot => simp
    | coe x =>
      rw [← WithBot.coe_add, WithBot.coe_lt_coe, WithBot.coe_lt_coe, sub_lt_iff_lt_add]
  have t (i : ℤ) : (i : Cut) < ix p ((p : ℝ) ^ m * a) r ↔ (i : Cut) < ix p a r + (m : Cut) := by
    rw [h, lt_ix, lt_ix, zpow_sub₀ (pos_p p).ne', div_mul_eq_mul_div,
      div_le_iff₀ (zpow_pos (pos_p p) _), mul_comm a]
  exact le_antisymm (cut_le fun i ↦ (t i).mp) (cut_le fun i ↦ (t i).mpr)

theorem ix_p (r : Ray p) (a) :
    ix p ((p : ℝ) * a) r = ix p a r + 1 := by simpa using ix_scale r a 1

/-- Within one period, a nonempty jump is exactly one step. -/
theorem ix_step (h : b ≤ (p : ℝ) * a) (hne : ix p a r < ix p b r) :
    ∃ i : ℤ, ix p a r = i ∧ ix p b r = ↑(i + 1 : ℤ) := by
  have H : ix p b r ≤ ix p a r + 1 := by rw [← ix_p]; exact ix_mono r h
  generalize ix p a r = x, ix p b r = y at *
  induction y using WithBot.recBotCoe with
  | bot => exact (not_lt_bot hne).elim
  | coe y =>
    induction x using WithBot.recBotCoe with
    | bot => simp at H
    | coe x =>
      rw [WithBot.coe_lt_coe] at hne
      have H' : y ≤ x + 1 := WithBot.coe_le_coe.mp (by rwa [WithBot.coe_add, WithBot.coe_one])
      exact ⟨x, rfl, congrArg _ (show y = x + 1 by omega)⟩

theorem ix_step_at (h : b ≤ (p : ℝ) * a)
    (hk : (p : ℝ) ^ k * r.h ∈ Set.Ioc a b) :
    ix p a r = k ∧ ix p b r = ↑(k + 1 : ℤ) := by
  have lo := ix_le.mpr hk.1
  have hi := lt_ix.mpr hk.2
  obtain ⟨i, ai, bi⟩ := ix_step h (lo.trans_lt hi)
  rw [ai, WithBot.coe_le_coe] at lo
  rw [bi, WithBot.coe_lt_coe] at hi
  have : k = i := by omega
  subst i
  exact ⟨ai, bi⟩

/-- Equation of the leg band (a,b] (meaningful for `a ≤ b`). -/
def leg (p : ℕ) [Fact p.Prime] (a b : ℝ) : Light p :=
  Steps.map₂ (ix p a) (ix p b) (jump p)

theorem leg_apply (r : Ray p) (a b : ℝ) :
    leg p a b r = jump p (ix p a r) (ix p b r) := rfl

end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
