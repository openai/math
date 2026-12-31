module

public import OAI.NumberTheory.Langlands.ED.Row
import OAI.NumberTheory.Langlands.ED.Width.WidthPolar

/-! # Square steps

Elementary numerical facts on twice-square steps. Used on lengths, degrees and
calls on the way to single-column reduction. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open ED

variable {d : Type}

lemma twice_smul (u : d → GaussRat) (a : ℚ) :
    twice (a • u) = a ^ 2 • twice u := by
  rw [twice, twice, Width.sq_smul, smul_comm]

/-- Induct on widths from any width, with steps up or down by twice a square. -/
lemma twice_steps [Finite d] {P : Width d → Prop} {V : Width d}
    (hp : P V)
    (up : ∀ W u, P W → P (W + twice u))
    (dn : ∀ W u, P (W + twice u) → P W) (W : Width d) : P W := by
  suffices h : ∀ U S : Width d, P S ↔ P (S + (2 : ℚ) • U) by
    have m := (h ((2 : ℚ)⁻¹ • (W - V)) V).mp hp
    rwa [smul_inv_smul₀ (by decide : (2 : ℚ) ≠ 0), add_sub_cancel] at m
  intro U
  induction U using Width.sq_induction with
  | square u => exact fun S => ⟨up S u, dn S u⟩
  | add A B h k => intro S; rw [smul_add, ← add_assoc]; exact (h _).trans (k _)
  | neg A h =>
    intro S
    conv_rhs => rw [h]
    rw [add_assoc, ← smul_add, neg_add_cancel, smul_zero, add_zero]

/-- Midpoint convexity on a twice-square step grid. -/
def CV (F : Width d → ℝ) : Prop :=
  ∀ W u, 2 * F (W + twice u) ≤ F W + F (W + twice u + twice u)

namespace CV

variable {F : Width d → ℝ}

lemma midpoint (h : CV F) (W : Width d) (u : d → GaussRat) :
    2 * F W ≤ F (W - twice u) + F (W + twice u) := by
  simpa only [sub_add_cancel] using h (W - twice u) u

lemma reflect (h : CV F) : CV (fun W => F (-W)) := by
  intro W u
  have e := h.midpoint (-(W + twice u)) u
  rw [← neg_add', show -(W + twice u) + twice u = -W by abel,
    add_comm (F _)] at e
  exact e

private lemma estimate {g : ℕ → ℝ} (hm : Monotone (fun n => g (n+1) - g n)) (n : ℕ) :
    g 0 + n * (g 1 - g 0) ≤ g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : g (0+1) - _ ≤ _ := hm (Nat.zero_le n)
    rw [Nat.cast_succ]; linarith

/-- Boundedness on decreasing square-steps implies monotonicity forwards. -/
lemma incr (h : CV F) (hb : ∀ W, ∃ C, ∀ u, F (W - twice u) ≤ C)
    (W) (u) : F W ≤ F (W + twice u) := by
  let V := W + twice u
  let g (n : ℕ) := F (V - n • twice u)
  have m : Monotone (fun n => g (n+1) - g n) := by
    refine monotone_nat_of_le_succ ?_
    intro n
    dsimp [g]
    simp only [succ_nsmul, ← sub_sub]
    have r := h.midpoint (V - n • twice u - twice u) u
    rw [sub_add_cancel] at r
    linarith
  obtain ⟨C, hC⟩ := hb V
  suffices t : g 1 ≤ g 0 by simpa [g, V] using t
  by_contra! p
  obtain ⟨n, hn⟩ := exists_nat_gt ((C - g 0)/(g 1 - g 0))
  have e := estimate m (n^2)
  have c : g (n^2) ≤ C := by
    have t := hC ((n : ℚ) • u)
    rw [twice_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at t; exact t
  have r : (n : ℝ) ≤ ((n^2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow (by decide) n
  have := (div_lt_iff₀ (sub_pos.mpr p)).mp (hn.trans_le r)
  linarith

lemma decr (h : CV F) (hb : ∀ W, ∃ C, ∀ u, F (W + twice u) ≤ C)
    (W) (u) : F (W + twice u) ≤ F W := by
  have k : ∀ W, ∃ C, ∀ u, F (-(W - twice u)) ≤ C := by
    intro V
    simpa only [sub_eq_add_neg, neg_add, neg_neg] using hb (-V)
  simpa using h.reflect.incr k (-(W + twice u)) u

/-- A bounded-above such function on the whole width space is constant. -/
lemma const [Finite d] (h : CV F) {C} (hb : ∀ W, F W ≤ C) (W V) : F W = F V := by
  have e := fun W u => le_antisymm
    (h.incr (fun _ => ⟨C, fun _ => hb _⟩) W u) (h.decr (fun _ => ⟨C, fun _ => hb _⟩) W u)
  exact twice_steps (P := fun V => F W = F V) (V := W) rfl
    (fun _ _ r => r.trans (e ..)) (fun _ _ r => r.trans (e ..).symm) V

end CV

/-- Affine on the same grids. -/
def FA (F : Width d → ℝ) : Prop :=
  ∀ W u, 2 * F (W + twice u) = F W + F (W + twice u + twice u)

namespace FA

variable {F : Width d → ℝ}

lemma cv (h : FA F) : CV F := fun _ _ => (h ..).le

lemma neg (h : FA F) : FA (fun W => - F W) := by
  intro W u
  change 2 * -_ = -_ + -_
  rw [mul_neg, h, neg_add]

lemma diff (h : FA F) (V) : FA (fun W => F (W + V) - F W) := by
  intro W u
  have r := h (W + V) u
  rw [add_right_comm W V, add_right_comm _ V] at r
  dsimp
  linarith [h W u]

/-- Such nonnegative function constant. -/
lemma const [Finite d] (h : FA F) (hb : ∀ W, 0 ≤ F W) (W V) : F W = F V :=
  neg_injective (h.neg.cv.const (fun U => neg_nonpos.mpr (hb U)) W V)

/-- Such function monotone on square steps is actually affine-linear. -/
lemma add [Finite d] (h : FA F) (hb : ∀ W u, F W ≤ F (W + twice u)) (W V) :
    F (W + V) + F 0 = F W + F V := by
  have e : ∀ V u, F (W + (V + twice u)) - F (W + V) = F (V + twice u) - F V := by
    intro V u
    rw [← add_assoc]
    exact (h.diff _).const (fun Z => sub_nonneg.mpr (hb Z u)) _ _
  refine twice_steps (P := fun V => F (W + V) + F 0 = F W + F V) (V := 0) (by simp) ?_ ?_ V <;>
    intro V u r <;> linarith [e V u]

end FA
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
