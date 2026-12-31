module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise.Label
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Grade increment and real telescoping
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

open scoped Ac
variable {C : Ac} [Abel C] [Measured C]
local notation "L" => (len C)
local notation "ℓ" => Length.sb (len C)
local notation "λₗ" => Length.rk (len C)

variable {A B X A' B' X' : C}

omit [Measured C] in
lemma cut_push {p : Mor X A} {p' : Mor X' A'} {f : Mor X X'} {g : Mor A A'}
    (cp : p ≫ₐ g = f ≫ₐ p') :
    p.push f.ker ≤ g.ker := by
  rw [Mor.push_le_iff, ← Mor.ker_seq, cp]
  exact Mor.ker_le_seq ..

/-- Peel off one grade. -/
lemma increment
    {v : Mor B X} {p : Mor X A} (epi : p.Epic) (ex : v.range = p.ker)
    {v' : Mor B' X'} (mono : v'.Monic)
    {f : Mor X X'} {h : Mor B B'} (cv : v ≫ₐ f = h ≫ₐ v') :
    λₗ f - λₗ h = L A - ℓ (p.push f.ker) := by
  rw [← (L).rk_epic epi, ← restrict_loss, ← ex, ← Mor.range_seq, cv, ← Length.rk,
    (L).rk_seq_monic h mono]

lemma grade_le
    {v : Mor B X} {p : Mor X A} (epi : p.Epic) (ex : v.range = p.ker)
    {v' : Mor B' X'} (mono : v'.Monic) {p' : Mor X' A'}
    {f : Mor X X'} {h : Mor B B'} {g : Mor A A'}
    (cv : v ≫ₐ f = h ≫ₐ v') (cp : p ≫ₐ g = f ≫ₐ p') :
    λₗ h + λₗ g ≤ λₗ f := by
  linarith [increment epi ex mono cv, (L).sb_mono (cut_push cp), (L).ker_add_rk g]

/-- Beat an additive constant. -/
lemma slope_compare {x y err : ℝ}
    (h : ∀ n : ℕ, 0 < n → n * x ≤ n * y + err) :
    x ≤ y := by
  by_contra! gt
  obtain ⟨n, hn⟩ := exists_nat_gt (max (err / (x-y)) 0)
  rw [max_lt_iff, div_lt_iff₀ (sub_pos.mpr gt), Nat.cast_pos] at hn
  linarith [h n hn.2]

/-- Telescope at positive thickness b, starting at a.
Use on the kernel loss expressed by `increment`. -/
lemma telescope {a b s g : ℝ} (hb : 0 ≤ b) (f : ℝ → ℝ)
    (up : ∀ x ≥ a, f x ≤ x * g) (lo : ∀ x ≥ a, s ≤ f (x+b) - f x) :
    s ≤ b * g := by
  refine slope_compare (err := a*g - f a) (fun n hn => ?_)
  clear hn
  have dx (m : ℕ) : a ≤ a + m*b := le_add_of_nonneg_right (mul_nonneg m.cast_nonneg hb)
  have h : n*s ≤ f (a + n*b) - f a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul _ _ b, one_mul, ← add_assoc]
      linarith [lo _ (dx n)]
  linarith [up _ (dx n)]

def Adds (f : ℝ → ℝ) : Prop :=
  ∀ b a : ℝ, 0 < b → b < a → f (a-b) + f b ≤ f a

lemma Adds.plus {f : ℝ → ℝ} (h : Adds f) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f x + f y ≤ f (x+y) := by
  simpa using h y (x+y) hy (by linarith)

lemma Adds.repeat_block {f : ℝ → ℝ} (h : Adds f) {b : ℝ} (hb : 0 < b)
    {n : ℕ} (hn : 0 < n) : n * f b ≤ f (n*b) := by
  induction n with
  | zero => cases hn
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl|hn'
    · simp
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    exact (add_le_add_left (ih hn') _).trans (h.plus (mul_pos (by exact_mod_cast hn') hb) hb)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
