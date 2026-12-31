module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Slides
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Repetition along depth windows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

/-- Rank-like interval functional: superadditive variant of Slides.
Comparisons given in the geometry needed: prefix vs suffix (possibly
overlapping) of a common interval. -/
structure Repeats (f : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ {a b}, a ≤ b → 0 ≤ f a b
  superadd : ∀ {a b c}, a ≤ b → b ≤ c → f a b + f b c ≤ f a c
  pre : ∀ {a b c d}, a ≤ b → b ≤ d → a ≤ c → c ≤ d → d-c < b-a → f c d ≤ f a b
  post : ∀ {a b c d}, a ≤ b → b ≤ d → a ≤ c → c ≤ d → b-a < d-c → f a b ≤ f c d

namespace Repeats

variable {f : ℝ → ℝ → ℝ} (h : Repeats f)

include h

lemma self (a : ℝ) : f a a = 0 :=
  le_antisymm (by linarith [h.superadd (le_refl a) le_rfl]) (h.nonneg le_rfl)

lemma slides (add : ∀ {a b c}, a ≤ b → b ≤ c → f a b + f b c = f a c) : Slides f where
  nonneg := h.nonneg
  add := add
  shift hab hac hlt := h.post hab (by linarith) hac.le (by linarith) hlt
  back {a b c d} hab hca hlt := by
    rcases le_total d b with hd|hd
    · exact h.pre (by linarith) hd hca.le hab hlt
    · linarith [h.superadd hab hd, h.superadd hca.le (hab.trans hd), h.nonneg hd, h.nonneg hca.le]

/-- Remove bounded endpoint errors by extending at the head. -/
lemma remove {g : ℝ → ℝ → ℝ} (hg : Slides g)
    {A B : ℝ} (hA : 0 ≤ A)
    {a b : ℝ} (hab : a ≤ b)
    (upper : ∃ C, ∀ u ≤ a, A * f u b ≤ B * g u b + C) :
    A * f a b ≤ B * g a b := by
  obtain ⟨C,hC⟩ := upper
  by_contra! hlt
  -- tile n copies, giving each duration a margin of 1/n
  have hpos := sub_pos.mpr hlt
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0
    ((B*g a b + B*g 0 1 + C) / (A*f a b - B*g a b)))
  rw [max_lt_iff, div_lt_iff₀ hpos] at hn
  let t := b-a + (n:ℝ)⁻¹
  have ht : b-a < t := lt_add_of_pos_right _ (inv_pos.mpr hn.1)
  have ht0 := (sub_nonneg.mpr hab).trans ht.le
  let u (k : ℕ) := a - k*t
  have le (k) : u k ≤ a := sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) ht0)
  have rep (k : ℕ) : k * f a b ≤ f (u k) b := by
    induction k with
    | zero => rw [Nat.cast_zero, zero_mul]; exact h.nonneg ((le _).trans hab)
    | succ k ih =>
      have eq : u k - u (k+1) = t := by dsimp [u]; push_cast; ring
      have hu : u (k+1) ≤ u k := sub_nonneg.mp (eq.symm ▸ ht0)
      have hv := (le k).trans hab
      rw [Nat.cast_add_one, add_mul, one_mul, add_comm]
      exact (add_le_add (h.pre hu hv (le _) hab (ht.trans_eq eq.symm)) ih).trans
        (h.superadd hu hv)
  have val : g (u n) b = g a b + n * g a b + g 0 1 := by
    rw [hg.linear ((le _).trans hab), hg.linear hab]
    dsimp [u,t]
    rw [mul_add, mul_inv_cancel₀ hn.1.ne']
    ring
  have clash := (mul_le_mul_of_nonneg_left (rep n) hA).trans (hC _ (le _))
  rw [val] at clash
  linarith only [clash, hn.2]

end Repeats
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
