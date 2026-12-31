module

public import OAI.NumberTheory.Langlands.IndepPair.Stripe
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity

/-!
# Threshold estimates for the witness label

Paper 2 §19 (Witness theorem). Iterating the tensor product of a cut family, we
produce auxiliary failure-threshold cuts. There's an exponential-moment bound for
the rank of the intersection of two such cuts, and another for the loss of the
tensor-power cut through such a threshold. These are close to standard Chernoff
bounds, but we allow slack so that we can operate directly in lattice algebra
(the manuscript uses also the two-flag law).

Here we just use repeated independent pairs of ranked lattices; no wire system yet.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Witness

open NumberTheory.Langlands

theorem gap_inf {L : Type*} [Lattice L] [Ranked L] (u v x y : L) :
    gap (u ⊓ v) (x ⊓ y) ≤ gap u x + gap v y :=
  (le_add_of_nonneg_left (gap_nonneg _ _)).trans (gap_sup_add_gap_inf u v x y)

theorem rk_le_gap_add {L : Type*} [Lattice L] [Ranked L] (x y : L) :
    rk x ≤ gap x y + rk y := by
  rw [gap_eq, sub_add_cancel]
  exact rk_mono le_sup_left

theorem rk_overlap {L : Type*} [Lattice L] [Ranked L] (u v x y : L) :
    rk (u ⊓ v) ≤ gap u x + gap v y + rk (x ⊓ y) :=
  (rk_le_gap_add _ _).trans (add_le_add (gap_inf u v x y) le_rfl)

variable {L M N : Type*}
  [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M]
  [Lattice N] [BoundedOrder N] [Ranked N]
  (P : IndepPair L M N)

/-- Testing for at most `j` failures after the new trial. `a` is the old threshold at
`j`, `b` the old threshold at `j - 1`, `x` the new success condition. -/
private def step (a b : L) (x : M) : N :=
  P.left a ⊓ (P.left b ⊔ P.right x)

/-- Recursion for tail loss. -/
private theorem gap_step (v : L) (y : M) (a b : L) (x : M) :
    gap (P.rect v y) (step P a b x) ≤ gap v a * rk y + gap v b * gap y x := by
  have hi : P.rect v y ⊓ P.left a = P.rect (v ⊓ a) y := by
    rw [← P.rect_top, P.rect_inf_rect, inf_top_eq]
  have h := gap_inf (P.rect v y) (P.rect v y) (P.left a) (P.left b ⊔ P.right x)
  rw [inf_idem, P.gap_rect_stripe, show gap (P.rect v y) (P.left a) =
    gap v a * rk y by rw [gap, hi, P.rk_rect, P.rk_rect, ← sub_mul]; rfl] at h
  exact h

private theorem loss_stripe (hbot : rk (⊥ : N) = 0) (w a : L) (x : M) :
    gap (P.left w ⊓ (P.left a ⊔ P.right x)) (P.right x) ≤ rk (P.left (w ⊓ a)) := by
  rw [← P.rect_top w, P.rect_inf_stripe, P.rect_top, top_inf_eq, gap_eq,
    sup_assoc, sup_eq_right.mpr (show P.rect w x ≤ P.right x from inf_le_right),
    ← gap_eq, gap]
  exact sub_le_self _ (hbot ▸ rk_mono bot_le)

/-- Recursion for pair intersection. -/
private theorem rk_step (hbot : rk (⊥ : N) = 0) (a b c d : L) (x y : M) :
    rk (step P a b x ⊓ step P c d y) ≤
      rk (b ⊓ c) * rk (⊤ : M) + rk (a ⊓ d) * rk (⊤ : M) + rk (a ⊓ c) * rk (x ⊓ y) := by
  let z := step P a b x ⊓ step P c d y
  have hz : z ≤ P.left (a ⊓ c) := by
    rw [map_inf]
    exact inf_le_inf inf_le_left inf_le_left
  have hx : gap z (P.right x) ≤ rk (b ⊓ c) * rk (⊤ : M) := by
    rw [← P.rk_left, inf_comm b]
    have h : z ≤ P.left c ⊓ (P.left b ⊔ P.right x) :=
      le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_right)
    exact (gap_mono_left h _).trans (loss_stripe P hbot _ _ _)
  have hy : gap z (P.right y) ≤ rk (a ⊓ d) * rk (⊤ : M) := by
    rw [← P.rk_left]
    have h : z ≤ P.left a ⊓ (P.left d ⊔ P.right y) :=
      le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
    exact (gap_mono_left h _).trans (loss_stripe P hbot _ _ _)
  have h := gap_inf z z (P.right x) (P.right y)
  rw [inf_idem, ← map_inf, gap] at h
  rw [← P.rk_rect (a ⊓ c), ← sub_le_iff_le_add]
  exact (sub_le_sub le_rfl (rk_mono (inf_le_inf hz le_rfl))).trans
    (h.trans (add_le_add hx hy))

open Real (exp)

variable {G : Type*}

/-- Model property of the tensor-power family. `T a j` plays the role of a threshold
cut for at most `j` failures of `x a` through `n` copies. -/
def Model (x : G → M) (n : ℕ) (v : G → L) : Prop :=
  ∃ T : G → ℝ → L,
    (∀ (a b : G) (j k u : ℝ), 0 ≤ u →
      rk (T a j ⊓ T b k) ≤
        exp (u * (j + k)) * (rk (x a ⊓ x b) + 2 * exp (-u) * rk (⊤ : M)) ^ n) ∧
    ∀ (a b : G) (j u : ℝ), 0 ≤ u →
      gap (v a) (T b j) ≤ exp (-u * j) * (rk (x a) + exp u * gap (x a) (x b)) ^ n

theorem Model.zero (x : G → M) (ht : rk (⊤ : L) = 1) (hb : rk (⊥ : L) = 0) :
    Model x 0 (fun _ => (⊤ : L)) := by
  refine ⟨fun _ j => if 0 ≤ j then ⊤ else ⊥, ?_, ?_⟩
  · intro a b j k u hu
    simp only [pow_zero, mul_one]
    split_ifs with hj hk
    · rw [inf_idem, ht]
      exact Real.one_le_exp_iff.mpr (mul_nonneg hu (add_nonneg hj hk))
    all_goals simp [hb, Real.exp_nonneg]
  · intro a b j u hu
    simp only [pow_zero, mul_one]
    split_ifs with hj
    · rw [gap_self]
      positivity
    rw [gap, ht, inf_bot_eq, hb, sub_zero]
    exact Real.one_le_exp_iff.mpr
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hu) (le_of_not_ge hj))

private theorem exp_pair (m t u j k : ℝ) (n : ℕ) :
    let r := t + 2 * exp (-u) * m
    exp (u * (j - 1 + k)) * r ^ n * m + exp (u * (j + (k - 1))) * r ^ n * m +
      exp (u * (j + k)) * r ^ n * t = exp (u * (j + k)) * r ^ (n + 1) := by
  have h : u * (j - 1 + k) = u * (j + k) + -u := by ring
  have h' : u * (j + (k - 1)) = u * (j + k) + -u := by ring
  intro r
  rw [h, h', Real.exp_add, pow_succ]
  calc _ = exp (u * (j + k)) * (r ^ n * (t + 2 * exp (-u) * m)) := by ring
       _ = _ := rfl

private theorem exp_tail (m t u j : ℝ) (n : ℕ) :
    let r := m + exp u * t
    exp (-u * j) * r ^ n * m + exp (-u * (j - 1)) * r ^ n * t = exp (-u * j) * r ^ (n + 1) := by
  intro r
  rw [show -u * (j - 1) = -u * j + u by ring, Real.exp_add, pow_succ]
  calc _ = exp (-u * j) * (r ^ n * (m + exp u * t)) := by ring
       _ = _ := rfl

theorem Model.succ {x : G → M} {n : ℕ} {v : G → L} (h : Model x n v)
    (hb : rk (⊥ : M) = 0) (hc : rk (⊥ : N) = 0) :
    Model x (n + 1) (fun a => P.rect (v a) (x a)) := by
  have pos (z : M) : 0 ≤ rk z := hb ▸ rk_mono bot_le
  obtain ⟨T, hpair, htail⟩ := h
  refine ⟨fun a j => step P (T a j) (T a (j - 1)) (x a), ?_, ?_⟩
  · intro a b j k u hu
    exact (rk_step P hc ..).trans <| le_trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (hpair _ _ _ _ _ hu) (pos _))
      (mul_le_mul_of_nonneg_right (hpair _ _ _ _ _ hu) (pos _)))
      (mul_le_mul_of_nonneg_right (hpair _ _ _ _ _ hu) (pos _)))
      (exp_pair ..).le
  · intro a b j u hu
    exact (gap_step P ..).trans <| le_trans (add_le_add
      (mul_le_mul_of_nonneg_right (htail _ _ _ _ hu) (pos _))
      (mul_le_mul_of_nonneg_right (htail _ _ _ _ hu) (gap_nonneg _ _)))
      (exp_tail ..).le

end OAI.CategoryTheory.Langlands.Witness
