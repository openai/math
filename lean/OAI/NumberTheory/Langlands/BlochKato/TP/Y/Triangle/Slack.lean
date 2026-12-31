module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Triangle
import Mathlib.Tactic.Linarith

/-!
# Interpolation at any strict score
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y.Triangle

lemma mesh {c : ℝ} (hc : c < 1) :
    ∃ F : Finset Read, ∀ s t : I, (s : ℝ) + t < c →
      ∃ p ∈ F, s ≤ p.val.1 ∧ t ≤ p.val.2 := by
  obtain ⟨δ, hδ, hcδ⟩ := exists_between (sub_pos.mpr hc)
  suffices h : ∀ n : ℕ, ∃ F : Finset Read, ∀ s t : I, (s : ℝ) + t < c → (s : ℝ) < n * δ →
      ∃ p ∈ F, s ≤ p.val.1 ∧ t ≤ p.val.2 by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    obtain ⟨F, hF⟩ := h n
    exact ⟨F, fun s t h => hF s t h ((hi s).trans_lt ((div_lt_iff₀ hδ).mp hn))⟩
  intro n
  induction n with
  | zero =>
    refine ⟨∅, fun s t _ h => False.elim ((lo s).not_gt ?_)⟩
    simpa using h
  | succ n ih =>
    obtain ⟨F, hF⟩ := ih
    rcases le_or_gt c (n * δ) with h|h
    · exact ⟨F, fun s t hst _ => hF s t hst
        ((le_add_of_nonneg_right (lo t)).trans_lt (hst.trans_le h))⟩
    have hz : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
    let a : I := ⟨n * δ + δ, add_nonneg hz hδ.le, by linarith⟩
    let b : I := ⟨c - n * δ, sub_nonneg.mpr h.le, by linarith⟩
    let p : Read := ⟨(a,b), show n * δ + δ + (c - n * δ) < 1 by linarith⟩
    refine ⟨insert p F, fun s t hst hs => ?_⟩
    rcases lt_or_ge (s : ℝ) (n * δ) with h'|h'
    · obtain ⟨q, hq, hq'⟩ := hF s t hst h'
      exact ⟨q, Finset.mem_insert_of_mem hq, hq'⟩
    rw [Nat.cast_succ, add_mul, one_mul] at hs
    exact ⟨p, Finset.mem_insert_self _ _, hs.le, show (t : ℝ) ≤ c - n * δ by linarith⟩

variable {R A : Type} [Ring R] [AddCommGroup A] [Module R A]
  (T : Triangle R A)

lemma interpolate (c : ℝ) (hc : c < 1) :
    T.L 1 1 ⊔ T.J 1 1 ≤ T.left 1 ⊔ T.right c := by
  obtain ⟨F, hF⟩ := mesh hc
  apply sup_le
  · intro x hx
    obtain ⟨y, hy, fit⟩ := T.interpolate_finite hx F
    rw [← add_sub_cancel y x]
    refine Submodule.add_mem_sup hy (T.mem_right.mpr ?_)
    intro s t h
    obtain ⟨p, hp, hs, ht⟩ := hF s t h
    exact T.shrink hs ht (fit p hp)
  · apply le_sup_of_le_right
    intro x hx
    exact T.mem_right.mpr (fun s t _ => T.shrink (top s) (top t) hx)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y.Triangle
