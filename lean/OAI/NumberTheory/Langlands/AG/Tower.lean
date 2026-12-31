module

public import OAI.NumberTheory.Langlands.AG.FlagBBasic
public import OAI.NumberTheory.Langlands.AG.GrassTower
import OAI.NumberTheory.Langlands.AG.FlagB.Recursion
import OAI.NumberTheory.Langlands.AG.DSpace.DPull

/-! # Towers for flags and products -/

public section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory

variable {k : Type} [CommRing k] {X : Space k}

lemma FlagB.tower {M : QC X} {m : ℕ} (w : Fin m → ℕ)
    (h : M.HasRank (∑ i, w i)) :
    GrassTower (π M w) (FlagShape.dim w) := by
  induction m generalizing X with
  | zero =>
    rw [FlagShape.dim_nil]
    exact .iso _ (nil M w (by simpa using h))
  | succ m ih =>
    have h₀ := GrassTower.grass h (FlagShape.weight_le w 0)
    rw [FlagShape.sum_tail, Nat.add_sub_cancel_left] at h₀
    have ht := (ih _ (hasRank_K M w h)).comp h₀
    have := ht.pre (inv (cons M w))
    rw [← cons_π, IsIso.inv_hom_id_assoc] at this
    rw [FlagShape.dim_succ, add_comm (_ * _)]
    exact this

lemma GrassTower.pi {ι : Type} [Fintype ι] {D : ι → DSpace X} {d : ι → ℕ}
    (h : ∀ i, GrassTower (D i).π (d i)) :
    GrassTower (DSpace.pi D).π (∑ i, d i) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      rw [Fintype.sum_empty]
      exact .iso _ (DSpace.pi_empty D)
    | inr hi =>
      obtain ⟨i⟩ := hi
      have lt : Fintype.card {j // j ≠ i} < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := i) (not_not_intro rfl)
      rw [Fintype.sum_eq_add_sum_subtype_ne d i]
      exact ((h i).pull (DSpace.pi_peel D i)).comp
        (ih _ lt (fun j => h j.1) rfl)

end OAI.NumberTheory.Langlands.AG
