module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.CategoryTheory.Langlands.Reduction
import OAI.CategoryTheory.Langlands.FBWin
import OAI.NumberTheory.Langlands.Length.WinLength

/-!
# Reduction at any height

A generic subspace determines a priced offer in any window, by saturating
it at a specified height (cap: window size) and using the window inclusion.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

universe u

variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {A B : FB C}

theorem rk_genRed (d : ℝ) (S : Sb (gen C A)) :
    rk (genRed d S) = max d 0 * rk S := by
  obtain ⟨X,_,i,_,h,rfl⟩ := gen_lift_cut S
  rw [genRed_range h.mono]
  change (len C).rk _ = _ * (len (FG C)).rk _
  rw [(len C).rk_monic (h.mono d), (len (FG C)).rk_monic h.mono.gen, len_gen]
  exact (len C).win_eq _ _

/-- Reduction to any height in a window, capped at its size. -/
def genTail (d r : ℝ) (S : Sb (gen C A)) : Sb (win d A) :=
  (tau (d-r) _).push (genRed d S)

variable {d r : ℝ}

theorem genTail_mono (d r : ℝ) :
    Monotone (genTail d r : Sb (gen C A) → _) :=
  (tau (d-r) _).push_mono.comp (genRed_mono d)

@[simp] theorem genTail_bot (d r : ℝ) :
    genTail d r (⊥ : Sb (gen C A)) = ⊥ := by simp [genTail]

theorem genTail_of_ge (h : d ≤ r) (S : Sb (gen C A)) :
    genTail d r S = genRed d S := by
  rw [genTail, tau_nonpos (sub_nonpos.mpr h), Mor.aid_push]

@[simp] theorem genTail_self (d : ℝ) (S : Sb (gen C A)) : genTail d d S = genRed d S :=
  genTail_of_ge le_rfl S

theorem genTail_of_le (h : r ≤ d) (S : Sb (gen C A)) :
    genTail d r S = (up A h).push (genRed r S) := by
  rw [genTail, ← down_up _ h, Mor.seq_push, genRed_down]

theorem genTail_up {e : ℝ} (h : r ≤ d) (k : d ≤ e) (S : Sb (gen C A)) :
    (up A k).push (genTail d r S) = genTail e r S := by
  rw [genTail_of_le h, ← Mor.seq_push, up_trans, ← genTail_of_le]

theorem genTail_push {i : Mor A B} (hi : i.StrictMono) (d r : ℝ) (S : Sb (gen C A)) :
    genTail d r (((gen C).map i).push S) = ((win d).map i).push (genTail d r S) := by
  rw [genTail, genRed_push hi, ← Mor.seq_push, ← tau_nat, Mor.seq_push]
  rfl

theorem lower_genTail (h : r ≤ d) {t : ℝ} (ht : 0 ≤ t) (S : Sb (gen C A)) :
    (tau t _).push (genTail d r S) = genTail d (r-t) S := by
  rw [genTail, ← Mor.seq_push, ← tau_add (sub_nonneg.mpr h) ht, genTail,
    sub_sub_eq_add_sub, add_sub_right_comm]

theorem rk_genTail_of_le (h : r ≤ d) (S : Sb (gen C A)) :
    rk (genTail d r S) = max r 0 * rk S := by
  rw [genTail_of_le h, ← rk_genRed]
  exact (len C).sb_push_monic (monic_up A h) _

theorem rk_genTail (d r : ℝ) (S : Sb (gen C A)) :
    rk (genTail d r S) = max (min r d) 0 * rk S := by
  rcases le_total r d with h|h
  · rw [rk_genTail_of_le h, min_eq_left h]
  · rw [genTail_of_ge h, rk_genRed, min_eq_right h]

theorem genTail_nonpos (d : ℝ) (h : r ≤ 0) (S : Sb (gen C A)) :
    genTail d r S = ⊥ := by
  by_contra he
  have := rk_strictMono (bot_lt_iff_ne_bot.mpr he)
  rw [Sb.rk_bot, rk_genTail, max_eq_right ((min_le_left ..).trans h), zero_mul] at this
  exact lt_irrefl _ this

end OAI.CategoryTheory.Langlands
