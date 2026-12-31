module

public import OAI.NumberTheory.Langlands.LocalSat
public import OAI.NumberTheory.Langlands.Length.WinLength
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Projection criterion for saturated cuts -/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands
open scoped Ac

variable {C : Ac} [Abel C] [Tau C] {A : FB C}

theorem sb_win_nonpos {d : ℝ} (hd : d ≤ 0) (S T : Sb (win d A)) : S = T := by
  ext x
  rw [el_win_of_nonpos _ hd x]
  simp

theorem le_pull_up {d e : ℝ} (h : d ≤ e) (T : Sb (win e A)) :
    (down A h).push T ≤ (up A h).pull T := by
  rw [← Mor.push_le_iff, ← Mor.seq_push,down_up]
  calc
    _ = (T.incl ≫ₐ tau _ _).range := by rw [Mor.range_seq,Sb.range_incl]
    _ ≤ T := by rw [← tau_nat]; exact le_trans (Mor.range_seq_le ..) T.range_incl.le

theorem saturated_of_down {ℓ : Length C ℝ} (hf : ℓ.Faithful)
    (S : ∀ d, Sb (win d A))
    (hd : ∀ {d e} (h : d ≤ e), (down A h).push (S e) = S d)
    {r : ℝ} (hr : ∀ d, ℓ.sb (S d) = max d 0 * r) :
    Saturated S where
  push_down := hd
  pull_up {d e} h := by
    rcases le_total d 0 with hd₀|hd₀
    · exact sb_win_nonpos hd₀ ..
    have k : e - d ≤ e := sub_le_self e hd₀
    have g : (up A h).range = (down A k).ker := by
      rw [← (exact_tau_down A k).range, ← down_up A h,
        (epic_down A h).range_seq]
    symm
    have l : S d ≤ (up A h).pull (S e) := by
      rw [← hd h]
      exact le_pull_up h _
    by_contra w
    have m := hf.sb_strictMono _ (lt_of_le_of_ne l w)
    rw [← ℓ.sb_push_monic (monic_up A h) ((up A h).pull _),
      Mor.push_pull,g,hr,max_eq_left hd₀] at m
    have b := ℓ.sb_push_add (down A k) (S e)
    rw [hd,hr,hr,max_eq_left (sub_nonneg.mpr h),
      max_eq_left (hd₀.trans h)] at b
    apply m.ne
    apply add_left_cancel (a := (e-d)*r)
    rw [b,sub_mul,sub_add_cancel]

end OAI.CategoryTheory.Langlands
