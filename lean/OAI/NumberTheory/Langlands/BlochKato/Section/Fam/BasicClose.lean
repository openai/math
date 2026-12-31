module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.BasicAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Koszul

/-!
# Generic and boundary interface closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Fam

variable {D : DivSys} (F : Fam D) [F.Sound]

private theorem hasTwists : F.HasTwists := by
  let act d (M : F.Model) : F.Model := ⟨F.turn d M.val, F.bd_turn ..,
    F.small_turn M.small d, F.large_turn M.large d⟩
  have neg (d M) : act (-d) (act d M) = M :=
    Model.ext ((F.turn_neg d M.val).trans M.closed)
  let T : Twists F.Model D := {
    twist d := {
      toFun := act d
      invFun := act (-d)
      left_inv := neg d
      right_inv := fun M => by simpa using neg (-d) M
      map_rel_iff' := by
        intro M N
        change act d M ≤ act d N ↔ _
        refine ⟨fun h => ?_, fun h => F.turn_mono' le_rfl h⟩
        rw [← neg d M, ← neg d N]
        exact F.turn_mono' le_rfl h
    }
    twist_zero M := Model.ext ((F.turn_zero M.val).trans M.closed)
    twist_add d e M := Model.ext (F.turn_add d e M.val)
    twist_inf d e M := Model.ext (F.turn_koszul M.large d e)
  }
  exact ⟨T, fun _ _ => rfl⟩

private theorem val_tw (d) (M : F.Model) : (twist d M).val = F.turn d M.val :=
  F.twist_correct (hasTwists F) d M

open scoped ENNReal

/-- S4 boundary theory. -/
theorem basicAPI : BasicAPI where
  basic F := {
    rk_top := F.rk_top
    gen_bot_iff := F.gen_bot_iff
    rep_bot := F.rep_bot
    gen_scalar := F.gen_scalar
    gen_cut := F.gen_cut
    cut_rep := F.cut_rep
    cut_bd := F.cut_bd
    le_bd_iff := F.le_bd_iff
    band_finite := F.band_finite
    band_scalar := F.band_scalar
    band_cut := F.band_cut
    tendsto_band := F.tendsto_band
    tendsto_gen := F.tendsto_gen
    tendsto_gen_width := F.tendsto_gen_width
    ell_le_band := F.ell_le_band
    band_le_rk := F.band_le_rk
    ell_le_rk := F.ell_le_rk
    beta_finite := F.beta_finite
    tendsto_beta := F.tendsto_beta
    beta_cut := F.beta_cut
    turn_zero := F.turn_zero
    turn_add := F.turn_add
    turn_mono := F.turn_mono
    turn_inf := F.turn_inf
    turn_sup := F.turn_sup
    turn_rep := F.turn_rep
    beta_turn i := F.beta_turn i
    turn_pr := F.turn_pr
    gen_model M := F.gen_large M.large
    turn_model d M := (val_tw F d M).symm
    twist_pr p M := by rw [val_tw, turn_pr, M.closed]
    twist_line d e := by
      apply Model.ext
      rw [val_tw, val_line, val_line, turn_scalar, sub_eq_add_neg, neg_add_rev]
    beta_twist i d M N := by rw [val_tw, val_tw]; exact F.beta_turn ..
    beta_twist_self i {_} hd M := by
      rw [val_tw]
      simpa [F.rk_top] using F.beta_turn_spec i hd M.small M.large F.actual_top
    beta_spec i {_} hd M {_} hx := by
      rw [val_tw]
      exact F.beta_turn_spec i hd M.small M.large hx
  }

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
