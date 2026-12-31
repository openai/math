module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Layer
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.ObsBasic
import Mathlib.Tactic.Linarith

/-!
# The depth addition inequality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata.Layer
open scoped NNReal

variable {S : RankPP Mat}

private theorem stair {a} (p q r t u m : S.pred a)
    (qt : q ≤ t) (rt : r ≤ t) (pu : p ≤ u) (qu : q ≤ u) :
    S.len.gap p t ≤ S.len.gap (p ⊔ m) (q ⊔ m) + S.len.gap (u ⊓ m) (r ⊓ m) := by
  apply (S.mono.gap_mono t (show p ≤ p ⊔ q from le_sup_left)).trans
  let x := p ⊔ q
  have xe : x ⊔ m = (p ⊔ m) ⊔ (q ⊔ m) := by
    rw [sup_sup_sup_comm, sup_idem]
  rw [S.len.gap_eq (p ⊔ m), ← xe]
  have hor := S.mono (show q ⊔ m ≤ (x ⊓ t) ⊔ m from
    sup_le_sup (le_inf le_sup_right qt) le_rfl)
  have lo : S.len.gap (x ⊓ m) (t ⊓ m) ≤ S.len.gap (u ⊓ m) (r ⊓ m) :=
    (S.mono.gap_antitone _ (inf_le_inf rt le_rfl)).trans
      (S.mono.gap_mono _ (inf_le_inf (sup_le pu qu) le_rfl))
  suffices S.len.gap x t ≤ S.len (x ⊔ m) - S.len (q ⊔ m) +
      S.len.gap (x ⊓ m) (t ⊓ m) from this.trans (add_le_add le_rfl lo)
  unfold RawPP.Length.gap
  rw [inf_inf_inf_comm, inf_idem]
  linarith only [S.len.sup_add_inf x m, S.len.sup_add_inf (x ⊓ t) m, hor]

/-- The depth inequality from a single cut preserving directed gaps
on specialize-and-project and specialize-and-meet. -/
theorem depth_of_cut (U V W : S.Window)
    (cut : ∀ a, ∃ m : W.dst.pred a,
      (∀ p q : S.pred a, U.gap p q =
        W.dst.len.gap (W.sp p ⊔ m) (W.sp q ⊔ m)) ∧
      (∀ p q : S.pred a, V.gap p q =
        W.dst.len.gap (W.sp p ⊓ m) (W.sp q ⊓ m))) :
    U.Depth V W := by
  intro a p q r
  obtain ⟨_, h₁, h₂⟩ := cut a
  rw [h₁, h₂]
  exact stair _ _ _ _ _ _ (W.mono le_sup_left) (W.mono le_sup_right)
    (W.mono le_sup_left) (W.mono le_sup_right)

/-- The specialization gap inequality used in stabilization, from the
full rules for layering. -/
theorem depth (L : Layer S) (d e : ℝ≥0) : (L d).Depth (L e) (L (d + e)) := by
  apply depth_of_cut
  intro a
  have h : e + d = d + e := add_comm e d
  have k : 0 + e ≤ d + e := add_le_add zero_le le_rfl
  obtain ⟨hl, hr, mid⟩ := L.lift_ends h k a
  refine ⟨L.lift e h.le ⊥, ?_, ?_⟩
  · intro p q
    rw [RankPP.Window.gap, ← L.lift_gap e h.le]
    simp only [L.lift_sp, hr, inf_top_eq]
  · intro p q
    rw [RankPP.Window.gap, ← L.lift_gap 0 k]
    simp only [L.lift_sp, hl, sup_bot_eq, mid]

end Strata.Layer
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
