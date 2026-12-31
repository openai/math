module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Rim
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board.Geometry
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge

/-! Ribbon geometry. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open CMP Studio Real Filter

namespace Board

structure Fine (b : Board) : Prop extends b.Ready where
  narrow : 16*b.τ < Real.log 2

lemma fine : ∀ᶠ b in boards, b.Fine := by
  have p : 0 < Real.log 2 / 16 := by positivity
  filter_upwards [ready, boards_τ.eventually (show ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), t < _ from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds p))] with b r h
  exact ⟨r, by linarith [show b.τ < _ from h]⟩


namespace Fine

variable {J : Finset ℕ} {b : Board} (r : b.Fine)
include r

lemma maxRoot_pos : 0 < b.maxRoot :=
  mul_pos (exp_pos _) (mul_pos (by norm_num) r.toReady.hPos)

variable (j : J.card=4) (e : Edge J)

omit r in lemma len : b.stop e - b.start e = 16*b.τ := by unfold start stop; ring
lemma lt : b.start e < b.stop e := sub_pos.mp ((len (b:=b) e).symm ▸ mul_pos (by norm_num) r.pos)
lemma len_lt : b.stop e - b.start e < Real.log 2 := (len (b:=b) e).symm ▸ r.narrow

include j
lemma start_ge : -b.maxLag ≤ b.start e :=
  neg_le_neg (by unfold maxLag; linarith [r.toReady.center_upper j e,r.small])

lemma stop_le : b.stop e ≤ -b.lag :=
  neg_le_neg (by unfold lag; linarith [r.toReady.center_lower j e,r.small])

lemma stop_neg : b.stop e < 0 := (r.stop_le j e).trans_lt (by linarith [r.far])
lemma slow : exp (b.stop e) < 1 := exp_lt_one_iff.mpr (r.stop_neg j e)

lemma lift_C : exp (b.stop e) * b.C < b.C := mul_lt_of_lt_one_left r.toReady.cPos (r.slow j e)

lemma lift_B : b.C < exp (b.start e) * b.B := by
  calc
    _ < exp (-b.maxLag) * b.B := by
      rw [exp_neg, lt_inv_mul_iff₀ (exp_pos _), mul_comm]
      exact r.lift
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (r.start_ge j e))
      (r.toReady.cPos.trans r.toReady.c_lt_B).le


lemma lift_max : exp (b.stop e) * b.maxRoot < b.C :=
  (mul_lt_of_lt_one_left r.maxRoot_pos (r.slow j e)).trans r.big

variable (K : Type) [Group K] [TopologicalSpace K]

lemma flipped :
    ((b.win e).run K).Sash (-b.stop e) (-b.start e) (3*b.H) where
  nonneg := Win.run_nonneg _ _
  lo_hi := neg_le_neg (r.lt e).le
  thick := (mul_pos (by norm_num) r.toReady.hPos).le
  short := by linarith [r.len_lt e]
  le z := (r.toReady.upper j e _).trans (r.toReady.hi j e)
  span z h := by
    have p : 0 < (b.win e).run K z := lt_of_le_of_ne (Win.run_nonneg _ _ z) (Ne.symm h)
    have := abs_le.mp (r.toReady.radius j e (t := z.1.toAdd) p)
    constructor
    · unfold stop; linarith
    · unfold start; linarith

lemma sash : (b.ribbon K e).Sash (b.start e) (b.stop e) b.maxRoot := by
  have h := (r.flipped j e K).flip
  rw [neg_neg,neg_neg] at h
  apply h.mono
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le.mp (r.start_ge j e)))
    (r.flipped j e K).thick

lemma side_sash {w : Win} (h : w ≤ b.win e) :
    (side K w).Sash (b.start e) (b.stop e) b.maxRoot :=
  (r.sash j e K).subedge (Seam.flip_nonneg.mpr (Win.run_nonneg _ _))
    (Seam.flip_mono (Win.run_mono K h))


lemma dot_sash :
    (side K (b.dot e 0)).Sash (b.start e) (b.stop e) ((8/b.τ)*exp b.maxLag) := by
  have h := (r.flipped j e K).subedge (Win.run_nonneg _ _)
    (Win.run_mono K (r.toReady.dot_le e j (s:=0) (by norm_num)))
  have g := Seam.Sash.flip { h with
    thick := (div_pos (by norm_num : (0:ℝ)<8) r.pos).le
    le := fun z => (r.toReady.dot_spec e 0).2.1 z.1.toAdd }
  rw [neg_neg,neg_neg] at g
  apply g.mono
  rw [mul_comm _ (exp b.maxLag)]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le.mp (r.start_ge j e)))
    (div_pos (by norm_num) r.pos).le

end Fine
end Board

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
