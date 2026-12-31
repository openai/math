module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Frame.Ledge

/-!
# Pulling onto the dial ledge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

variable [Finite μ] (s : SplitSpec μ) (D : Setting)

/-- A dial input with the seed witness installed; the actor P
projects to the low band, applies Y, then pulls onto the perch. -/
structure Spool (Y P : g.Actor) : Prop where
  thin : s.Thin D
  seed : Witness F (mark (above (s.seed D))) Y
  picks : Picks (F.nest s D) (F.region (back D.d) 0) (Y * F.low D.d) P

variable {s D} {Y P : g.Actor}

omit [Finite μ] in
lemma Frame.ledge_add (D) (z u) :
    F.ledge D (z + u) = F.atMark (lane z (D.d, 0) + mark (above u)) := by
  unfold ledge lane; rw [embed_add, map_add]

lemma Frame.mkSpool (h : s.Thin D) (seed : Witness F (mark (above (s.seed D))) Y) :
    ∃ P, Spool F s D Y P := by
  obtain ⟨P, p⟩ := picks (a := Y * F.low D.d) (F.nest_disjoint s D) (fun c => by
    obtain ⟨z, hz⟩ := F.low_piece D.d c
    rw [← F.ledge_slot] at hz
    obtain ⟨T, ht, k⟩ := F.enter_perch h (post z)
    refine ⟨_, T, F.perch_nest _ _ _, ht, le_trans ?_ k⟩
    rw [Actor.image_mul, F.ledge_add, ← seed.box]
    exact Y.image_mono hz)
  exact ⟨P, h, seed, p⟩

namespace Spool
variable {F} (H : Spool F s D Y P)
include H

lemma perch (z) :
    P.image (F.ledge D z) ≤ F.perch s D (z + post (s.firstFee D)) := by
  obtain ⟨T, ht, k⟩ := F.enter_perch H.thin z
  apply H.picks.image (F.perch_nest ..) ht
  apply le_trans _ k
  rw [Actor.image_mul, F.ledge_add, ← H.seed.box]
  exact Y.image_mono (F.low_image ..)

lemma commute {x} (h : F.level x) (hy : Commute Y x) : Commute P x :=
  H.picks.commute (hy.mul_left (F.commute_low D.d h))
    (F.level_region h _ _) (F.level_region h _ _)

variable {p : Base μ} {x : g.Space}

lemma recover (hx : x ∈ F.slot 0 p (D.d, 0)) : F.left D.d (P x) = Y x := by
  have hy : Y x ∈ F.ledge D (post p + s.seed D) := by
    rw [F.ledge_add, ← H.seed.box, lane_post]
    exact Y.image_mem hx
  have k := H.picks.snd x
  rw [Actor.mul_apply, F.low_take (F.slot_region _ _ (in_baseband _) hx)] at k
  have l := F.left_kill k
  rw [map_sub, F.left_take (F.lane_region _ (in_fore le_rfl) hy)] at l
  exact (sub_eq_zero.mp l).symm

lemma inj (hx : x ∈ F.slot 0 p (D.d, 0)) (e : P x = 0) : x = 0 :=
  H.seed.inj (by rw [← H.recover hx, e, map_zero, map_zero])

lemma sees (hx : x ∈ F.slot 0 p (D.d, 0)) {a} (k : P x ∈ wall g a) : x ∈ wall g a := by
  apply H.seed.sees a
  rw [← H.recover hx]
  exact F.keeps_left D.d a k

lemma loss (p : Base μ) (a) :
    F.rect.defect a (P.image (g.piece (strip D.d (p.attach a)))) ≤
      D.d * (vol ((p + s.budget D).full (A := A)) - vol (p.full (A := A))) := by
  have e : g.piece (strip D.d (p.attach a)) = F.rect.cut a (F.slot 0 p (D.d, 0)) := by
    rw [F.slot_piece, F.rect.cut_full]; rfl
  rw [e, F.rect.defect_image_cut _ (fun _ => H.inj) (fun _ k => H.sees k)]
  have k := H.perch (post p)
  rw [F.ledge_slot, ← map_add, F.perch_slot] at k
  refine (sub_le_sub_right (F.rect.defect_mono a k) _).trans ?_
  have hd : 0 ≤ (D.d : ℝ) := Rat.cast_nonneg.mpr D.hn
  rw [F.slot_defect, F.slot_defect, show extent (D.d, 0) = D.d by simp [extent, hd], ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hd
  have k₁ : p ≤ p + s.firstFee D := le_add_of_nonneg_right (s.first_nonneg D)
  have k₂ : p + s.firstFee D ≤ p + s.budget D := add_le_add le_rfl (s.first_budget D)
  linarith only [vol_mono (Base.attach_le k₁ (le_refl a)),
    vol_mono (Base.full_mono (A := A) k₂)]

end Spool
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
