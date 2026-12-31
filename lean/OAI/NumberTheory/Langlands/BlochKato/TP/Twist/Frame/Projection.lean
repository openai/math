module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Clip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Select

/-!
# Half-band projections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

namespace Frame
variable [Finite μ]

lemma ex_left (b) :
    ∃ s, Picks (F.region (fore b) 0) (F.region (back b) 0) 1 s := by
  apply picks (F.fore_back b 0)
  intro c
  obtain ⟨p, I, h⟩ := F.piece_le_slot c
  exact ⟨_, _, F.slot_region _ p (clipL_has b I), F.slot_region _ p (clipR_has b I),
    by rw [← F.slot_split, Actor.image_one]; exact h⟩

def left (b) := (F.ex_left b).choose
def right (b) := 1 - F.left b

lemma picks_left (b) : Picks (F.region (fore b) 0) (F.region (back b) 0) 1 (F.left b) :=
  (F.ex_left b).choose_spec

lemma picks_right (b) : Picks (F.region (back b) 0) (F.region (fore b) 0) 1 (F.right b) :=
  (F.picks_left b).flip

lemma commute_left (b) {x} (h : F.level x) : Commute (F.left b) x :=
  (F.picks_left b).commute (Commute.one_left x) (F.level_region h _ _) (F.level_region h _ _)

lemma commute_right (b) {x} (h : F.level x) : Commute (F.right b) x :=
  (Commute.one_left x).sub_left (F.commute_left b h)

lemma keeps_left (b) : Keeps (F.left b) := by
  intro e y hy
  obtain ⟨p, I, hp⟩ := F.mem_slot y
  have k : (1 : g.Actor) y ∈ F.rect.cut e (F.slot 0 p I) :=
    (Actor.one_apply y).symm ▸ (show y ∈ F.rect.cut e (F.slot 0 p I) from ⟨hp, hy⟩)
  rw [F.slot_split_cut b] at k
  exact ((F.picks_left b).mem (k := k)
    (S := F.rect.cut e (F.slot 0 p (clipL b I))) (T := F.rect.cut e (F.slot 0 p (clipR b I)))
    (fun _ h => F.slot_region _ p (clipL_has b I) h.1)
    (fun _ h => F.slot_region _ p (clipR_has b I) h.1)).2

lemma keeps_right (b) : Keeps (F.right b) := by
  intro e y hy
  rw [right, Actor.sub_apply, Actor.one_apply]
  exact AddSubgroup.sub_mem _ hy (F.keeps_left b e hy)

variable {b : ℝ} {x : g.Space}

lemma left_take (h : x ∈ F.region (fore b) 0) : F.left b x = x :=
  ((F.picks_left b).take (by rwa [Actor.one_apply])).trans (Actor.one_apply _)
lemma right_take (h : x ∈ F.region (back b) 0) : F.right b x = x :=
  ((F.picks_right b).take (by rwa [Actor.one_apply])).trans (Actor.one_apply _)
lemma left_kill (h : x ∈ F.region (back b) 0) : F.left b x = 0 :=
  (F.picks_left b).kill (by rwa [Actor.one_apply])
lemma right_kill (h : x ∈ F.region (fore b) 0) : F.right b x = 0 :=
  (F.picks_right b).kill (by rwa [Actor.one_apply])

lemma left_lane (b z I) :
    (F.left b).image (F.atMark (lane z I)) ≤ F.atMark (lane z (clipL b I)) := by
  apply (F.picks_left b).image (F.lane_region _ (clipL_has ..))
    (F.lane_region z (clipR_has b I))
  rw [Actor.image_one]
  exact (F.slot_split b _ _ I).le

lemma right_lane (b z I) :
    (F.right b).image (F.atMark (lane z I)) ≤ F.atMark (lane z (clipR b I)) := by
  apply (F.picks_right b).image (F.lane_region _ (clipR_has ..))
    (F.lane_region z (clipL_has b I))
  rw [Actor.image_one, sup_comm]
  exact (F.slot_split b _ _ I).le

lemma left_slot (b p I) :
    (F.left b).image (F.slot 0 p I) ≤ F.slot 0 p (clipL b I) := by
  simpa only [lane_post, at_bump] using F.left_lane b (post p) I
lemma right_slot (b p I) :
    (F.right b).image (F.slot 0 p I) ≤ F.slot 0 p (clipR b I) := by
  simpa only [lane_post, at_bump] using F.right_lane b (post p) I

/-- Projection onto the base band. -/
def low (d) := F.left d * F.right 0

lemma commute_low (d) {x} (h : F.level x) : Commute (F.low d) x :=
  (F.commute_left d h).mul_left (F.commute_right 0 h)

lemma low_take {d} (h : x ∈ F.region (baseband d) 0) : F.low d x = x := by
  obtain ⟨p, i, hp⟩ := h
  change x ∈ F.slot _ _ (d, 0) at hp
  rw [low, Actor.mul_apply, F.right_take (F.slot_region _ _ (in_back (neg_zero.ge)) hp)]
  exact F.left_take (F.slot_region _ _ (in_fore le_rfl) hp)

lemma low_image (d z) :
    (F.low d).image (F.atMark (lane z (d, 0))) ≤ F.atMark (lane z (d, 0)) :=
  Actor.image_le_iff.mpr fun _ hx => by
    rwa [F.low_take (F.lane_region _ (in_baseband d) hx)]

lemma low_piece (d c) : ∃ p, (F.low d).image (g.piece c) ≤ F.slot 0 p (d, 0) := by
  obtain ⟨p, I, h⟩ := F.piece_le_slot c
  use p
  refine ((F.low d).image_mono h).trans ?_
  rw [low, Actor.image_mul]
  exact ((F.left d).image_mono (F.right_slot ..)).trans ((F.left_slot ..).trans
    (F.slot_mono _ le_rfl ⟨min_le_left .., (min_le_left ..).trans neg_zero.le⟩))

end Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
