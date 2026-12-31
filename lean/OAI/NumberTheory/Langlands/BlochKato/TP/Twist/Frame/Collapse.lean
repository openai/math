module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.CollapseTile
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Frame.Projection

/-!
# The collapse operator at one
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

namespace Frame

/-- Dropping a dye doesn't lower the band bottom. -/
lemma dye_back {f} (hf : Rate.Linear (μ := μ) f) {r : ℚ} (hr : 0 ≤ r)
    (z : Stamp μ) {I : ℝ × ℝ} {a : ℝ} (hi : I.2 ≤ -a) :
    (F.atMark (lane z I + dye f r)).sub ≤ F.region (back a) 0 := by
  have k := F.atMono (add_le_add (le_refl (lane z I)) ((Rate.pair_left hf f).drop hr))
  rw [lane_bump] at k
  exact fun _ hx => F.lane_region _ (in_back (by simpa)) (k hx)

lemma slot_atom_back {f} (hf : Rate.Linear (μ := μ) f) {r : ℚ} (hr : 0 ≤ r)
    (p : Base μ) {I : ℝ × ℝ} {a : ℝ} (hi : I.2 ≤ -a) :
    (F.slot (atom f r) p I).sub ≤ F.region (back a) 0 := by
  rw [← at_stain, ← lane_post]
  exact F.dye_back hf hr (post p) hi

variable [Finite μ] (D : Setting)

lemma cover_slot {s : ℝ} (hs : D.d ≤ s) (p) :
    F.slot 0 p (s, 0) ≤
      F.slot 0 (p + D.tax s) (D.d, 0) ⊔
      F.slot (atom (root 1) D.d) (p + D.big collapseRate s) (s - D.d, 0) := by
  have k := F.collapse_cover D hs (post p)
  rw [← map_add, ← map_add, lane_post, lane_post, lane_post] at k
  rw [← at_stain _ _ _ (atom _ _)]
  exact k

lemma right_piece (d : ℝ) (c) :
    ∃ s, d ≤ s ∧ ∃ p, (F.right 0).image (g.piece c) ≤ F.slot 0 p (s, 0) := by
  obtain ⟨p, I, h⟩ := F.piece_le_slot c
  exact ⟨max I.1 d, le_max_right .., p, (F.right 0 |>.image_mono h).trans
    ((F.right_slot ..).trans (F.slot_mono _ le_rfl
      ⟨le_max_left .., (min_le_left ..).trans neg_zero.le⟩))⟩

lemma ex_collapse :
    ∃ s, Picks (F.region (baseband D.d) 0) (F.ideal 1 D.d) (F.right 0) s := by
  apply picks (F.edge_empty (.inr rfl) D.hn)
  intro c
  obtain ⟨s, hs, p, k⟩ := F.right_piece D.d c
  exact ⟨_, _, F.slot_region _ _ (in_baseband _), F.slot_region _ _ (in_back neg_zero.ge),
    k.trans (F.cover_slot D hs p)⟩

/-- Collapse to the base band modulo the ideal at one. -/
def collapse := (F.ex_collapse D).choose

lemma picks_collapse :
    Picks (F.region (baseband D.d) 0) (F.ideal 1 D.d) (F.right 0) (F.collapse D) :=
  (F.ex_collapse D).choose_spec

lemma commute_collapse {x} (h : F.level x) : Commute (F.collapse D) x :=
  (F.picks_collapse D).commute (F.commute_right 0 h)
    (F.level_region h _ _) (F.level_region h _ _)

lemma collapse_lane {s : ℝ} (hs : D.d ≤ s) (z) :
    (F.collapse D).image (F.atMark (lane z (s, 0))) ≤
      F.atMark (lane (z + post (D.tax s)) (D.d, 0)) := by
  have k := (F.right_lane 0 z (s, 0)).trans
    ((F.atMono (lane_mono _ (clipR_le ..))).trans (F.collapse_cover D hs z))
  exact (F.picks_collapse D).image (F.lane_region _ (in_baseband _))
    (F.lane_dye_region _ _ _ (in_back neg_zero.ge)) k

lemma collapse_kill {T : g.Slice} (h : T.sub ≤ F.ideal 1 D.d) :
    (F.collapse D).image T = ⊥ := by
  apply le_bot_iff.mp
  refine Actor.image_le_iff.mpr fun x hx => (F.picks_collapse D).kill ?_
  have k : x ∈ F.region (back 0) 0 := by
    obtain ⟨p, i, hp⟩ := h hx
    exact F.slot_atom_back (root_linear (.inr rfl)) D.hn p le_rfl hp
  rw [F.right_take k]
  exact h hx

lemma collapse_edge {f} (hf : Rate.Linear f) (hn : plug none 1 f ≠ 0)
    {r : ℚ} (hr : 0 ≤ r) {x}
    (hx : x ∈ F.region (baseband D.d) (atom f r))
    (e : F.collapse D x = 0) : x = 0 := by
  have k : x ∈ F.region (back 0) 0 :=
    let ⟨p, _, hp⟩ := hx
    F.slot_atom_back hf hr p (I := (D.d, 0)) neg_zero.ge hp
  have j := (F.picks_collapse D).snd x
  rw [e, sub_zero, F.right_take k] at j
  exact AddSubgroup.disjoint_def.mp (F.edge (.inr rfl) hf.good hn hr D.hn) hx j

end Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
