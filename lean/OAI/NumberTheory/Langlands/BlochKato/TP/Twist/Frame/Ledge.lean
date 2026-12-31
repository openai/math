module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.SplitSpec.Setup
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Frame.Collapse

/-!
# Dye transport on the dial ledge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

variable (s : SplitSpec μ) (D : Setting)

namespace Frame

def ledge (z : Stamp μ) := F.atMark (lane z (D.d, 0))

lemma ledge_slot (p) : F.ledge D (post p) = F.slot 0 p (D.d, 0) := by
  rw [ledge, lane_post, at_bump]

def nest := F.region (baseband D.d) (atom s.rotor (s.ell D))

def perch (z : Stamp μ) := F.atMark (lane z (D.d, 0) + s.blade D)

lemma perch_nest (z) : (F.perch s D z).sub ≤ F.nest s D :=
  F.lane_dye_region z _ _ (in_baseband _)

lemma perch_slot (p) :
    F.perch s D (post p) = F.slot (atom s.rotor (s.ell D)) p (D.d, 0) := by
  rw [perch, lane_post]; exact F.at_stain ..

variable [Finite μ]

lemma nest_disjoint : Disjoint (F.nest s D) (F.region (back D.d) 0) := by
  rw [← F.ideal_zero D.hn]
  exact F.edge (.inl rfl) s.linear.good s.at_zero (s.ell_nonneg D) D.hn

lemma collapse_nest {x} (hx : x ∈ F.nest s D) (e : F.collapse D x = 0) : x = 0 :=
  F.collapse_edge D s.linear s.at_one (s.ell_nonneg D) hx e

lemma perch_split (z) :
    ∃ T : g.Slice, T.sub ≤ F.region (back D.d) 0 ∧
      F.atMark (lane z ((D.d : ℝ) + D.d, 0) + s.blade D) ≤ F.perch s D z ⊔ T := by
  use F.atMark (lane z (D.d + (D.d : ℝ), -(D.d : ℝ)) + s.blade D)
  constructor
  · exact F.dye_back s.linear (s.ell_nonneg D) _ le_rfl
  · unfold perch SplitSpec.blade
    rw [at_lane_dye, at_lane_dye, at_lane_dye]
    apply F.slot_cover D.d
    · exact ⟨min_le_left .., le_rfl⟩
    · exact ⟨le_rfl, min_le_left ..⟩

variable {s D}

/-- Pulling the seed value into the perch modulo higher bands. -/
lemma enter_perch (h : s.Thin D) (z) :
    ∃ T : g.Slice, T.sub ≤ F.region (back D.d) 0 ∧
      F.ledge D (z + s.seed D) ≤ F.perch s D (z + post (s.firstFee D)) ⊔ T := by
  obtain ⟨T, ht, k⟩ := F.binary_ideal D (.inl rfl) s.neg_good s.linear
    (by rw [s.bin_zero]; exact nz s.hv.2) (s.le_run D) h.run z (I := (D.d, 0)) le_rfl
  have e : s.run D - D.d = s.ell D := add_sub_cancel_right ..
  rw [s.bin_zero, ← lane_press, lane_add, add_zero,
    Prod.mk_add_mk (a₁ := (D.d : ℝ)), add_zero, e] at k
  rw [F.ideal_zero D.hn] at ht
  obtain ⟨U, hu, j⟩ := F.perch_split s D (z + post (s.firstFee D))
  use U ⊔ T
  constructor
  · rintro _ ⟨_, hx, _, hy, rfl⟩; exact AddSubgroup.add_mem _ (hu hx) (ht hy)
  · rw [← sup_assoc]; exact k.trans (sup_le_sup j le_rfl)

lemma exit_lane (h : s.Thin D) (z cell : Stamp μ) :
    (F.collapse D).image (F.atMark (lane
      (z + post (s.firstFee D) + post (s.nextFee D) + cell) (s.spanMax, 0))) ≤
      F.ledge D (z + post (s.budget D) + cell) := by
  rw [SplitSpec.budget, map_add, map_add, ← add_assoc, ← add_assoc, add_right_comm _ (post (D.tax _)) cell]
  exact F.collapse_lane D h.band _

/-- Collapse carries the perch to boxes with the target dye. -/
lemma exit_perch (h : s.Thin D) (z) :
    (F.collapse D).image (F.perch s D (z + post (s.firstFee D))) ≤
      F.ledge D (z + post (s.budget D) + press s.x s.r) := by
  obtain ⟨T, ht, k⟩ := F.binary_ideal D (.inr rfl) s.hu (over_linear s.hx)
    (by rw [s.bin_one]; exact s.rotor_nz) (s.le_ell D) h.ell
    (z + post (s.firstFee D)) (I := (D.d, 0)) le_rfl
  have e : s.ell D - D.d = s.r := add_sub_cancel_right ..
  rw [s.bin_one, e] at k
  refine ((F.collapse D).image_mono k).trans ?_
  rw [Actor.image_sup, F.collapse_kill D ht, sup_bot_eq]
  apply le_trans ((F.collapse D).image_mono (F.atMono _)) (F.exit_lane h z _)
  rw [← lane_press]
  have e' : ∀ w cell : Stamp μ, lane (w + cell) (s.spanMax, 0) =
      lane w (s.spanMax, 0) + lane cell 0 := by intros; rw [lane_add, add_zero]
  rw [e']
  exact add_le_add (pad_mono _ (s.exit_le D) ⟨h.double, by simp⟩) le_rfl

end Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
