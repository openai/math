module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Solar.Radial

/-!
# Local clipping
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
open H2 CAT SharedCat P2

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {V : Type} {wt : V → ℝ}
variable (A : Body X wt)

variable (v : V) {z : Score X}

section
variable [CompleteSpace X]

theorem spec_inf_const (hz : z.L2) (t) :
    A.spec v (z ⊓ Score.const t) = A.spec v z ⊓ shift t 0 := by
  obtain ⟨c,rfl⟩ := A.exists_score hz
  rw [← A.score_const, ← A.score_inf,A.spec_score,A.spec_score, Solar.map_inf_const]

theorem spec_sup_const (hz : z.L2) (t) :
    A.spec v (z ⊔ Score.const t) = A.spec v z ⊔ shift t 0 := by
  obtain ⟨c,rfl⟩ := A.exists_score hz
  rw [← A.score_const, ← A.score_sup,A.spec_score,A.spec_score, Solar.map_sup_const]

end

theorem red_crop {s t} (hs : 0 ≤ s) (hst : s ≤ t) (x) :
    A.red v t x ⊓ shift s 0 = A.red v s x := by
  let := A.cut_complete
  rw [← A.spec_scale_ind, ← A.spec_scale_ind,
    ← A.spec_inf_const v ((Score.ind_L2 _).scale _)]
  congr 1
  refine Score.ext fun a => ?_
  rw [Score.level_inf,Score.scale_ind_level hs,Score.scale_ind_level (hs.trans hst),
    Score.level_const]
  split_ifs <;> simp <;> linarith

theorem red_near (t x) : Near 0 (A.red v t x) := by
  rw [red, ← (A.R v).map_zero]
  exact (A.R v).map_near (near _ _)

theorem spec_near (z) : Near 0 (A.spec v z) := by
  rw [spec, ← (A.R v).map_zero]
  exact (A.R v).map_near (near _ _)

variable [CompleteSpace X]

/-- If z begins with a full scalar and what's above that is supported
on x, specialization of z commutes with intersection with x. -/
theorem spec_window {s t} (hs : 0 ≤ s) (hst : s ≤ t)
    (hl : Score.const s ≤ z) (hu : z ≤ Score.const t)
    {x} (hx : z.strict s ≤ x) :
    A.red v t x ⊓ A.spec v z = A.spec v (z ⊓ (Score.ind x).scale t) := by
  let w := z ⊓ (Score.ind x).scale t
  have h : w ⊔ Score.const s = z := by
    refine Score.ext fun a => ?_
    unfold w
    rw [Score.level_sup, Score.level_inf, Score.scale_ind_level (hs.trans hst),
      Score.level_const]
    by_cases ha : a ≤ s
    · simp [ha, Score.level_top_of_le hl ha]

    · rw [_root_.ite_eq_right ha, sup_bot_eq, _root_.ite_eq_right (not_le_of_gt (hs.trans_lt (not_le.mp ha)))]
      split
      · exact inf_eq_left.mpr ((z.level_le_strict (not_le.mp ha)).trans hx)
      · rename_i hat
        simp [Score.level_bot_of_lt hu (not_le.mp hat)]
  have hz : z.L2 := Score.Bounded.l2 ⟨_,_,hl,hu⟩
  have hi := (Score.ind_L2 x).scale t
  have hw : w.L2 := hz.inf hi
  have hi' : 0 ≤ w := by
    exact le_inf ((Score.const_mono hs).trans hl) (by simpa using Score.scale_mono t (Score.ind_nonneg x))
  have hr : A.spec v w ≤ A.red v t x := by
    rw [← A.spec_scale_ind]
    exact A.spec_mono v hw hi inf_le_right
  have hr' : A.red v s x ≤ A.spec v w := by
    refine A.red_le_spec v hs hw hi' ?_
    rw [Score.level_inf, Score.level_top_of_le hl le_rfl, Score.scale_ind_level (hs.trans hst)]
    rw [top_inf_eq, _root_.ite_eq_left hst]; split <;> simp
  change _ = A.spec v w
  rw [← h,A.spec_sup_const v hw,inf_comm,
    ((A.spec_near v _).symm.trans (A.red_near v _ _)).modular hr,
    inf_comm,A.red_crop v hs hst, sup_eq_left.mpr hr']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body
