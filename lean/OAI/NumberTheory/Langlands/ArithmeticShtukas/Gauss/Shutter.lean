module

public import OAI.CategoryTheory.Langlands.SaturatedDown
public import OAI.CategoryTheory.Langlands.Reduction
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Display windows stacked at positive rational widths, coherent after projection.
Uniform profile implies a generic coupon with those windows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open scoped Ac

abbrev Stop := {q : ℚ // 0 < (q : ℝ)}

def Stop.width (q : Stop) : ℝ := q.val

lemma Stop.pos (q : Stop) : 0 < q.width := q.property

lemma Stop.between {d e : ℝ} (hd : 0 ≤ d) (h : d < e) :
    ∃ q : Stop, d < q.width ∧ q.width < e := by
  obtain ⟨q,hq,hqe⟩ := exists_rat_btwn h
  exact ⟨⟨q,hd.trans_lt hq⟩,hq,hqe⟩

lemma Stop.after (d : ℝ) : ∃ q : Stop, d ≤ q.width :=
  let ⟨q,h,_⟩ := between (le_max_right d 0) (lt_add_one _)
  ⟨q,(le_max_left d 0).trans h.le⟩

def Stop.next (d : ℝ) : Stop := (Stop.after d).choose

lemma Stop.step (d : ℝ) : d ≤ (Stop.next d).width := (Stop.after d).choose_spec

universe u
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
variable {A : FB C} {r : ℝ}

structure Shutter (A : FB C) (r : ℝ) where
  still (q : Stop) : Sb (win q.width A)
  reel {q p : Stop} (h : q.width ≤ p.width) : (down A h).push (still p) = still q
  profile (q : Stop) : (len C).sb (still q) = q.width * r

namespace Shutter

open CategoryTheory.Langlands

variable (s : Shutter A r)

def plate (d : ℝ) : Sb (win d A) :=
  (down A (Stop.step d)).push (s.still (Stop.next d))

lemma roll {d : ℝ} {q : Stop} (h : d ≤ q.width) :
    s.plate d = (down A h).push (s.still q) := by
  obtain ⟨p,hp⟩ := Stop.after (max (Stop.next d).width q.width)
  unfold plate
  rw [← s.reel (sup_le_iff.mp hp).1, ← s.reel (sup_le_iff.mp hp).2,
    ← Mor.seq_push, ← Mor.seq_push, down_trans, down_trans]

lemma plate_at (q : Stop) : s.plate q.width = s.still q := by
  rw [s.roll (q:=q) le_rfl, down_rfl]
  simp

lemma spin {d e : ℝ} (h : d ≤ e) : (down A h).push (s.plate e) = s.plate d := by
  obtain ⟨q,hq⟩ := Stop.after e
  rw [s.roll hq, s.roll (h.trans hq), ← Mor.seq_push, down_trans]

lemma length_mono : Monotone (fun d => (len C).sb (s.plate d)) := by
  intro d e h
  dsimp only
  rw [← s.spin h]
  exact (len C).sb_push_le ..

lemma length_plate (d : ℝ) : (len C).sb (s.plate d) = max d 0 * r := by
  rcases le_or_gt d 0 with h | h
  · rw [sb_win_nonpos h (s.plate d) ⊥, Length.sb_bot, max_eq_right h, zero_mul]
  rw [max_eq_left h.le]
  have t : ContinuousAt (fun x => x*r) d := by fun_prop
  by_contra hn
  rcases lt_or_gt_of_ne hn with m | m
  · obtain ⟨ε,e,b⟩ := Metric.eventually_nhds_iff.mp (t.eventually (lt_mem_nhds m))
    obtain ⟨q,a,qh⟩ := Stop.between (le_max_left 0 (d - ε)) (show max 0 (d-ε) < d by simp [h,e])
    have l : dist q.width d < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr qh)]
      linarith [(max_lt_iff.mp a).2]
    exact (b l).not_ge (by rw [← s.profile, ← s.plate_at]; exact s.length_mono qh.le)
  · obtain ⟨ε,e,b⟩ := Metric.eventually_nhds_iff.mp (t.eventually (gt_mem_nhds m))
    obtain ⟨q,qh,a⟩ := Stop.between h.le (lt_add_of_pos_right _ e)
    have l : dist q.width d < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr qh)]
      linarith
    exact (b l).not_ge (by rw [← s.profile, ← s.plate_at]; exact s.length_mono qh.le)

lemma saturated : Saturated s.plate :=
  saturated_of_down (len_faithful C) _ s.spin s.length_plate

variable [GenericSeed.{u}] [LengthComplete C]

def cut : Sb (gen C A) := (genRedIso A).symm ⟨_, s.saturated⟩

lemma cut_red (d : ℝ) : genRed d s.cut = s.plate d :=
  congrArg (fun x => x.val d) ((genRedIso A).apply_symm_apply ⟨_, s.saturated⟩)

lemma cut_red_still (q : Stop) : genRed q.width s.cut = s.still q :=
  (s.cut_red _).trans (s.plate_at q)

end Shutter

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
