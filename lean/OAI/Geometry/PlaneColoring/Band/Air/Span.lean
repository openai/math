module

public import OAI.Geometry.PlaneColoring.Angular.GapCodes
import OAI.Geometry.PlaneColoring.Pipes.Frame.Cover

/-! # Span, a coarse distance for Air
Compute the distance code of a chord from gap, then the radius test
of the Wind lemma in `Band.Air.TipDistance`.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Band.Air
open Pipes Book Angular

/-- 0 short (<1); 1 unit; 2 medium (1 < r < 2); 3 long (r ≥ 2). -/
abbrev Span := BitVec 2

def span (x y : ℂ) : Span :=
  if dist x y < 1 then 0
  else if dist x y = 1 then 1
  else if dist x y < 2 then 2
  else 3

lemma span_congr {x y u v : ℂ} (h : dist x y = dist u v) : span x y = span u v := by
  rw [span, h]; rfl

lemma span_swap (x y : ℂ) : span x y = span y x := span_congr (dist_comm ..)

lemma span_zero (x y : ℂ) : span x y = 0 ↔ dist x y < 1 := by
  unfold span
  split_ifs <;> simp [*]

lemma span_one (x y : ℂ) : span x y = 1 ↔ dist x y = 1 := by
  unfold span
  split_ifs with h
  · simp [h.ne]
  all_goals simp [*]

lemma span_ne (x y : ℂ) : span x y ≠ 3 ↔ dist x y < 2 := by
  unfold span
  split_ifs
  · exact iff_of_true (by decide) (by linarith)
  · exact iff_of_true (by decide) (by linarith)
  all_goals simp [*]

open scoped Classical in
/-- Repeat direction = take single step. -/
def tip (x : ℂ) (a b : Ang) : ℂ :=
  if a = b then x + dir a else x + dir a + dir b

lemma tip_self (x : ℂ) (a : Ang) : tip x a a = x + dir a := ite_eq_left rfl

lemma tip_ne {a b : Ang} (x : ℂ) (h : a ≠ b) :
    tip x a b = x + dir a + dir b := ite_eq_right h

lemma tip_swap (x : ℂ) (a b : Ang) : tip x a b = tip x b a := by
  by_cases h : a = b
  · rw [h]
  · rw [tip_ne _ h, tip_ne _ (Ne.symm h), add_right_comm]

def chord (d : GapI) : Span :=
  if d.ult 2 || d == 11 then 0
  else if d == 2 || d == 10 then 1
  else if d == 6 then 3 else 2

def radius (d : GapI) : Span :=
  if d == 0 then 1 else chord d.opp

namespace Wind

/-- Raw gap in the ordinary frame. -/
def code (a b : ℝ) : GapI := gapI (gap a b)

/-- Code relative to integer cut. -/
lemma code_cut {a b : ℝ} (h : 0 ≤ b-a) (h' : b-a < 6) (n : ℕ) :
    ((code a b).toNat < 2*n ↔ b-a < n) ∧
    ((code a b).toNat ≤ 2*n ↔ b-a ≤ n) := by
  have he := gap_val h h' a
  rw [AddCircle.coe_sub, add_sub_cancel] at he
  rw [show (code a b).toNat = _ from
    (show ∀ d : Gap, (gapI d).toNat = d.val from by decide) _,
    ← Int.cast_natCast (R:=ℝ) (n:=n), ← Int.floor_lt, ← Int.ceil_le]
  have := Int.floor_le_ceil (b-a)
  have := Int.ceil_le_floor_add_one (b-a)
  omega

lemma lifts (a b : Ang) :
    ∃ x y : ℝ, 0 ≤ y-x ∧ y-x < 6 ∧ a = x ∧ b = y := by
  induction a using QuotientAddGroup.induction_on with | _ a =>
    obtain ⟨d, ⟨_,_⟩, rfl⟩ := exists_gap_lift a b
    exact ⟨a, a+d, by simpa, by simpa, rfl, by simp⟩

private lemma span_dir_of_le (a b : Ang) (hle : gapI (gap a b) ≤ 6) :
    span (dir a) (dir b) = chord (gapI (gap a b)) := by
  obtain ⟨a,b,h,h',rfl,rfl⟩ := lifts a b
  have key : ∀ d : GapI, d ≤ 6 → chord d =
      if d.toNat < 2 then 0 else if d.toNat ≤ 2 then 1 else if d.toNat < 6 then 2 else 3 := by
    decide
  obtain ⟨c,c'⟩ := code_cut h h' 1
  obtain ⟨e,e'⟩ := code_cut h h' 3
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at c c' e e'
  have hb : |b-a| ≤ 3 := by rw [abs_of_nonneg h, ← e']; exact hle
  have htwo : dist (ray 3) (ray 0) = 2 := by norm_num [dist_eq_norm]
  have far : dist (ray b) (ray a) < 2 ↔ b-a < 3 := by
    rw [← htwo, dist_ray_lt_iff hb (by norm_num), sub_zero,
      abs_of_nonneg h, abs_of_pos (by norm_num)]
  change _ = chord (code a b)
  rw [dir_coe, dir_coe, span, dist_comm, key (code a b) hle]
  simp only [dist_ray_lt_one hb, dist_ray_eq_one hb, far, abs_of_nonneg h, c, c', e]
  split
  · rfl
  · rename_i hn
    simp only [le_iff_eq_or_lt, or_iff_left hn]

private lemma span_dir (a b : Ang) :
    span (dir a) (dir b) = chord (gapI (gap a b)) := by
  have key : ∀ d : Gap, ¬ gapI d ≤ 6 →
      gapI (-d) ≤ 6 ∧ chord (gapI (-d)) = chord (gapI d) := by decide
  by_cases h : gapI (gap a b) ≤ 6
  · exact span_dir_of_le a b h
  obtain ⟨hle, hc⟩ := key _ h
  rw [← gap_swap] at hle hc
  rw [span_swap, span_dir_of_le _ _ hle, hc]

lemma span_chord (g : GI) (a b : Ang) :
    span (dir a) (dir b) = chord (diff g a b) := by
  rw [span_congr (g.frame.dist_pt ..).symm, Frame.pt_dir, Frame.pt_dir,
      diff_frame, span_dir]

lemma span_sum (g : GI) (a b : Ang) :
    span (dir a + dir b) 0 = chord (diff g a b).opp := by
  have e : (diff g a b).opp = diff g a (b+3) := by
    rw [diff, ← gapI_add_six, diff, gap_add_three, Frame.sgn_add]
    have : g.frame.sgn (6 : Gap) = 6 := by unfold Frame.sgn; split <;> decide
    rw [this]
  rw [e, ← span_chord]
  apply span_congr
  simp [dist_eq_norm]

end Wind

lemma span_tip {H : Cover} {s : Score H} (v : View s) (x : ℂ) (a b : Ang) :
    span x (tip x a b) = radius (v.gap a b) := by
  simp only [radius, beq_iff_eq, v.gap_eq_zero]
  rw [span_swap]
  split
  · subst b
    rw [tip_self, span_one]
    simp [dist_eq_norm]
  · rename_i h
    rw [tip_ne x (Ne.symm h), add_assoc]
    refine (span_congr ?_).trans (Wind.span_sum v.f ..)
    simp [dist_eq_norm]

end OAI.Geometry.PlaneColoring.Band.Air
