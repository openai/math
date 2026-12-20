module
public import OAI.NumberTheory.BSD.C15.Drop.Ramp
public import OAI.NumberTheory.BSD.Prob.Flags.Rect
import OAI.NumberTheory.BSD.Prob.Flags.Tensor
import OAI.NumberTheory.BSD.C05.Flags.Scut
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Testing a map from one tensor ramp to another

It suffices to test rational rectangles in the source against rational
crosses in the target, with some slack in depth.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Mixed.IsRamp

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
variable {u v : ℚ} {x : ℝ → L} {y : ℝ → M}
variable {R : ℝ}

private theorem exists_lower (hx : IsRamp u x) (hR : 0 < R)
    {a b : ℝ} (hab : a < b) (h : x (b / R) ≠ ⊥) :
    ∃ i : ℚ, 0 ≤ i ∧ i < u ∧ a < R*i ∧ x (b/R) ≤ x i := by
  rcases lt_or_ge a 0 with ha|ha
  · refine ⟨0, le_rfl, ?_, by simpa using ha, by rw [Rat.cast_zero, hx.top le_rfl]; exact le_top⟩
    have hn : 0 < len (x (b/R)) :=
      lt_of_le_of_ne (len_nonneg _) (Ne.symm (mt len_eq_zero.mp h))
    exact_mod_cast hn.trans_le ((len_le_total _).trans_eq hx.total_eq)
  · obtain ⟨i, hi, hi'⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hR).mpr hab)
    refine ⟨i, ?_, ?_, (div_lt_iff₀' hR).mp hi, hx.anti hi'.le⟩
    · exact_mod_cast (div_nonneg ha hR.le).trans hi.le
    · exact_mod_cast hi'.trans (lt_of_not_ge (mt hx.bot h))

private theorem exists_upper (hx : IsRamp u x) (hR : 0 < R)
    {a b : ℝ} (hab : a < b) (h : x (a / R) ≠ ⊤) :
    ∃ i : ℚ, 0 < i ∧ R*i < b ∧ x i ≤ x (a/R) := by
  obtain ⟨i, hi, hi'⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hR).mpr hab)
  refine ⟨i, ?_, (lt_div_iff₀' hR).mp hi', hx.anti hi.le⟩
  exact_mod_cast (lt_of_not_ge (mt hx.top h)).trans hi

private theorem test_source (hx : IsRamp u x) (hy : IsRamp v y)
    (G : Rect L M P) (hR : 0 < R) (t : ℝ) {p : P}
    (h : ∀ i j : ℚ, 0 ≤ i → i < u → 0 ≤ j → j < v → t < R*(i+j : ℝ) →
      G.box (x i) (y j) ≤ p) :
    scut (G.tensor (rampFlag R x) (rampFlag R y)) t ≤ p := by
  rw [G.scut_tensor']
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
  rw [hx.cut_rampFlag hR, hy.cut_rampFlag hR]
  by_cases ha : x (a/R) = ⊥
  · simp [ha]
  by_cases hb : y (b/R) = ⊥
  · simp [hb]
  obtain ⟨i,h0,hi,hi',hxi⟩ := hx.exists_lower hR (sub_lt_iff_lt_add.mpr hab) ha
  obtain ⟨j,h0',hj,hj',hyj⟩ := hy.exists_lower hR (sub_lt_comm.mp hi') hb
  exact (G.box_mono hxi hyj).trans (h i j h0 hi h0' hj (by cash only [hj']))

private theorem test_target (hx : IsRamp u x) (hy : IsRamp v y)
    (G : Rect L M P) (hR : 0 < R) (t : ℝ) {p : P}
    (h : ∀ i j : ℚ, 0 < i → 0 < j → R*(i+j : ℝ) < t →
      p ≤ G.cross (x i) (y j)) :
    p ≤ cut (G.tensor (rampFlag R x) (rampFlag R y)) t := by
  rw [G.cut_tensor']
  refine le_iInf fun a => le_iInf fun b => le_iInf fun hab => ?_
  rw [hx.cut_rampFlag hR, hy.cut_rampFlag hR]
  by_cases ha : x (a/R) = ⊤
  · simp [ha]
  by_cases hb : y (b/R) = ⊤
  · simp [hb]
  obtain ⟨i,hi,hi',hxi⟩ := hx.exists_upper hR (lt_sub_iff_add_lt.mpr hab) ha
  obtain ⟨j,hj,hj',hyj⟩ := hy.exists_upper hR (lt_sub_comm.mp hi') hb
  exact (h i j hi hj (by cash only [hj'])).trans (G.cross_mono hxi hyj)

variable {L' M' P' : Type*} [RankLat L'] [RankLat M'] [RankLat P']
variable {u' v' : ℚ} {x' : ℝ → L'} {y' : ℝ → M'}

public theorem test (hx : IsRamp u x) (hy : IsRamp v y) (hx' : IsRamp u' x') (hy' : IsRamp v' y')
    (G : Rect L M P) (G' : Rect L' M' P')
    (hR : 0 < R) (e : ℚ) {f : P → P'} {g : P' → P} (gc : GaloisConnection f g)
    (h : ∀ i j r s : ℚ, 0 ≤ i → i < u → 0 ≤ j → j < v → 0 < r → 0 < s → r+s < i+j+e →
      f (G.box (x i) (y j)) ≤ G'.cross (x' r) (y' s)) (t : ℝ) :
    f (cut (G.tensor (rampFlag R x) (rampFlag R y)) t) ≤
      cut (G'.tensor (rampFlag R x') (rampFlag R y')) (t + R*e) := by
  refine hx'.test_target hy' G' hR _ fun r s hr hs hrs => (gc _ _).mpr ?_
  refine (cut_le_scut _ (sub_lt_iff_lt_add.mpr hrs)).trans ?_
  refine hx.test_source hy G hR _ fun i j hi hi' hj hj' hij =>
    (gc _ _).mp (h i j r s hi hi' hj hj' hr hs ?_)
  have : (r:ℝ) + s < i + j + e := by cash only [hR, hij]
  exact_mod_cast this

end OAI.NumberTheory.BSD.Mixed.IsRamp
