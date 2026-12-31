module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Rim radius in expanding coordinates

On the overlap of the two ball charts the stereographic radii are exchanged
by `rflip`, inversion in the radius of the reference rim. To carry the
description of support regions from the capped geometry over to this
setting, we often work in expanding coordinates with `radF`, a globally
smooth extension of the overlap *interior* radius. It is strictly below 0.18,
so a region defined by e.g. `radF x ∈ Icc 0.123 r`, `r ≥ 0.18` describes
an entire closed ball.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Real Filter Set
open scoped Topology ContDiff

def rflip (r : ℝ) : ℝ := 0.015625 / r

def softRad (x : V 3) : ℝ :=
  0.087 + (rad x - 0.087) * smoothTransition (500 * (rad x - 0.087))

def radF (x : V 3) : ℝ := rflip (softRad x)

variable {a b : ℝ} {x : V 3}

lemma rflip_pos (h : 0 < a) : 0 < rflip a := by unfold rflip; positivity

@[simp] lemma rflip_rflip (a : ℝ) : rflip (rflip a) = a :=
  div_div_cancel₀ (by norm_num)

lemma rflip_antitone : StrictAntiOn rflip (Ioi 0) := fun _ ha _ _ hab =>
  div_lt_div_of_pos_left (by norm_num) ha hab

lemma rflip_le_iff (ha : 0 < a) (hb : 0 < b) : rflip a ≤ b ↔ rflip b ≤ a := by
  simpa using (rflip_antitone.le_iff_ge ha (rflip_pos hb))

lemma le_rflip_iff (ha : 0 < a) (hb : 0 < b) : a ≤ rflip b ↔ b ≤ rflip a := by
  simpa using rflip_antitone.le_iff_ge (rflip_pos ha) hb

lemma softRad_small (h : rad x ≤ 0.087) : softRad x = 0.087 := by
  rw [softRad, smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

lemma softRad_eq (h : 0.089 ≤ rad x) : softRad x = rad x := by
  rw [softRad, smoothTransition.one_of_one_le (by linarith), mul_one]
  ring

lemma le_softRad (x : V 3) : 0.087 ≤ softRad x := by
  rcases le_total (rad x) 0.087 with h|h
  · exact (softRad_small h).ge
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (smoothTransition.nonneg _))

lemma softRad_pos (x : V 3) : 0 < softRad x :=
  lt_of_lt_of_le (by norm_num) (le_softRad x)

lemma softRad_lt (h : rad x < 0.089) : softRad x < 0.089 := by
  rcases le_total (rad x) 0.087 with h'|h'
  · rw [softRad_small h']; norm_num
  · have m := mul_le_mul_of_nonneg_left
      (smoothTransition.le_one (500 * (rad x - 0.087))) (sub_nonneg.mpr h')
    dsimp [softRad]
    linarith

lemma contDiff_softRad : ContDiff ℝ ∞ softRad := by
  rw [contDiff_iff_contDiffAt]; intro x
  rcases eq_or_ne x 0 with rfl|hx
  · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0.087 : ℝ)) ?_
    filter_upwards [continuous_rad.continuousAt.eventually
      (gt_mem_nhds (by norm_num : rad (0 : V 3) < 0.087))] with y hy
    exact softRad_small hy.le
  · have := (contDiffAt_rad (k := ∞) hx)
    unfold softRad
    fun_prop

lemma contDiff_radF : ContDiff ℝ ∞ radF :=
  contDiff_const.div contDiff_softRad fun x => (softRad_pos x).ne'

lemma continuous_radF : Continuous radF := contDiff_radF.continuous

lemma radF_pos (x : V 3) : 0 < radF x := rflip_pos (softRad_pos x)

lemma radF_lt (x : V 3) : radF x < 0.18 :=
  (rflip_antitone.antitoneOn (by norm_num : (0.087 : ℝ) ∈ Ioi 0)
    (softRad_pos x) (le_softRad x)).trans_lt (by norm_num [rflip])

lemma radF_eq (h : 0.089 ≤ rad x) : radF x = rflip (rad x) := by
  rw [radF, softRad_eq h]

lemma le_rad_of_radF_le (h : radF x ≤ 0.175) : 0.089 < rad x := by
  have m : 0.089 < softRad x :=
    lt_of_lt_of_le (by norm_num [rflip]) ((rflip_le_iff (softRad_pos x) (by norm_num)).mp h)
  rcases lt_or_ge (rad x) 0.089 with u|u
  · exact (not_lt_of_ge m.le (softRad_lt u)).elim
  · rwa [softRad_eq u] at m

lemma radF_le_iff (h : 0 < a) (ha : a ≤ 0.175) : radF x ≤ a ↔ rflip a ≤ rad x := by
  rw [radF, rflip_le_iff (softRad_pos x) h]
  rcases lt_or_ge (rad x) 0.089 with u|u
  · have v : 0.089 < rflip a :=
      lt_of_lt_of_le (by norm_num [rflip]) (rflip_antitone.antitoneOn h (by norm_num) ha)
    exact iff_of_false (softRad_lt u |>.trans v |>.not_ge) (u.trans v).not_ge
  · rw [softRad_eq u]

lemma le_radF_iff (h : 0 < a) (ha : a ≤ 0.175) : a ≤ radF x ↔ rad x ≤ rflip a := by
  rw [radF, le_rflip_iff h (softRad_pos x)]
  rcases lt_or_ge (rad x) 0.089 with u|u
  · have v : 0.089 < rflip a :=
      lt_of_lt_of_le (by norm_num [rflip]) (rflip_antitone.antitoneOn h (by norm_num) ha)
    exact iff_of_true ((softRad_lt u).trans v).le (u.trans v).le
  · rw [softRad_eq u]

lemma radF_lt_iff (h : 0 < a) (ha : a ≤ 0.175) : radF x < a ↔ rflip a < rad x :=
  lt_iff_lt_of_le_iff_le (le_radF_iff h ha)

lemma lt_radF_iff (h : 0 < a) (ha : a ≤ 0.175) : a < radF x ↔ rad x < rflip a :=
  lt_iff_lt_of_le_iff_le (radF_le_iff h ha)

lemma radF_mem_iff (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 0.175) :
    radF x ∈ Icc a b ↔ rad x ∈ Icc (rflip b) (rflip a) := by
  rw [mem_Icc, le_radF_iff ha (hab.trans hb), radF_le_iff (ha.trans_le hab) hb]
  exact and_comm

lemma isCompact_le_radF (ha : 0 < a) (ha' : a ≤ 0.175) : IsCompact {x | a ≤ radF x} := by
  simp_rw [le_radF_iff ha ha']
  exact isCompact_rad_le _

attribute [irreducible] radF

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
