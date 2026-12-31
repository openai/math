module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Explicit radial clipping on the auxiliary torus -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

/-- Recover the generating formula on a slightly enlarged cube. This simplifies
computability questions: approximate choice of lattice translate suffices. -/
lemma periodize_eq' {E : Type*} {f : V 3 → E} {b : ℝ} (hb : b < 1 / 2) {c : E}
    (hc : ∀ x, b < ‖x‖ → f x = c) {x : V 3} (hx : ‖x‖ < 1 - b) :
    periodize f x = f x := by
  obtain hx' | hx' := lt_or_ge ‖x‖ (1 / 2)
  · exact periodize_eq _ hx'
  by_cases h : b < ‖reduce x‖
  · exact (hc _ h).trans (hc _ (hb.trans_le hx')).symm
  obtain ⟨m, hm⟩ := exists_reduce x
  have he : reduce x - x = latt m := sub_eq_iff_eq_add'.mpr hm
  have h1 : ‖latt m‖ < 1 := by
    simpa only [he] using (norm_sub_le (reduce x) x).trans_lt
      ((add_lt_add_of_le_of_lt (not_lt.mp h) hx).trans_eq (add_sub_cancel _ _))
  have h0 : m = 0 := by
    ext i
    have hi : |(m i : ℝ)| < 1 := (norm_le_pi_norm (latt m) i).trans_lt h1
    rw [abs_lt] at hi
    norm_cast at hi
    change m i = 0
    omega
  subst m
  rw [latt_zero, add_zero] at hm
  exact congrArg f hm

def cutRad (a b : ℝ) (x : V 3) : ℝ :=
  Real.smoothTransition ((b ^ 2 - rad x ^ 2) / (b ^ 2 - a ^ 2))

lemma cutRad_mem (a b : ℝ) (x : V 3) : cutRad a b x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma contDiff_cutRad (a b : ℝ) : ContDiff ℝ ∞ (cutRad a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_sq_rad).div_const _)

/-- Smooth periodic clip to the disk of radius b, idle through radius a. -/
def clipRad (a b : ℝ) : V 3 → V 3 := periodize fun x => cutRad a b x • x

lemma isPeriodic_clipRad (a b : ℝ) : IsPeriodic (clipRad a b) :=
  isPeriodic_periodize _

variable {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
include ha hab

lemma cutRad_one {x : V 3} (hx : rad x ≤ a) : cutRad a b x = 1 := by
  have h : 0 < b ^ 2 - a ^ 2 :=
    sub_pos.mpr (sq_lt_sq' ((neg_neg_of_pos (ha.trans_lt hab)).trans_le ha) hab)
  exact Real.smoothTransition.one_of_one_le ((one_le_div h).mpr
    (sub_le_sub_left (pow_le_pow_left₀ (rad_nonneg x) hx 2) _))

lemma cutRad_zero {x : V 3} (hx : b ≤ rad x) : cutRad a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_pow_left₀ (ha.trans hab.le) hx 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ ha hab.le 2)))

private lemma clip_zero (x : V 3) (hx : b < ‖x‖) : cutRad a b x • x = 0 := by
  rw [cutRad_zero ha hab (hx.le.trans (norm_le_rad x)), zero_smul]

lemma clipRad_lt (x : V 3) : rad (clipRad a b x) < b := by
  simp only [clipRad, periodize]
  rcases lt_or_ge (rad (reduce x)) b with hx | hx
  · obtain ⟨h₀, h₁⟩ := cutRad_mem a b (reduce x)
    rw [rad_smul, abs_of_nonneg h₀]
    exact (mul_le_of_le_one_left (rad_nonneg _) h₁).trans_lt hx
  · rw [cutRad_zero ha hab hx, zero_smul, rad_zero]
    exact ha.trans_lt hab

variable (hb : b < 1 / 2)
include hb

lemma clipRad_eq {x : V 3} (hx : rad x ≤ a) : clipRad a b x = x := by
  unfold clipRad
  rw [periodize_eq _ (((norm_le_rad x).trans hx).trans_lt (hab.trans hb)),
    cutRad_one ha hab hx, one_smul]

lemma clipRad_formula {x : V 3} (hx : ‖x‖ < 1 - b) :
    clipRad a b x = cutRad a b x • x :=
  periodize_eq' hb (clip_zero ha hab) hx

lemma contDiff_clipRad : ContDiff ℝ ∞ (clipRad a b) :=
  contDiff_periodize ((contDiff_cutRad _ _).smul contDiff_id) hb (clip_zero ha hab)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
