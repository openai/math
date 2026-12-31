module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Panel.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphRadial

/-!
# Aperture calculus in fold labels

Attaching will keep careful track of apertures.
An annular cut of the top of E translates by radial inversion
to a lower radial cutoff on labels. For example, a marker changing
sign there, positive on the exterior, may be used to specify the
bottom set of a quiet cap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set World World.Panel

lemma rad_invert {x : V 3} (hx : -75 ≤ radClock x) :
    rad (invert x) = 1 / (64 * rad x) := by
  rw [invert, shift, rad_smul, abs_of_pos (Real.exp_pos _),
    ← radiusAt_radClock (large_of_radClock hx), radiusAt, rim,
    show -radClock x / 50 = -(radClock x / 100 + radClock x / 100) by ring,
    Real.exp_neg, Real.exp_add]
  field_simp
  ring

lemma angle_invert (x : V 3) : angle (invert x) = angle x :=
  angle_smul (Real.exp_pos _) _

/-- The outward radial gap, in label coordinates. -/
def lip (f : V 3 → ℝ) (z : V 3) : ℝ :=
  rad z - 1 / (64 * f (angle z))

section
variable {f : V 3 → ℝ} {z : V 3}

lemma lip_zero_neg (hf : 0 < f (angle 0)) : lip f 0 < 0 := by
  rw [lip, rad_zero, sub_neg]
  positivity

lemma lip_invert_nonneg {x : V 3} (hx : -75 ≤ radClock x) (hf : 0 < f (angle x)) :
    0 ≤ lip f (invert x) ↔ rad x ≤ f (angle x) := by
  have hx0 : 0 < rad x := lt_of_lt_of_le (by norm_num) (large_of_radClock hx)
  rw [lip, sub_nonneg, angle_invert, rad_invert hx,
    one_div_le_one_div (by positivity) (by positivity),
    mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 64)]

lemma lip_edge {θ : V 3} (hθ : rad θ = 1) (hf : rim ≤ f θ) :
    lip f (invert (f θ • θ)) = 0 := by
  have hp := rim_pos.trans_le hf
  have hr : rad (f θ • θ) = f θ := by rw [rad_smul, hθ, abs_of_pos hp, mul_one]
  have hc : -75 ≤ radClock (f θ • θ) :=
    le_trans (by norm_num) (radClock_nonneg.mpr (by rwa [hr]))
  rw [lip, angle_invert, angle_smul hp, angle_eq hθ, rad_invert hc, hr, sub_self]

lemma lip_leg (h : rim ≤ f (angle z)) (hz : rim ≤ rad z) : 0 ≤ lip f z := by
  rw [lip, sub_nonneg]
  refine le_trans ?_ hz
  rw [div_le_iff₀ (mul_pos (by norm_num) (rim_pos.trans_le h))]
  unfold rim at *
  linarith only [h]

private lemma radius_min : radiusAt (-75) ≤ 1 / (64 * (1 / 5)) := by
  rw [radiusAt, rim, neg_div, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [Real.add_one_le_exp (75 / 100)]

lemma lip_clock (h : f (angle z) ∈ Icc rim (1 / 5)) (hz : 0 ≤ lip f z) :
    -75 ≤ radClock z := by
  rw [le_radClock_iff le_rfl]
  refine radius_min.trans (le_trans ?_ (sub_nonneg.mp hz))
  have hp := rim_pos.trans_le h.1
  rw [one_div_le_one_div (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left h.2 (by norm_num)

lemma lip_nonneg_iff (hf : ∀ θ, rad θ = 1 → f θ ∈ Icc rim (1 / 5)) :
    0 ≤ lip f z ↔
      z ∈ exterior {x | rad x ∈ Icc rim (f (angle x))} := by
  have h (x : V 3) := hf _ (rad_angle x)
  constructor
  · intro hz
    rcases le_total 0 (radClock z) with h0 | hn
    · exact mem_exterior_of_leg h0
    have hb : radClock z ∈ Icc (-75) 75 := ⟨lip_clock (h z) hz, hn.trans (by norm_num)⟩
    have hi : 0 ≤ radClock (invert z) := by rw [radClock_invert hb]; exact neg_nonneg.mpr hn
    refine mem_exterior_of_invert hb ⟨radClock_nonneg.mp hi, ?_⟩
    apply (lip_invert_nonneg (le_trans (by norm_num) hi)
      (rim_pos.trans_le (h _).1)).mp
    rwa [invert_invert hb]
  · rintro (hl | ⟨x, hx, rfl⟩)
    · exact lip_leg (h _).1 (radClock_nonneg.mp hl)
    have hb : -75 ≤ radClock x := le_trans (by norm_num) (radClock_nonneg.mpr hx.1)
    exact (lip_invert_nonneg hb (rim_pos.trans_le (h _).1)).mpr hx.2

lemma lip_scale {s : ℝ} (hs : 0 < s) :
    lip f (s • z) = s * lip (fun θ => s * f θ) z := by
  rw [lip, angle_smul hs, rad_smul, abs_of_pos hs, lip, mul_sub]
  congr 1
  rw [mul_left_comm (64 : ℝ) s, div_mul_eq_div_div_swap _ s, mul_div_cancel₀ _ hs.ne']

lemma lip_outward {s : ℝ} (hs : 1 < s) (hf : 0 < f (angle z))
    (hz : 0 ≤ lip f z) : 0 < lip f (s • z) := by
  have hr := sub_nonneg.mp hz
  rw [lip, sub_pos, angle_smul (by positivity), rad_smul, abs_of_pos (by positivity)]
  have hp : 0 < 1 / (64 * f (angle z)) := by positivity
  exact hr.trans_lt (lt_mul_of_one_lt_left (hp.trans_le hr) hs)

end

/-- A continuous aperture with the right zero level still fits a prescribed
exterior when allowed to run a little negative. The upper range for
`f` here just leaves room inside `1/5`. -/
lemma lip_margin {f A : V 3 → ℝ} {ε : ℝ}
    (hf : ∀ θ, rad θ = 1 → f θ ∈ Icc rim 0.19)
    (hc : Continuous A)
    (hs : ∀ z, 0 ≤ A z ↔ 0 ≤ lip f z)
    (hp : ∀ z, 0 < A z ↔ 0 < lip f z) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z, -δ < A z →
      z ∈ exterior {x | rad x ∈ Icc rim (f (angle x) + ε)} := by
  obtain ⟨η, hη, h⟩ := exists_between (lt_min hε (show (0 : ℝ) < 0.01 by norm_num))
  have h1 : 1 < 1 + η := lt_add_of_pos_right _ hη
  let S := {z | rad z ≤ rim} ∩ {z | A ((1 + η) • z) ≤ 0}
  have hS : IsCompact S :=
    (isCompact_rad_le _).inter_right
      (isClosed_le (hc.comp (continuous_const_smul _)) continuous_const)
  have neg : ∀ z ∈ S, 0 < -A z := by
    intro z hz
    rw [neg_pos, ← not_le, hs z]
    exact fun h0 => hz.2.not_gt ((hp _).mpr
      (lip_outward h1 (rim_pos.trans_le (hf _ (rad_angle _)).1) h0))
  obtain ⟨δ, hδ, he⟩ := hS.exists_forall_le' (f := fun z => -A z)
    hc.neg.continuousOn neg
  refine ⟨δ, hδ, fun z hz => ?_⟩
  by_cases hr : rim ≤ rad z
  · exact mem_exterior_of_leg (radClock_nonneg.mpr hr)
  have hz' : 0 ≤ A ((1 + η) • z) := by
    by_contra! hb
    linarith only [he z ⟨(lt_of_not_ge hr).le, hb.le⟩, hz]
  have hu := (hs _).mp hz'
  rw [lip_scale (by positivity),
    mul_nonneg_iff_of_pos_left (by positivity : 0 < 1 + η)] at hu
  obtain ⟨he', hη'⟩ := lt_min_iff.mp h
  have hm θ (ht : rad θ = 1) : η * f θ < η :=
    mul_lt_of_lt_one_right hη ((hf θ ht).2.trans_lt (by norm_num))
  have hb θ (ht : rad θ = 1) : (1 + η) * f θ ∈ Icc rim (1 / 5) :=
    ⟨(hf θ ht).1.trans (le_mul_of_one_le_left (rim_pos.le.trans (hf θ ht).1) h1.le),
      by linarith only [hm θ ht, (hf θ ht).2, hη']⟩
  refine exterior_mono ?_ ((lip_nonneg_iff hb).mp hu)
  rintro x ⟨hl, hu⟩
  exact ⟨hl, hu.trans (by linarith only [hm _ (rad_angle x), he'])⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach
