module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Neck
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerPotentialStation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.Tiles
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapPlatform
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChordNormsInAxialCoordinates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.SmoothSawtooth

/-!
# Geometry of the rail at core scales

We work relative to Cartesian balls in the station frame. `rimGap`
measures radial area minus the stationary rail surface's radial area.
In the core, it precisely detects the surface because the meridian is
a graph over axial position there. We also relate
boundary separation to periodic axial separation, globally.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.EmissionCurve
open Analysis.AsymptoticField

variable [Scale] [EmissionCurve]

def rimGap (x : AsymptoticVector3) := area x - r (unz (x 2)) ^ 2 / 2

def rimSide (x : AsymptoticVector3) : Side := if rimGap x < 0 then .inner else .outer

theorem rimGap_neg {x : AsymptoticVector3} : rimGap x < 0 ↔ rimSide x = .inner := by simp [rimSide]

theorem rimSide_eq {x : AsymptoticVector3} {i} (h : Gap.onSide i 0 (rimGap x)) : rimSide x = i := by
  cases i
  · exact ite_eq_left h
  · exact ite_eq_right (lt_asymm h)

open ThroughLayer
open scoped FastPack

variable [Params] [Props]

export Track (chart_size)

theorem separates (p q : 𝓡 × 𝓡) :
    ‖bar (p.1 - q.1)‖ ≤ ‖Shoal.boundary p - Shoal.boundary q‖ := by
  rw [← Track.chord_cbar]
  change _ ≤ ‖MovingLoop.rev p.2 (meridian p.1 0) - MovingLoop.rev q.2 (meridian q.1 0)‖
  simpa only [meridian, zero_smul, add_zero] using MovingLoop.meridian_le_rev
    (x := pos p.1) (y := pos q.1) (r_pos _).le (r_pos _).le p.2 q.2

variable {x h : 𝓡}

theorem m_core (hx : Core x) (h : 𝓡) : meridian x h = (r x + h, z x) := by
  simp [meridian, pos, nu, hx.nr, hx.nz]

theorem radius_pos (x : 𝓡) (hh : ‖h‖ < 1) : 0 < r x + h := by
  rw [← neg_lt_iff_pos_add]
  exact PhysicalExtension.lt_of_norm_lt (r_pos _).le
    (by rw [norm_neg]; exact hh.trans_le (one_le_r _))

theorem chart_core {y : AsymptoticVector3} (hx : Core (y 0)) (hh : ‖y 2‖ < 1) :
    chart y = polar (z (y 0)) (y 1) ((r (y 0) + y 2) ^ 2 / 2) := by
  have hs (a : 𝓡) (ha : 0 ≤ a) : csqrt (2 * (a ^ 2 / 2)) = a :=
    Polar.rad_half_sq ha
  simp [chart, m_core hx, polar, hs _ (radius_pos _ hh).le]

theorem core_of_chart {y : AsymptoticVector3} (hh : ‖y 2‖ < 1)
    (hy : ‖chart y‖ ≤ scalePowerNorm 0.105) : Core (y 0) := by
  rw [chart_size hh] at hy
  exact (max_le_iff.mp hy).2

theorem regular_rimGap : Regular rimGap :=
  (Asymptotic.RegOn.area RegularOn.id).sub ((((regular_r.after regular_unz).after
    (RegularOn.id.apply 2)).pow _).div (.const _) fun _ _ => two_ne_zero)

theorem rimGap_chart {y : AsymptoticVector3} (hh : ‖y 2‖ < 1)
    (hy : ‖chart y‖ ≤ scalePowerNorm 0.105) :
    rimGap (chart y) = y 2 * (r (y 0) + y 2 / 2) := by
  have hx := core_of_chart hh hy
  rw [rimGap, chart_core hx hh, polar_two, hx.unz, r_bar,
    area_polar _ _ (by positivity)]
  ring

theorem rimSide_chart {y : AsymptoticVector3} (hh : ‖y 2‖ < 1) (hy : ‖chart y‖ ≤ scalePowerNorm 0.105)
    {i} (he : Gap.onSide i 0 (y 2)) : rimSide (chart y) = i := by
  apply rimSide_eq
  rw [rimGap_chart hh hy]
  have k := radius_pos (y 0) (h := y 2 / 2) (by simpa using hh)
  cases i
  · exact mul_neg_of_neg_of_pos he k
  · exact mul_pos he k

variable {p : AsymptoticVector3}

theorem domain_iff (hp : ‖p‖ ≤ scalePowerNorm 0.105) : p ∈ Shoal.domain ↔ rimGap p ≠ 0 := by
  apply not_congr
  constructor
  · rintro ⟨z, rfl⟩
    exact (rimGap_chart (by show ‖(0 : 𝓡)‖ < 1; simp) hp).trans (zero_mul _)
  · intro h
    obtain ⟨θ, hθ⟩ := exists_polar p
    let x := unz (p 2)
    have hp' := (norm_le_pi_norm p 2).trans hp
    have hx : Core x := .of_unz hp'
    have hz : z x = p 2 := z_unz (hp'.trans_lt (by tfast))
    have ha : area p = (r x) ^ 2 / 2 := sub_eq_zero.mp h
    refine ⟨(x, θ), (chart_core hx (by show ‖(0 : 𝓡)‖ < 1; simp)).trans ?_⟩
    change polar (z x) θ ((r x + 0) ^ 2 / 2) = p
    rwa [hz, add_zero, ← ha]

/-- Small chart heights in core keep area close to half. -/
theorem area_buffer (hx : Core x) {s : ℝ} (hh : ‖h‖ < s)
    (hs : scalePowerNorm (-0.65) < s) (hs' : s ≤ 1) :
    ‖(r x + h) ^ 2 / 2 - 1 / 2‖ < s := by
  rw [show (r x + h) ^ 2 / 2 - 1 / 2 = (h - (1 - r x)) * (r x + h + 1) / 2 by ring]
  rw [norm_div, norm_ofNat_col, div_one]
  exact (um_mul_right le_rfl
    (um_add (um_add hx.norm_r.le (hh.le.trans hs')) norm_one.le)).trans_lt
      (um_sub_lt hh (hx.offset.trans_lt hs))

theorem core_half (hp : ‖p‖ ≤ scalePowerNorm 0.105) {s : ℝ}
    (hs : scalePowerNorm (-0.65) < s) (hs' : s ≤ 1) :
    ‖r (unz (p 2)) ^ 2 / 2 - 1 / 2‖ < s := by
  have hx := Core.of_unz ((norm_le_pi_norm p 2).trans hp)
  have h0 : ‖(0 : 𝓡)‖ < s := by rw [norm_zero]; exact lt_trans (Real.exp_pos _) hs
  simpa only [add_zero] using area_buffer hx h0 hs hs'

private theorem core_depth (hp : ‖p‖ ≤ scalePowerNorm 0.105) :
    ‖r (unz (p 2)) ^ 2 / 2 - 1 / 2‖ ≤ PhysicalExtension.depth :=
  (core_half hp (by unfold PhysicalExtension.depth; tfast) PhysicalExtension.depth_lt.le).le

theorem core_inside (hp : ‖p‖ ≤ scalePowerNorm 0.105) (h : rimGap p < 0) :
    PhysicalExtension.Before 0 (area p) ∧ PhysicalExtension.Before (area p) (1 / 2) :=
  ⟨.of_le (area_nonneg _),
    (PhysicalExtension.Before.of_le (sub_neg.mp h).le).trans (.of_dist (core_depth hp))⟩

theorem mem_cartTile [ExRad] (hp : ‖p‖ ≤ scalePowerNorm 0.105) (h : 𝓡) :
    p + h • asymptoticUnitVec 2 ∈ (PhysicalExtension.cartTile (rimSide p)).dom := by
  let x := unz (p 2)
  have e : area (p + h • asymptoticUnitVec 2) = area p := by simp [area, asymptoticUnitVec]
  change area _ ∈ PhysicalExtension.strip _
  rw [e, rimSide]
  split
  next hp' => exact core_inside hp hp'
  next hp' =>
    have hle : r x ^ 2 / 2 ≤ area p := le_of_not_gt (mt sub_neg.mpr hp')
    refine ⟨(PhysicalExtension.Before.of_dist' (core_depth hp)).trans (.of_le hle), ?_⟩
    rw [norm_area_eq]
    rw [norm_asymptoticVector3_max] at hp
    apply pow_lt_pow_left₀ _ (by positivity) (by decide)
    exact (max_le_iff.mp hp).1.trans_lt (lt_of_lt_of_le (by tfast) ExRad.large)

end HarmonicTransfer.EmissionCurve

end

end OAI.MathematicalPhysics.NavierStokes
