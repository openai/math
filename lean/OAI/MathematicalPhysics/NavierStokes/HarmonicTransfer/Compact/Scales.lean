module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CompactDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DerivativeRateCalculusForPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoordinatesAcrossLayer
import OAI.Analysis.AsymptoticField.Ultrametric


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Compact

open Analysis.AsymptoticField Set Filter Topology HarmonicTransfer.Frame
open scoped FastPack

variable [Scale]

attribute [-simp] norm_cpowN

variable (w : Width) {a b c p q : 𝓡} {x y : Coord}

abbrev eQ : Coord := (0, 1)

abbrev χ (w : Width) (x : Coord) := xRate w (z x) x.2
abbrev R (w : Width) (x : Coord) := radialRate w (z x)
abbrev Rq (w : Width) (x : Coord) := qRate w (z x) x.2

/-- The conormal axial rate without the possible upstream loss for a wide central wave. -/
def normalRate (w : Width) (a : 𝓡) := max (phaseRate a) (zRate w a)

/-! ## Comparing rates -/

open Zone

theorem phase_pos (a : 𝓡) : 0 < phaseRate a :=
  div_pos bp' (lt_max_of_lt_left zero_lt_one)

theorem phase_le_B (a : 𝓡) : phaseRate a ≤ ‖B‖ :=
  div_le_self bp'.le (le_max_left ..)

theorem le_phase (ha : ‖a‖ ≤ ‖B‖) : 1 ≤ phaseRate a :=
  (one_le_div (lt_max_of_lt_left zero_lt_one)).mpr (max_le bp.le ha)

theorem phaseB (ha : ‖a‖ ≤ 1) : phaseRate a = ‖B‖ := by
  rw [phaseRate, max_eq_left ha, div_one]

theorem phase_eq (ha : 1 ≤ ‖a‖) : phaseRate a = ‖B‖ / ‖a‖ := by
  rw [phaseRate, max_eq_right ha]

theorem phase_pay (a : 𝓡) : max 1 ‖a‖ * phaseRate a = ‖B‖ :=
  mul_div_cancel₀ _ (lt_max_of_lt_left zero_lt_one).ne'

theorem phase_small {a} (ha : ‖B‖ < ‖a‖) : phaseRate a < 1 := by trop [ha, phase_pay a]

theorem normal_pos (a : 𝓡) : 0 < normalRate w a :=
  lt_max_of_lt_left (phase_pos a)

theorem normal_le_x (a q : 𝓡) : normalRate w a ≤ xRate w a q :=
  le_max_left ..

theorem phase_le_x (a q : 𝓡) : phaseRate a ≤ xRate w a q :=
  (le_max_left ..).trans (normal_le_x ..)

theorem z_le_x (a q : 𝓡) : zRate w a ≤ xRate w a q :=
  (le_max_right ..).trans (normal_le_x ..)

theorem x_pos (a q : 𝓡) : 0 < xRate w a q :=
  (phase_pos a).trans_le (phase_le_x ..)

theorem x_le (a q : 𝓡) : xRate w a q ≤ max w.zMax (phaseRate a) := by
  refine max_le (max_le (le_max_right ..) (le_max_of_le_left (zRate_le ..))) ?_
  split
  · rename_i h
    rw [h.1]
    exact le_max_of_le_left (by tfast)
  · exact le_max_of_le_left w.zMax_pos.le

theorem x_le_B (a q : 𝓡) : xRate w a q ≤ ‖B‖ :=
  (x_le w a q).trans (max_le (w.zMax_le.trans bp.le) (phase_le_B _))

theorem x_B (ha : ‖a‖ ≤ ‖B‖) (q) : xRate w a q = phaseRate a :=
  le_antisymm ((x_le ..).trans (max_le (w.zMax_le.trans (le_phase ha)) le_rfl)) (phase_le_x ..)

theorem x_narrow (a q : 𝓡) : xRate .narrow a q = normalRate .narrow a := by
  rw [xRate, ite_eq_right (by simp)]
  exact max_eq_left (normal_pos ..).le

theorem x_exterior (hq : ¬ Central q) (a) : xRate w a q = normalRate w a := by
  rw [xRate, ite_eq_right (by simp [hq])]
  exact max_eq_left (normal_pos ..).le

theorem x_far (ha : ‖emissionTimescale‖ < ‖a‖) (q) : xRate w a q = normalRate w a := by
  rw [xRate, ite_eq_right (by simp [ha.not_ge])]
  exact max_eq_left (normal_pos ..).le

theorem normal_B (ha : ‖a‖ ≤ ‖B‖) : normalRate w a = phaseRate a :=
  max_eq_left ((zRate_le ..).trans (w.zMax_le.trans (le_phase ha)))

theorem rad_le (a) : ‖B‖ ≤ radialRate w a := by
  rw [radialRate]
  split
  · exact le_max_left ..
  · exact le_rfl

theorem rad_one (a) : 1 < radialRate w a := bp.trans_le (rad_le ..)

theorem rad_pos (a) : 0 < radialRate w a := bp'.trans_le (rad_le ..)

theorem rad_B (ha : ‖a‖ ≤ ‖B‖) : radialRate w a = ‖B‖ := by
  simp [radialRate, max_eq_left ((min_le_right ‖emissionTimescale‖ _).trans ha)]

/-! ### Pure narrow phase, and extra width downstream -/

theorem normal_upstream (ha : ‖a‖ ≤ ‖emissionTimescale‖) (hu : ¬ (w = .wide ∧ 0 < a)) :
    normalRate w a = phaseRate a := by
  rcases le_or_gt ‖a‖ ‖B‖ with h | h
  · exact normal_B w h
  have num : w.zNum a = ‖B‖ := by
    cases w
    · rfl
    have neg : a < 0 :=
      lt_of_le_of_ne (le_of_not_gt (fun ha => hu ⟨rfl, ha⟩)) (norm_pos_iff.mp (bp'.trans h))
    rw [Width.zNum, ite_eq_left neg]
  apply max_eq_left
  have den : max 1 ‖a‖ ≤ w.zFar :=
    ((max_le (by tfast) ha).trans (by tfast)).trans w.le_zFar
  rw [zRate, num, min_eq_right den]
  exact min_le_right ..

theorem x_pure (ha : ‖a‖ ≤ ‖emissionTimescale‖) (q) : xRate .narrow a q = phaseRate a := by
  rw [x_narrow, normal_upstream _ ha (by simp)]

theorem normal_downstream (ha : ‖a‖ ≤ ‖emissionTimescale‖) (h : 0 ≤ a) :
    normalRate .wide a = max (phaseRate a) 1 := by
  unfold normalRate
  rw [zRate_eq_of_le]
  · rfl
  · simpa [Width.zNum, h.not_gt]

theorem x_downstream (ha : ‖a‖ ≤ ‖emissionTimescale‖) (h : 0 ≤ a) (q) :
    xRate w a q = normalRate w a := by
  cases w
  · exact x_narrow ..
  · apply le_antisymm _ (normal_le_x ..)
    rw [normal_downstream ha h, max_comm]
    exact x_le ..

theorem normal_pay (ha : ‖a‖ ≤ ‖emissionTimescale‖) :
    max 1 ‖a‖ * normalRate w a = radialRate w a := by
  rw [radialRate, min_eq_right ha]
  split
  · rename_i h
    rw [h.1, normal_downstream ha h.2.le]
    trop [phase_pay a]
  · rename_i h
    rw [normal_upstream w ha h, phase_pay]

theorem far_zRate (ha : ‖emissionTimescale‖ ≤ ‖a‖) : normalRate w a = zRate w a := by
  unfold normalRate phaseRate zRate
  apply max_eq_right
  trop [ha, w.rho_le_zMax, w.le_zFar, w.le_zNum a]

theorem normal_far_pay (ha : ‖emissionTimescale‖ ≤ ‖a‖) :
    ‖emissionTimescale‖ * normalRate w a ≤ radialRate w a := by
  have hr : w.zNum a ≤ radialRate w a := by
    cases w with
    | narrow => exact rad_le ..
    | wide =>
      rw [Width.zNum]
      split
      · exact rad_le ..
      rename_i h
      have hp : 0 < a := lt_of_le_of_ne (not_lt.mp h)
        (norm_pos_iff.mp ((by tfast : 0 < ‖emissionTimescale‖).trans_le ha)).symm
      rw [radialRate, ite_eq_left ⟨rfl, hp⟩, min_eq_left ha]
      exact le_max_right ..
  apply le_trans _ hr
  rw [far_zRate w ha, zRate]
  trop [ha, w.le_zFar, w.le_zNum a]

theorem phase_near (ha : ‖a‖ ≤ ‖emissionTimescale‖) : ‖B‖ / ‖emissionTimescale‖ ≤ phaseRate a := by
  rw [phaseRate]; trop [ha]

theorem x_time (ha : ‖a‖ ≤ ‖emissionTimescale‖) (h : 0 ≤ a) (q) : w.tRate ≤ xRate w a q := by
  cases w
  · exact (le_trans (by tfast) (phase_near ha)).trans (phase_le_x ..)
  · rw [x_downstream _ ha h, normal_downstream ha h]
    exact le_max_of_le_right (by tfast)

/-! ### Speed derivative rates -/

theorem radial_le_q (a q) : radialRate w a ≤ qRate w a q := le_max_left ..

theorem q_pos (a q) : 0 < qRate w a q := (rad_pos ..).trans_le (radial_le_q ..)

theorem q_near (ha : ‖a‖ ≤ ‖emissionTimescale‖) (q) :
    qRate w a q = max 1 ‖a‖ * xRate w a q := by
  rw [qRate, ite_eq_left ha]
  trop [normal_pay w ha, normal_le_x w a q, x_le_B w a q, rad_le w a]

theorem q_B (ha : ‖a‖ ≤ ‖B‖) (q) : qRate w a q = ‖B‖ := by
  rw [q_near _ (ha.trans (by tfast)), x_B w ha, phase_pay]

theorem q_far (ha : ‖emissionTimescale‖ < ‖a‖) (q) : qRate w a q = radialRate w a := by
  rw [qRate, ite_eq_right ha.not_ge, max_eq_left (rad_pos ..).le]

theorem q_downstream (ha : 0 ≤ a) (q) : qRate w a q = radialRate w a := by
  rcases le_or_gt ‖a‖ ‖emissionTimescale‖ with h | h
  · rw [q_near w h, x_downstream w h ha, normal_pay w h]
  · exact q_far w h q

/-! ### Envelope rates and the trace condition -/

theorem env_pos (x) : 0 < envRate w x := lt_max_of_lt_left (eraRate_pos ..)

theorem era_env (x) : eraRate w (t x) ≤ envRate w x := le_max_left ..

theorem env_lower (x) : ‖eraR‖ ≤ envRate w x := (eraRate_lower ..).trans (era_env ..)

theorem env_le (x) : envRate w x ≤ w.zMax := max_le (eraRate_le ..) (eraRate_le ..)

@[simp] theorem env_wide (x) : envRate .wide x = 1 := by simp [envRate]

theorem env_era (hx : x ∈ qSlab.dom) (hz : ‖z x‖ < ‖emissionTimescale‖) :
    envRate w x = eraRate w (t x) := by
  rw [envRate, eraRate_shift w (s := t x - _) (t := t x), max_self]
  simpa [norm_div, norm_of_mem_qBand hx.2]

theorem x_tail (ha : ‖emissionTimescale‖ ≤ ‖a‖) (q) : xRate .narrow a q ≤ ‖eraR‖ := by
  have hr := normal_far_pay .narrow ha
  rw [radialRate, ite_eq_right (by simp)] at hr
  rw [x_narrow]
  trop [hr]

/-- Either ordinary and chirped rates align for traces, or we are in
the exceptional wide central regime. -/
theorem trace_rate (hx : x ∈ qSlab.dom) (hq : ¬ Central x.2) :
    min (envRate w x) (χ w x) ≤ eRate w (t x) (z x) := by
  apply le_min
  · unfold χ
    rw [x_exterior w hq, normalRate, phaseRate, zRate]
    trop [env_le w x, w.le_zNum (z x), w.le_zFar, env_pos w x]
  · cases w with
    | wide => simp
    | narrow =>
      rcases lt_or_ge ‖z x‖ ‖emissionTimescale‖ with h | h
      · exact min_le_of_left_le (env_era _ hx h).le
      · exact min_le_of_right_le ((x_tail h _).trans (eraRate_lower ..))

/-! ## Axial shells -/

/-- Small common patch for uniform interpolation of radial and chirped rates. -/
def Shell (a b : 𝓡) : Prop := ‖b - a‖ < max 1 ‖a‖

namespace Shell

theorem small (h : ‖b - a‖ < 1) : Shell a b := lt_max_of_lt_left h

@[refl] theorem refl (a) : Shell a a := small (by simp)

theorem of_phase (h : ‖b - a‖ ≤ (phaseRate a)⁻¹) : Shell a b := by
  unfold Shell; trop [h, phase_pay a]

theorem size (h : Shell a b) : max 1 ‖b‖ = max 1 ‖a‖ := by
  unfold Shell at h; trop [h]

@[symm] theorem symm (h : Shell a b) : Shell b a := by rw [Shell, norm_sub_rev, h.size]; exact h

theorem trans (h : Shell a b) (g : Shell b c) : Shell a c := by
  rw [Shell, h.size] at g
  exact um_trans_lt g h

theorem norm (h : Shell a b) (ha : 1 ≤ ‖a‖) : ‖b‖ = ‖a‖ := by
  unfold Shell at h; trop [h, ha]

theorem le_iff (h : Shell a b) {r} (hr : 1 ≤ r) : ‖b‖ ≤ r ↔ ‖a‖ ≤ r := by
  simpa [hr] using (congrArg (· ≤ r) h.size).to_iff

theorem near (h : Shell a b) : ‖b‖ ≤ ‖emissionTimescale‖ ↔
    ‖a‖ ≤ ‖emissionTimescale‖ := h.le_iff (by tfast)

end Shell

theorem norm_q (hx : x ∈ qSlab.dom) : ‖x.2‖ = 1 := norm_of_mem_qBand hx.2

theorem low_exterior : ¬ Central qBand.lo := by
  change ¬ (‖(1 : 𝓡) / 2 - 1‖ < 1 ∨ ‖(1 : 𝓡) / 2 - 2‖ < 1)
  rw [show (1 : 𝓡) / 2 - 1 = -(1 / 2) by ring, show (1 : 𝓡) / 2 - 2 = -(3 / 2) by ring]
  rintro (h | h) <;> trop [h]

theorem high_exterior : ¬ Central qBand.hi := by
  change ¬ (‖(4 : 𝓡) - 1‖ < 1 ∨ ‖(4 : 𝓡) - 2‖ < 1)
  rw [show (4 : 𝓡) - 1 = 3 by ring, show (4 : 𝓡) - 2 = 2 by ring]
  rintro (h | h) <;> trop [h]

theorem central_iff (hq : ‖q - p‖ < 1) : Central q ↔ Central p := by
  have this (a) : ‖q - a‖ < 1 ↔ ‖p - a‖ < 1 :=
    ⟨um_trans_lt (um_symm_lt hq), um_trans_lt hq⟩
  exact or_congr (this 1) (this 2)

namespace Shell

theorem sign (h : Shell a b) (ha : 1 ≤ ‖a‖) : 0 < b ↔ 0 < a := by
  rw [Shell, max_eq_right ha] at h
  constructor
  · intro hb
    rw [← um_eq_of_near h] at h
    simpa using col_lt hb.le h
  · intro ha
    simpa using col_lt ha.le (um_symm_lt h)

theorem phase (h : Shell a b) : phaseRate b = phaseRate a := by rw [phaseRate, phaseRate, h.size]

theorem normal (h : Shell a b) : normalRate w b = normalRate w a := by
  rcases le_or_gt ‖a‖ ‖B‖ with ha | ha
  · rw [normal_B _ ha, normal_B _ ((h.le_iff bp.le).mpr ha), h.phase]
  have hn : 1 ≤ ‖a‖ := (bp.trans ha).le
  have num : w.zNum b = w.zNum a := by
    have iff : b < 0 ↔ a < 0 := by
      rw [← neg_pos, ← neg_pos]
      apply sign
      · rw [Shell, ← neg_sub', norm_neg, norm_neg]; exact h
      · simpa
    cases w
    · rfl
    · simp only [Width.zNum, iff]
  rw [normalRate, normalRate, h.phase, zRate, zRate, num, h.size]

theorem rad (h : Shell a b) : radialRate w b = radialRate w a := by
  rcases le_or_gt ‖a‖ ‖B‖ with ha | ha
  · rw [rad_B _ ha, rad_B _ ((h.le_iff bp.le).mpr ha)]
  have hn : 1 ≤ ‖a‖ := (bp.trans ha).le
  simp only [radialRate, h.norm hn, h.sign hn]

theorem chi (h : Shell a b) (hq : ‖q - p‖ < 1) : xRate w b q = xRate w a p := by
  classical
  rw [xRate, xRate]
  exact congrArg₂ max (h.normal w)
    (if_congr (and_congr Iff.rfl (and_congr h.near (central_iff hq))) rfl rfl)

theorem speed (h : Shell a b) (hq : ‖q - p‖ < 1) : qRate w b q = qRate w a p := by
  by_cases ha : ‖a‖ ≤ ‖emissionTimescale‖
  · rw [q_near _ ha, q_near _ (h.near.mpr ha), h.size, h.chi w hq]
  · simp [qRate, h.near, ha, h.rad]

end Shell

/-! ## Envelope incidence -/

private def offset (x : Coord) := -6 * emissionTimescale + ((t x + 6 * emissionTimescale) * x.2 - z x)

/-- Compare early-era status after crossing, without a large axial error. -/
private theorem offset_iff (hx : x ∈ qSlab.dom) :
    Era (offset x) ↔ Era (t x - z x / x.2) := by
  have hp := qBand.pos hx.2
  have key (s : 𝓡) :
      offset x ≤ -6 * emissionTimescale + s ↔ t x - z x / x.2 ≤ -6 * emissionTimescale + s / x.2 := by
    rw [offset, add_le_add_iff_left, ← div_le_div_iff_of_pos_right hp, sub_div,
      mul_div_cancel_right₀ _ hp.ne', add_sub_right_comm, neg_mul, add_comm,
      ← le_neg_add_iff_add_le]
  constructor
  · rintro ⟨s, hs, h⟩
    exact ⟨s / x.2, by simpa [norm_div, norm_q hx], (key s).mp h⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s * x.2, by simpa [norm_mul, norm_q hx], (key _).mpr
      (by simpa only [mul_div_cancel_right₀ _ hp.ne'])⟩

theorem env_shift (hx : x ∈ qSlab.dom) (hy : y ∈ qSlab.dom)
    (ht : ‖t y - t x‖ < ‖emissionTimescale‖)
      (hz : ‖z y - z x‖ < ‖emissionTimescale‖) (hq : ‖y.2 - x.2‖ < 1) :
    envRate w y = envRate w x := by
  have ho : ‖offset y - offset x‖ < ‖emissionTimescale‖ := by
    rw [show offset y - offset x =
      (t y - t x) * y.2 + (t x + 6 * emissionTimescale) *
        (y.2 - x.2) - (z y - z x) by unfold offset; ring]
    trop [ht, hz, hq, norm_q hy, Time.norm_le (Panel.t_dom hx)]
  classical
  refine congrArg₂ max (eraRate_shift w ht) ?_
  exact if_congr (and_congr Iff.rfl (by rw [← offset_iff hx, ← offset_iff hy, era_iff ho])) rfl rfl

/-! ## Steps and interpolation -/

variable {v : Coord} {s : 𝓡} {r : ℝ}

theorem env_inv (x) : (envRate w x)⁻¹ < ‖emissionTimescale‖ := by trop [env_lower w x]

@[simp] theorem snd_et : (et : Coord).2 = 0 := rfl
@[simp] theorem snd_ez : (ez : Coord).2 = 0 := rfl
@[simp] theorem snd_eQ : eQ.2 = 1 := rfl
@[simp] theorem t_eQ : t eQ = 0 := rfl
@[simp] theorem z_eQ : z eQ = 0 := rfl

theorem q_cap (x : Coord) (hv : v ∈ qSlab.cap) (hs : ‖s‖ ≤ 1) :
    ‖(x + s • v).2 - x.2‖ ≤ qBand.radius := by
  rw [Prod.snd_add, add_sub_cancel_left, Prod.smul_snd]
  exact um_smul_left hs hv.2

theorem q_cap_lt (x : Coord) (hv : v ∈ qSlab.cap) (hs : ‖s‖ ≤ 1) :
    ‖(x + s • v).2 - x.2‖ < 1 :=
  (q_cap x hv hs).trans_lt (by tfast)

theorem env_z (hx : x ∈ qSlab.dom) (hs : ‖s‖ < ‖emissionTimescale‖) :
    envRate w (x + s • ez) = envRate w x :=
  env_shift w hx (Panel.step_ez_mem hx s)
    (by simpa using (show 0 < ‖emissionTimescale‖ by tfast)) (by simpa)
    (by simp)

private theorem env_cap (hx : x ∈ qSlab.dom) (hv : v ∈ qSlab.cap) (hs : ‖s‖ ≤ 1) :
    envRate w (x + s • v) = envRate w x :=
  env_shift w hx (qSlab.step hx hv hs)
    ((Panel.step_t_cap x hv hs).trans_lt (by tfast))
    ((Panel.step_z_cap x hv hs).trans_lt (by tfast)) (q_cap_lt x hv hs)

private theorem patch {P : Coord → Prop}
    (h : ∀ v ∈ qSlab.cap, ∀ s : 𝓡, ‖s‖ ≤ 1 → P (x + s • v)) :
    ∀ᶠ y in 𝓝 x, P y := by
  have g : Tendsto (· - x) (𝓝 x) (𝓝 0) := by simpa using (continuous_id.tendsto x).sub_const x
  filter_upwards [g.eventually qSlab.cap_mem] with y hy
  simpa using h _ hy 1 norm_one.le

theorem env_local (hx : x ∈ qSlab.dom) : ∀ᶠ y in 𝓝 x, envRate w y = envRate w x :=
  patch fun _ hv _ => env_cap w hx hv

theorem ok_env : qSlab.RateOK ez (envRate w) :=
  .variableRate (fun _ _ => Panel.rate_z (env_pos ..))
    (fun x hx _ hs _ => (env_z w hx (hs.trans_lt (env_inv w x))).le)
    (fun _ hx _ hv _ hs => (env_cap w hx hv hs.le).le)

/-- A joint stability patch. -/
structure Same (x y : Coord) : Prop where
  shell : Shell (z x) (z y)
  qlt : ‖y.2 - x.2‖ < 1

namespace Same

@[refl] theorem refl (x) : Same x x := ⟨.refl _, by simp⟩

@[symm] theorem symm (h : Same x y) : Same y x :=
  ⟨h.shell.symm, um_symm_lt h.qlt⟩

theorem trans (h : Same x y) (g : Same y v) : Same x v :=
  ⟨h.shell.trans g.shell, um_trans_lt g.qlt h.qlt⟩

theorem xEq (h : Same x y) : χ w y = χ w x := h.shell.chi w h.qlt
theorem rEq (h : Same x y) : R w y = R w x := h.shell.rad w
theorem qEq (h : Same x y) : Rq w y = Rq w x := h.shell.speed w h.qlt

theorem cap (x) (hv : v ∈ qSlab.cap) (hs : ‖s‖ ≤ 1) : Same x (x + s • v) :=
  ⟨.small ((Panel.step_z_cap x hv hs).trans_lt (by tfast)), q_cap_lt x hv hs⟩

theorem eventually (x) : ∀ᶠ y in 𝓝 x, Same x y :=
  patch fun _ hv _ => cap x hv

theorem zStep (hr : phaseRate (z x) ≤ r) (hs : ‖s‖ ≤ r⁻¹) : Same x (x + s • ez) := by
  refine ⟨.of_phase ?_, by simp⟩
  simpa using hs.trans (inv_anti₀ (phase_pos _) hr)

theorem qStep (x) (hs : ‖s‖ < 1) : Same x (x + s • eQ) :=
  ⟨by rw [map_add, map_smul, z_eQ, smul_zero, add_zero], by simpa⟩

end Same

private theorem ok_z {r : Coord → ℝ} (hr : ∀ x, phaseRate (z x) ≤ r x)
    (he : ∀ ⦃x y⦄, Same x y → r y = r x) : qSlab.RateOK ez r :=
  .variableRate (fun _ _ => Panel.rate_z ((phase_pos _).trans_le (hr _)))
    (fun x _ _ hs _ => (he (.zStep (hr x) hs)).le)
    (fun x _ _ hv _ hs => (he (.cap x hv hs.le)).le)

private theorem ok_q {r : Coord → ℝ} (hr : ∀ x, 1 < r x)
    (he : ∀ ⦃x y⦄, Same x y → r y = r x) : qSlab.RateOK eQ r :=
  .variableRate (fun x _ => rate_q (hr x).le)
    (fun x _ _ hs _ => (he (.qStep x (hs.trans_lt (inv_lt_one_of_one_lt₀ (hr x))))).le)
    (fun x _ _ hv _ hs => (he (.cap x hv hs.le)).le)

theorem ok_x : qSlab.RateOK ez (χ w) :=
  ok_z (fun _ => phase_le_x ..) (fun _ _ h => h.xEq w)

theorem ok_normal : qSlab.RateOK ez (fun x => normalRate w (z x)) :=
  ok_z (fun _ => le_max_left ..) (fun _ _ h => h.shell.normal w)

theorem ok_radial : qSlab.RateOK eQ (R w) :=
  ok_q (fun _ => rad_one ..) (fun _ _ h => h.rEq w)

theorem ok_speed : qSlab.RateOK eQ (Rq w) :=
  ok_q (fun _ => (rad_one ..).trans_le (radial_le_q ..)) (fun _ _ h => h.qEq w)

/-! ## Radial steps -/

def arm (x : Coord) : 𝓡 := if ‖z x‖ ≤ ‖emissionTimescale‖ then z x else 0

theorem radial_eq (x) : radial x = arm x • ez + x.2 • eQ := by
  simp [radial, arm, eQ]

@[simp] theorem t_radial (x) : t (radial x) = 0 := by simp [radial_eq]; rfl

@[simp] theorem z_radial (x) : z (radial x) = arm x := by
  rw [radial_eq, map_add, map_smul, map_smul, z_ez, z_eQ]
  simp

@[simp] theorem snd_radial (x) : (radial x).2 = x.2 := by simp [radial_eq]

theorem arm_le (x) : ‖arm x‖ ≤ ‖z x‖ := by unfold arm; split <;> simp

theorem arm_normal (x) : ‖arm x‖ * normalRate w (z x) ≤ R w x := by
  unfold arm R
  split
  · rename_i hz
    trop [normal_pay w hz, normal_pos w (z x)]
  · simpa using (rad_pos w (z x)).le

theorem arm_x (x) : ‖arm x‖ * χ w x ≤ Rq w x := by
  unfold arm χ Rq
  split
  · exact (ite_eq_left ‹_›).symm.le.trans (le_max_right ..)
  · simpa using (q_pos w (z x) x.2).le

theorem Same.radialStep (hx : x ∈ qSlab.dom) (hs : ‖s‖ < 1) :
    Same x (x + s • radial x) := by
  constructor
  · rw [Shell, map_add, add_sub_cancel_left, map_smul, z_radial]
    trop [arm_le x, hs]
  · simpa [norm_mul, norm_q hx]

theorem radial_move (hx : x ∈ qSlab.dom) (hs : ‖s‖ < 1) :
    radial (x + s • radial x) = (1 + s) • radial x := by
  have ar : arm (x + s • radial x) = (1 + s) * arm x := by
    simp only [arm, (Same.radialStep hx hs).shell.near]
    split
    · rename_i h
      simp [arm, h, add_mul]
    · simp
  have sq : (x + s • radial x).2 = (1 + s) * x.2 := by simp [add_mul]
  rw [radial_eq, ar, sq, radial_eq, smul_add, smul_smul, smul_smul]

theorem radial_step (hx : x ∈ qSlab.dom) (hr : 1 ≤ r) :
    ∃ s : 𝓡, ‖s‖ = r⁻¹ ∧ ∀ u ∈ Icc (0 : 𝓡) 1, x + (u * s) • radial x ∈ qSlab.dom := by
  obtain ⟨s, hs, hg⟩ := (rate_q hr).step x hx
  refine ⟨s / x.2, by simpa [norm_div, norm_q hx], fun u hu => ?_⟩
  rw [radial_eq, smul_add, smul_smul, smul_smul, add_comm (_ • ez), ← add_assoc,
    mul_assoc, div_mul_cancel₀ _ (qBand.ne hx.2)]
  exact Panel.step_ez_mem (hg u hu).1 _

end HarmonicTransfer.Compact

end

end OAI.MathematicalPhysics.NavierStokes
