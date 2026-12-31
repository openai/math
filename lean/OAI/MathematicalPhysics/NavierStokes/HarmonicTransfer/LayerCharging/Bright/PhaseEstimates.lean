module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.ConstructingGratingPhase
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Hours
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Arclength
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Arithmetic
import OAI.Analysis.AsymptoticField.Chain
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slice


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale]

namespace Bright
open HarmonicTransfer.Seam (epoch)
open Skyline
variable [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
  [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw] [Choir] [Choir.Law]
  [ChargingGeometry.Ray] [Mallet]
-- As in Phase, keep the shared context (some laws only needed for later properties).

/-!
## Two-leg estimates on the phase
-/

omit [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
  [Choir] [Choir.Law] [ChargingGeometry.Ray] [Mallet] in
theorem day_open {b s q} (hg : gate b s q ≠ 0) : day b s q ≠ 0 :=
  (SkylineLaw.gate_day hg).symm ▸ one_ne_zero

variable {slow : Bool} {b : Block} {s : Strip} {c : 𝓡} {h : Co Plain} {z : Blank}
local notation "d" => dial b s
local notation "v" => h.vel z.ub
variable (hz : Blank.Result slow (dial b s).qRate b s c h z)
include hz

local notation "ψ" => phase b s v z.k
variable {x : PlainPt}

omit [MovingLoop.Wind] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
theorem k_le (x) : ‖z.k x‖ ≤ 1 :=
  (z.k.norm_apply_le x).trans hz.k_bound

omit hz [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [ChargingGeometry.Selected]
  [Skyline] [SkylineLaw] [Choir] [Choir.Law] [ChargingGeometry.Ray] [Mallet] in
theorem shear_mul (hx : x ∈ plain.dom) :
    ‖1 - Frame.t x‖ * max 1 ‖lab b s x.2‖ ≤ shear b s x := by
  rw [mul_comm, max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
  exact max_le_max (norm_one_sub_le hx.1.1.1) le_rfl

theorem phase_le (hx : x ∈ plain.dom) : ‖ψ x‖ ≤ shear b s x := by
  let B := max 1 ‖lab b s x.2‖
  have day_le w : ‖top b s w‖ ≤ 1 :=
    ((top b s).norm_apply_le _).trans (SkylineLaw.day_mask b s).pick_le
  have swing (w) (hw : w ∈ plain.dom) : ‖TrigonometricField.dz ψ w‖ ≤ ‖MovingLoop.g (point w)‖ := by
    simp only [dz_phase hz, zForm, TrigonometricField.mul_apply,
      TrigonometricField.sub_apply, metric_apply hw, length,
      TrigonometricField.const_apply]
    refine um_mul_left (day_le _) (um_sub (um_mul_right (norm_algebraMap' _ _).le (k_le hz _)) ?_)
    rw [norm_algebraMap', (d).norm_period]
    exact MovingLoop.one_le_g _
  rw [← sub_zero (ψ x), show (0 : 𝓒) = 0 + (1 - Frame.t x) • 0 by simp]
  refine two_leg (phase_clear hz).period hx (.const 0) (fun _ => rfl) rfl 0 zero_le_one
    (B := B) ?_ ?_ ?_ (le_max_left ..) (shear_mul hx)
  · intro ξ
    rw [dirDerivWithin_const, sub_zero, one_mul, ← Seam.quiet_epoch.still.rest.g]
    exact swing _ (setZ_mem (setT_mem hx epoch_mem) _)
  · intro t ht
    simp only [dt_phase hz, tForm, add_zero, TrigonometricField.neg_apply,
      norm_neg, TrigonometricField.mul_apply]
    exact um_mul_left (day_le _) (um_mul_right
      (vel_le hz (setT_mem hx (hours.ordConnected.uIcc_subset epoch_mem hx.1.1.1 ht)))
      (k_le hz _))
  · rw [phase_mark (setZ_mem (setT_mem hx epoch_mem) 0) rfl rfl,
      smul_zero, sub_zero, cOfReal_apply, norm_algebraMap', norm_mul]
    exact (mul_le_mul_of_nonneg_left (hours_left hx.1.1.1) (norm_nonneg _)).trans (le_max_right ..)

omit [Choir.Law] in
theorem dt_gate (hx : x ∈ plain.dom) (hg : gate b s x.2 ≠ 0) :
    TrigonometricField.dt ψ x = -(v x * z.k x) := by
  simp only [dt_phase hz, tForm, TrigonometricField.neg_apply,
    TrigonometricField.mul_apply, top_apply _ _ hx,
    SkylineLaw.gate_day hg, map_one, one_mul]

theorem dz_gate (hx : x ∈ plain.dom) (hg : gate b s x.2 ≠ 0) :
    TrigonometricField.dz ψ x = MovingLoop.g (point x) * z.k x - (d).period := by
  simp only [dz_phase hz, zForm, TrigonometricField.mul_apply,
    TrigonometricField.sub_apply, top_apply _ _ hx,
    SkylineLaw.gate_day hg, map_one, one_mul, length, TrigonometricField.const_apply, metric_apply hx]

omit [Choir.Law] in
private theorem tv (hx : x ∈ plain.dom) (hg : gate b s x.2 ≠ 0) (ht : 2 / 3 ≤ Frame.t x) :
    ‖TrigonometricField.dt ψ x + cOfReal (lab b s x.2)‖ ≤
      scalePowerNorm (-0.84) * max 1 ‖lab b s x.2‖ := by
  let V : 𝓒 := lab b s x.2
  rw [dt_gate hz hx hg]
  change ‖_ + V‖ ≤ _
  rw [show -(v x * z.k x) + V = -((v x - V) * z.k x + (z.k x - 1) * V) by ring, norm_neg]
  refine um_add (um_mul_right (vel_quiet hz hx ht) (k_le hz _)) ?_
  rw [norm_mul, show ‖V‖ = _ from norm_algebraMap' _ _]
  exact mul_le_mul (k_quiet hz hx ht) (le_max_right ..) (norm_nonneg _) (Real.exp_pos _).le

omit hz [FarApart] [Layout] [ChargingGeometry.Selected] [Skyline]
  [SkylineLaw] [Choir] [Choir.Law] [ChargingGeometry.Ray] [Mallet] in
theorem pause {t} (h : 2 / 3 ≤ t) : MovingLoop.RestAt t ChargingGeometry.calm :=
  MovingLoop.Room.pause_calm (ChargingGeometry.after_calm
    ((by norm_num [ChargingGeometry.calm] : ChargingGeometry.calm ≤ 2 / 3).trans h))

/-- Quiet comparison, in periodic coordinates. -/
theorem phase_quiet (hx : x ∈ plain.dom) (hg : gate b s x.2 ≠ 0) (ht : 2 / 3 ≤ Frame.t x) :
    ‖ψ x - (cOfReal (MovingLoop.arc (point x) - (d).period * Frame.z x) +
      (1 - Frame.t x) • cOfReal (lab b s x.2))‖ ≤ scalePowerNorm (-0.84) * shear b s x := by
  have hl : MovingLoop.len (Frame.t x) = (d).period := by
    rw [Choir.Law.period]
    exact intervalIntegral_congr (fun _ _ => (pause ht).g _)
  have mem := setZ_mem (setT_mem hx epoch_mem)
  refine two_leg_winding (phase_clear hz).period hx
    (MovingLoop.regular_arc.after ((RegularOn.const (Frame.t x)).prod .id))
    (ρ := fun _ => 1) (K := fun ξ => z.k (setZ (setT x Seam.epoch) ξ))
    (M := scalePowerNorm (-0.84)) (B := scalePowerNorm (-0.84) * max 1 ‖lab b s x.2‖)
    ?_ (MovingLoop.arc_zero _) _ (Real.exp_pos _).le ?_
    (fun ξ => dz_gate hz (mem ξ) hg)
    (fun ξ => k_quiet hz (mem ξ) epoch_ge)
    ?_ (phase_mark (mem 0) rfl rfl) ?_ ?_
  · rw [← hl]
    exact MovingLoop.arc_add_one _
  · intro ξ
    rw [MovingLoop.regular_arc.atPoint.dirDerivWithin_right,
      MovingLoop.dirDerivWithin_arc, (pause ht).g, mul_one]
  · intro t hw
    exact tv hz (setT_mem hx (hours.ordConnected.uIcc_subset epoch_mem hx.1.1.1 hw)) hg
      ((le_min epoch_ge ht).trans hw.1)
  · exact le_mul_of_one_le_right (Real.exp_pos _).le (le_max_left ..)
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (shear_mul hx) (Real.exp_pos _).le

/-!
## Positive tilt in quiet, approximate monotonicity along geodesics
-/

variable [MalletLaw]
omit hz

abbrev slope (b : Block) (s : Strip) (q : 𝓡) := dirDerivWithin univ 1 (lab b s) q

omit [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
  [Choir] [Choir.Law] [ChargingGeometry.Ray] [Mallet] [MalletLaw] in
theorem slope_pos {b s q} (hg : gate b s q ≠ 0) :
    0 ≤ slope b s q ∧ ‖slope b s q‖ = ‖lab b s q‖ := by
  rw [slope, dirDerivWithin_univ]
  exact SkylineLaw.gate_rise hg

omit [FarApart] [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
  [Choir.Law] [ChargingGeometry.Ray] [Mallet] [MalletLaw] in
private theorem margin {b s q q'} (hg : gate b s q ≠ 0)
    (hd : ‖q' - q‖ < (dial b s).qRate⁻¹) :
    gate b s q' ≠ 0 ∧ ‖lab b s q'‖ = ‖lab b s q‖ := by
  have h := hd.trans_le (inv_le_one_of_one_le₀ (dial b s).one_le_qRate)
  have hg' := ((SkylineLaw.gate_mask b s).zero_iff h).not.mpr hg
  exact ⟨hg', SkylineLaw.lab_norm_eq _ _ (SkylineLaw.gate_dom hg') (SkylineLaw.gate_dom hg) h⟩

omit [FarApart] [MovingLoop.Wind] [MovingLoop.Room] [Layout] [ChargingGeometry.Selected]
  [SkylineLaw] [ChargingGeometry.Ray] [Mallet] [MalletLaw] in
theorem q_cost (b s) : (dial b s).qRate ≤ scalePowerNorm 0.001 :=
  (pitch b s).qRate_le.trans (by trop [])

include hz

omit [MalletLaw] in
/-- The quiet phase lag estimate in jets, and what this says for the tilt. -/
theorem quiet_jet (hx : x ∈ plain.dom) (hg : gate b s x.2 ≠ 0)
    (ht : 2 / 3 ≤ Frame.t x) :
    JetBound {u | ‖u‖ ≤ (dial b s).qRate⁻¹}
      (fun q => (dial b s).phase ψ (x.1, q) -
        (MovingLoop.arc (point x) + lab b s q * (1 - Frame.t x))) x.2
          (scalePowerNorm (-0.8) * shear b s x) ∧
    ‖dqP ψ x - cOfReal ((1 - Frame.t x) * slope b s x.2)‖ ≤
      scalePowerNorm (-0.83) * shear b s x := by
  let r := MovingLoop.arc (point x) - (d).period * Frame.z x
  let f : Plain := ψ - (TrigonometricField.const (cOfReal r) + (1 - Frame.t x) • speed b s)
  have o := (d).one_le_qRate
  have cf : Clear slow (d).qRate f :=
    (phase_clear hz).sub ((Clear.const o r).add (((lab_pickable b s).clear o).smul _))
  have e {q} (hq : q ∈ qBand.dom) : f (x.1, q) =
      ψ (x.1, q) - (cOfReal r + (1 - Frame.t x) • cOfReal (lab b s q)) := by
    unfold f
    rw [TrigonometricField.sub_apply, TrigonometricField.add_apply,
      TrigonometricField.smul_apply, TrigonometricField.const_apply,
      speed_apply b s (x := (x.1, q)) ⟨hx.1, hq⟩]
  have j : TrigonometricField.RateAt (0, 1) (d).qRate f x (scalePowerNorm (-0.84) * shear b s x) := by
    apply cf.q_bound o hx
    intro q hq hd
    obtain ⟨hg', eq⟩ := margin hg hd
    rw [e hq, show shear b s x = shear b s (x.1, q) by rw [shear, shear, ← eq]; rfl]
    exact phase_quiet hz (x := (x.1, q)) ⟨hx.1, hq⟩ hg' ht
  have p : 1 ≤ shear b s x := le_max_left ..
  constructor
  · have J := ((TrigonometricField.rateAt_right_iff_cjet (zero_lt_one.trans_le o) hx).mp j).cre
    refine (J.mono (by trop [p])).congr ?_
    filter_upwards [qBand.isOpen_dom.mem_nhds hx.2] with q hq
    rw [e hq]; exact drift_real
  have h := j 1
  rw [TrigonometricField.pdn_one, pow_one] at h
  simp only [f, map_sub, map_add, TrigonometricField.pd_const, zero_add,
    ContinuousLinearMap.map_smul_of_tower,
      TrigonometricField.sub_apply, TrigonometricField.smul_apply] at h
  rw [speed, (lab_pickable b s).dq hx, Algebra.smul_def] at h
  rw [map_mul, slope, dirDerivWithin_univ, fderiv_apply_one_eq_deriv]
  exact h.trans (by trop [q_cost b s, p])

omit [MalletLaw] in
theorem tilt_quiet (hx : x ∈ plain.dom) (hg : gate b s x.2 ≠ 0)
    (ht : 2 / 3 ≤ Frame.t x) : max 1 ‖dqP ψ x‖ = shear b s x := by
  have e := (quiet_jet hz hx hg ht).2
  have i : max 1 ‖cOfReal ((1 - Frame.t x) * slope b s x.2)‖ = shear b s x := by
    rw [cOfReal_apply, norm_algebraMap', norm_mul, (slope_pos hg).2, mul_comm, shear]
  trop [e, i]

open ChargingGeometry Ray

omit [MovingLoop.Wind] [MovingLoop.Room] [Choir.Law] in
theorem val_err (hx : x ∈ plain.dom) (hg : gate b s x.2 ≠ 0) :
    ‖(v - Mallet.pp b s : Plain) x‖ ≤ scalePowerNorm (-0.84) * ‖lab b s x.2‖ := by
  have hd := day_open hg
  have safe := SkylineLaw.gate_safe hg
  have beam := Ray.beam (p := point x) safe (hours_band.subset hx.1.1.1)
  rw [TrigonometricField.sub_apply, MalletLaw.pp_eq hx hd]
  refine (hz.vel_close hx (.inl hd)).trans (mul_le_mul_of_nonneg_left
    (max_le safe.norm_lower.le ?_) (Real.exp_pos _).le)
  rw [beam.norm_P]
  exact mul_le_of_le_one_right (norm_nonneg _) beam.J_le

omit hz [MovingLoop.Wind] [MovingLoop.Room] [SkylineLaw] [Choir.Law] in
theorem pp_clear (b s slow) : Clear slow (dial b s).qRate (Mallet.pp b s) :=
  ((show Clear slow 1 _ from by
    cases slow
    · exact (MalletLaw.pp_clear _ _).relax
    · exact MalletLaw.pp_clear _ _)).mono le_rfl (dial b s).one_le_qRate

omit [MalletLaw] in
theorem stride_gate (hx : x ∈ plain.dom) (hg : gate b s x.2 ≠ 0) :
    stride ψ x + (d).period • (invG : Plain) x = z.k x :=
  (winding_dz_iff hx).mp (dz_gate hz hx hg)

omit hz [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]
  [Choir] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
private theorem dq_gate {f g : Plain} (hx : x ∈ plain.dom) (hg : gate b s x.2 ≠ 0)
    (e : ∀ x ∈ plain.dom, gate b s x.2 ≠ 0 → f x = g x) : dqP f x = dqP g x := by
  apply TrigonometricField.pd_congr hx hx
  filter_upwards [plain.isOpen.eventually_mem hx, continuous_snd.continuousAt.eventually
    ((SkylineLaw.gate_mask b s).reg.atPoint.diff.continuousAt.eventually_ne hg)] using e

omit [Choir.Law] [MalletLaw] in
private theorem dt_dq (hx : x ∈ plain.dom) (hg : gate b s x.2 ≠ 0) :
    TrigonometricField.dt (dqP ψ) x = dqP (-(v * z.k)) x := by
  rw [TrigonometricField.dt, dqP, TrigonometricField.pd_comm]
  exact dq_gate hx hg fun _ hy h => dt_gate hz hy h

omit [MalletLaw] in
private theorem stride_dq (hx : x ∈ plain.dom) (hg : gate b s x.2 ≠ 0) :
    stride (dqP ψ) x = dqP z.k x := by
  have e := dq_gate (f := stride ψ + (d).period • invG) (g := z.k) hx hg
    (fun _ hy h => stride_gate hz hy h)
  rwa [map_add, dqP_stride, ContinuousLinearMap.map_smul_of_tower, dqP_invG, smul_zero,
    add_zero] at e

/-- Along a safe geodesic, the derivative of the tilt is negative
up to a small error. -/
theorem along_tilt (hx : x ∈ plain.dom) (hg : gate b s x.2 ≠ 0) :
    ∃ B : 𝓡, 0 ≤ B ∧ ‖B‖ ≤ ‖lab b s x.2‖ ∧
      ‖TrigonometricField.dt (dqP ψ) x + (Ray.P (lab b s x.2) (point x) : 𝓒) * stride (dqP ψ) x + B‖ ≤
      scalePowerNorm (-0.8) * ‖lab b s x.2‖ := by
  let B := slope b s x.2 * Ray.J (lab b s x.2) (point x) * cre (z.k x)
  have safe := SkylineLaw.gate_safe hg
  have beam := Ray.beam (p := point x) safe (hours_band.subset hx.1.1.1)
  refine ⟨B, mul_nonneg (mul_nonneg (slope_pos hg).1 beam.J_pos.le)
    (hz.k_pos hx).le, ?_, ?_⟩
  · unfold B
    rw [norm_mul, norm_mul, (slope_pos hg).2]
    exact (mul_le_of_le_one_right (by positivity) ((norm_cre_le _).trans (k_le hz _))).trans
      (mul_le_of_le_one_right (norm_nonneg _) beam.J_le)
  have hd := day_open hg
  have b_eq : (B : 𝓒) = dqP (Mallet.pp b s) x * z.k x := by
    unfold B
    rw [← cOfReal_apply, map_mul, hz.k_clear.ofReal, MalletLaw.pp_slope hx hd, slope]
  rw [dt_dq hz hx hg, stride_dq hz hx hg, ← MalletLaw.pp_eq hx hd, b_eq]
  have dq : ‖dqP ((v - Mallet.pp b s) * z.k) x‖ ≤
      (scalePowerNorm (-0.84) * ‖lab b s x.2‖) * (d).qRate := by
    apply (((vel_clear hz).sub (pp_clear _ _ _)).mul hz.k_clear).dqP_bound (d).one_le_qRate hx
    intro q hq hn
    obtain ⟨hg', e⟩ := margin hg hn
    rw [← e, TrigonometricField.mul_apply]
    exact um_mul_right (val_err hz (x := (x.1, q)) ⟨hx.1, hq⟩ hg') (k_le hz _)
  have mul_eq : dqP (Mallet.pp b s * z.k) x =
      dqP (Mallet.pp b s) x * z.k x + Mallet.pp b s x * dqP z.k x := by
    rw [dqP, TrigonometricField.pd_mul]; rfl
  rw [add_right_comm, add_assoc, ← mul_eq, ← TrigonometricField.add_apply, ← map_add,
    add_comm, ← sub_eq_add_neg, ← neg_sub, ← sub_mul, map_neg, TrigonometricField.neg_apply, norm_neg]
  exact dq.trans (by trop [q_cost b s])

/-!
## Nonstationary tilt through charging
-/

omit hz

section Compare
private abbrev t : 𝓡 := 2 / 3

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Layout] [Selected]
  [Skyline] [SkylineLaw] [Choir] [Choir.Law] [Ray] [Mallet] [MalletLaw] in
private theorem mem_t : t ∈ hours.dom := hours_band.core ⟨le_refl _, by norm_num [t]⟩

private def along (V : 𝓡) (u : SkinPt → 𝓡) (p : SkinPt) :=
  dirDerivWithin univ (1, 0) u p + Ray.P V p / MovingLoop.g p * dirDerivWithin univ (0, 1) u p

omit [MovingLoop.Wind] [MovingLoop.Room] [Layout] [Skyline]
  [SkylineLaw] [Choir] [Choir.Law] [Mallet] [MalletLaw] in
private theorem barrier {V} (hv : grid.Safe V) {u : SkinPt → 𝓡}
    (hu : RegularOn u skin.dom) (a b : 𝓡)
    (h : ∀ p ∈ skin.dom, along V u p ≤ a) (hb : ∀ z, b ≤ u (t, z))
    {p} (hp : p ∈ skin.dom) (ht : p.1 ≤ t) :
    b - a * (t - p.1) ≤ u p := by
  let f : SkinPt → 𝓡 := fun q => a * (t - q.1)
  have hf : RegularOn f skin.dom := (RegularOn.const _).mul ((RegularOn.const _).sub RegularOn.id.fst)
  apply sub_le_iff_le_add.mpr
  refine Ray.compare hv hours_band (hu.add hf) mem_t ?_ (by simpa [f]) p hp ht
  intro q hq _
  have g := skin.isOpen.mem_nhds hq
  simp only [(hu.regAt g).cdr.dirDerivWithin_add (hf.regAt g).cdr]
  have df w : dirDerivWithin univ w f q = -(a * w.1) := by
    simpa using ((HasRegularDerivAlongAt.const a).mul
      ((HasRegularDerivAlongAt.const t).sub
        ((HasRegularDerivAlongAt.id (x := q) («v» := w)).fst))).eqn
  specialize h q hq
  unfold along at h
  rw [df, df]
  simp only [mul_one, mul_zero, neg_zero, add_zero]
  rw [add_right_comm, ← sub_eq_add_neg]
  exact sub_nonpos.mpr h

omit [MovingLoop.Wind] [MovingLoop.Room] [Layout] [Skyline]
  [SkylineLaw] [Choir] [Choir.Law] [Mallet] [MalletLaw] in
private theorem propagate {V R} (hv : grid.Safe V)
    {u : SkinPt → 𝓡} (hu : RegularOn u skin.dom)
    (hr : 0 ≤ R) (e : ‖R‖ = ‖V‖)
    (h : ∀ p ∈ skin.dom, ∃ B, 0 ≤ B ∧ ‖B‖ ≤ ‖V‖ ∧
      ‖along V u p + B‖ ≤ scalePowerNorm (-0.8) * ‖V‖)
    (ht : ∀ z, ‖u (t, z) - R‖ < ‖V‖)
    {p} (hp : p ∈ skin.dom) (htp : p.1 ≤ t) :
    ‖u p‖ = ‖V‖ := by
  obtain ⟨a, ha, he⟩ := exists_col_nonneg (A := scalePowerNorm (-0.4) * ‖V‖)
    (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  have dist := hours_dist mem_t hp.1
  have low : R / 4 ≤ u p := calc
    _ ≤ R / 2 - a * (t - p.1) := by
      apply le_sub_comm.mpr
      rw [show R / 2 - R / 4 = R / 4 by ring]
      exact (col_lt (by positivity) (by trop [he, dist, e, hv.norm_lower])).le
    _ ≤ u p := by
      apply barrier hv hu a (R / 2) _ _ hp htp
      · intro q hq
        obtain ⟨B, hb, _, hn⟩ := h q hq
        exact (le_add_of_nonneg_right hb).trans
          (col_lt ha (hn.trans_lt (by trop [he, hv.norm_lower]))).le
      · intro z
        rw [show R / 2 = R - R / 2 by ring, sub_le_comm]
        exact (col_lt (by positivity) (by rw [norm_sub_rev]; trop [e, ht z])).le
  have upos := (by positivity : 0 ≤ R / 4).trans low
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun C hc => ?_
    obtain ⟨c, cp, ce⟩ := exists_col_nonneg ((norm_nonneg _).trans hc.le)
    have high : -c - c * (t - p.1) ≤ -u p := by
      apply barrier hv hu.neg c (-c) _ _ hp htp
      · intro q hq
        obtain ⟨B, _, hb, hn⟩ := h q hq
        have g := (hu.regAt (skin.isOpen.mem_nhds hq)).cdr
        have eq : along V (fun p => -u p) q = B - (along V u q + B) := by
          rw [along, along, g.dirDerivWithin_neg, g.dirDerivWithin_neg, mul_neg]
          abel
        rw [eq]
        exact (col_lt cp (by trop [hc, ce, hb, hn])).le
      · intro z
        exact neg_le_neg (col_lt cp (by trop [e, ht z, hc, ce])).le
    rw [← neg_le_neg_iff, neg_neg] at high
    exact (norm_mono upos high).trans (by trop [ce, dist])
  · exact le_trans (by trop [e]) (norm_mono (by positivity) low)

end Compare

omit [Layout] [Skyline] [SkylineLaw] [Choir] [Choir.Law] [Mallet] [MalletLaw] in
private theorem along_crop (m : Fiber) (f : Plain) (V) {p} (hp : p ∈ skin.dom) :
    along V (fun p => cre (m.crop f p)) p =
      cre (TrigonometricField.dt f (m.atP p) + Ray.P V p * stride f (m.atP p)) := by
  rw [← m.crop_apply _ hp, ← m.crop_apply _ hp, m.crop_dt, m.crop_stride,
    stride_apply, TrigonometricField.mul_apply, invG_apply hp, ← mul_assoc, cOfReal_apply, ← map_mul,
    ← Algebra.smul_def, map_add, map_smul, smul_eq_mul, along, div_eq_mul_inv]
  have eq (u) : dirDerivWithin univ u (fun p => cre (m.crop f p)) p =
    cre (TrigonometricField.pd u (m.crop f) p) := by
    rw [TrigonometricField.pd_apply _ _ hp]
    exact ((m.crop f).reg.regAt (skin.isOpen.mem_nhds hp)).cdr.dirDerivWithin_clm cre u
  rw [eq, eq]
  rfl

include hz

theorem tilt_full (hx : x ∈ plain.dom) (hg : gate b s x.2 ≠ 0) :
    max 1 ‖dqP ψ x‖ = shear b s x := by
  by_cases ht : 2 / 3 ≤ Frame.t x
  · exact tilt_quiet hz hx hg ht
  replace ht := (not_le.mp ht).le
  let f := dqP ψ
  let V := lab b s x.2
  let m := Fiber.here hx
  let R := (1 - t) * slope b s x.2
  have safe := SkylineLaw.gate_safe hg
  have e : ‖1 - t‖ = 1 := by rw [show 1 - t = 1 / 3 by norm_num [t]]; trop []
  have norm : ‖cre (m.crop f (point x))‖ = ‖V‖ := by
    refine propagate safe ((m.crop f).reg.cre) (R := R)
      (mul_nonneg (by norm_num [t]) (slope_pos hg).1) ?_ ?_ ?_ hx.1.1 ht
    · unfold R
      rw [norm_mul, e, one_mul, (slope_pos hg).2]
    · intro p hp
      obtain ⟨B, H, K, L⟩ := along_tilt hz (m.mem hp) hg
      refine ⟨B, H, K, ?_⟩
      rw [along_crop _ _ _ hp, ← cre_ofReal B, ← map_add]
      exact (norm_cre_le _).trans L
    · intro ξ
      have hp : (t, ξ) ∈ skin.dom := ⟨mem_t, trivial⟩
      rw [m.crop_apply _ hp, ← cre_ofReal R, ← map_sub]
      refine lt_of_le_of_lt ((norm_cre_le _).trans (quiet_jet hz (m.mem hp) hg (le_refl _)).2) ?_
      change scalePowerNorm (-0.83) * max 1 (‖lab b s x.2‖ * ‖1 - t‖) < _
      trop [e, safe.norm_lower]
  rw [m.crop_apply _ (p := point x) hx.1.1, ← norm_algebraMap' 𝓒, ← cOfReal_apply] at norm
  change ‖cOfReal (cre (dqP ψ x))‖ = _ at norm
  rw [((phase_clear hz).dqP (d).one_le_qRate).ofReal] at norm
  have n : ‖1 - Frame.t x‖ = 1 :=
    le_antisymm (norm_one_sub_le hx.1.1.1) (e ▸ norm_mono (by norm_num [t]) (sub_le_sub_left ht _))
  rw [norm, shear, n, mul_one]

theorem phase_sync : Sync b s ψ v z.k where
  clear := (phase_clear hz).relax
  bound hx _ := phase_le hz hx
  norm := TrigonometricField.norm_le fun x hx =>
    (phase_le hz hx).trans (by
      unfold shear
      trop [SkylineLaw.lab_norm_le b s hx.2, norm_one_sub_le (t := Frame.t x) hx.1.1.1])
  dq := tilt_full hz
  dt := dt_gate hz
  slope := stride_gate hz
  mark {y q} hy hg := by
    let x := pt Seam.epoch 0 y q
    have hx : x ∈ plain.dom := ⟨⟨⟨epoch_mem, trivial⟩, hy⟩, SkylineLaw.gate_dom hg⟩
    change (d).period * 0 + cre (ψ x) = _
    rw [mul_zero, zero_add, phase_mark hx rfl rfl, cOfReal_apply, cre_ofReal]
  quiet hx hg ht := (quiet_jet hz hx hg ht).1

end HarmonicTransfer.LayerCharging.Bright

end

end OAI.MathematicalPhysics.NavierStokes
