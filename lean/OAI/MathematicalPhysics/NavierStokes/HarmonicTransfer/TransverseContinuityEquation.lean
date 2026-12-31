module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Edge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.ChargingGeometryRay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SkylineLaw
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Room
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Arclength
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Mallet.Floor
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family

/-!
# Transverse wind and the continuity equation

As in the clear-strand argument A4, after prescribing width
by momentum slope we may just use the necessary transverse
velocity for momentum conservation. This also satisfies continuity.

This file concludes the blank-solver construction
(`Mallet`, `MalletLaw`).
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open scoped StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-! ## Inversion with relative bounds -/

noncomputable section
namespace HarmonicTransfer
open Analysis.AsymptoticField
open scoped FastPack
variable [Scale]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X}

theorem TrigonometricField.disc_inverse_rel {f : 𝓡 → TrigonometricField b}
    (hf : Disc f) (u : IsUnit (f 0))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (g : X → 𝓒)
    (close : ∀ z, ‖z‖ < 1 → ∀ x ∈ b.dom, ‖f z x - g x‖ ≤ r * ‖f z x‖) :
    Disc (fun z => Ring.inverse (f z)) := by
  let c := Ring.inverse (f 0)
  have n (z) (hz : ‖z‖ < 1) : ‖f z * c - 1‖ < 1 := by
    rw [← Ring.mul_inverse_cancel _ u, ← sub_mul]
    refine lt_of_le_of_lt ?_ hr
    refine norm_le fun x hx => ?_
    rw [mul_apply, sub_apply, inverse_apply u]
    rw [← sub_sub_sub_cancel_right (f z x) (f 0 x) (g x)]
    trop [close z hz x hx, close 0 (by simp) x hx, hr0, hr, norm_pos_iff.mpr (ne_zero_apply u x)]
  refine (((hf.mul (Disc.const c)).inverse n).mul (Disc.const c)).congr ?_
  intro z _
  have hc : IsUnit c := isUnit_iff_exists_inv.mpr ⟨_, Ring.inverse_mul_cancel _ u⟩
  rw [Ring.inverse_mul (Or.inr hc), mul_right_comm _ _ c, Ring.inverse_mul_cancel _ hc, one_mul]

end

namespace LayerCharging

variable [Params] [FarApart] [MovingLoop] [Skyline] [Mallet]

theorem Blank.Disc.wind
    {z : 𝓡 → Blank} {h : 𝓡 → Co Plain} {slow r b i}
    (dz : Blank.Disc z) (dh : AnalyticDisc.Disc h)
    (w : ∀ x, ‖x‖ < 1 → Blank.Verified slow r b i (h x) (z x)) :
    AnalyticDisc.Disc (fun x => (z x).wind (h x)) := by
  have df : AnalyticDisc.Disc (fun x => (h x).flux (z x).ub) :=
    (((Disc.const _).smul
      (((Disc.const _).add dh.fst).mul (dz.ub.pow 2))).add
      (dh.snd.fst.mul dz.ub)).add dh.snd.snd
  have ds : AnalyticDisc.Disc (fun x => (z x).residual (h x)) :=
    (dz.ub.map (PiT.restrictScalars 𝓡)).add (df.map (stride.restrictScalars 𝓡))
  exact ((Disc.const _).smul ds).neg.mul (TrigonometricField.disc_inverse_rel dz.low
    (w 0 (by simp)).low_unit (by trop []) (by trop []) (Mallet.nominal b i)
    (fun x hx _ => (w x hx).low_rel))

end LayerCharging

namespace LayerCharging.Mallet
open Skyline ChargingGeometry

/-! ## Helpers -/

theorem unfold_near {U z : 𝓒} {w : 𝓡} (e : z = w) {cost : ℝ → ℝ}
    (h : ‖U - z‖ ≤ tight * cost ‖z‖) :
    ‖U - w‖ ≤ tight * cost ‖w‖ := by
  subst z
  rwa [norm_algebraMap'] at h

theorem cast_mix {a : 𝓡} {u v w : 𝓒}
    (hu : a ≠ 0 → u = w) (hv : a ≠ 1 → v = w) : mix (a : 𝓒) u v = w :=
  mix_target
    (fun h => hu fun z => h ((congrArg _ z).trans (map_zero _)))
    (fun h => hv fun z => h ((congrArg _ z).trans (map_one _)))

variable [Params] [FarApart]

theorem crop_ext (m m' : Fiber) (f f' : Plain)
    (h : ∀ y ∈ skin.dom, f (m.atP y) = f' (m'.atP y)) :
    m.crop f = m'.crop f' :=
  TrigonometricField.ext fun y hy => by rw [m.crop_apply _ hy, m'.crop_apply _ hy, h y hy]

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] {x : PlainPt}

theorem dq_lhs (u h : Plain) :
    dqP (lhs u h) = lhs (dqP u) (dqP h) := by
  have dm : dqP strainP = 0 := by
    rw [strainP, ← fromSkin_strain]
    exact dqP_castSkin _
  have dt : dqP (dtP u) = dtP (dqP u) := TrigonometricField.pd_comm ..
  simp only [lhs_def, densityTime, map_add, dt, Inp.dq_mul, dm, zero_mul, zero_add]
  rw [dqP_stride]

theorem lhs_congr (u : Plain) (hx : x ∈ plain.dom) {H H' : Plain}
    (h : ∀ y ∈ plain.dom, y.2 = x.2 → H y = H' y) :
    lhs u H x = lhs u H' x := by
  let m := Fiber.here hx
  have e : m.crop H = m.crop H' :=
    crop_ext _ _ _ _ (fun _ hy => h _ (m.mem hy) rfl)
  rw [lhs_def, lhs_def, TrigonometricField.add_apply, TrigonometricField.add_apply]
  congr 1
  calc
    strideP H x = m.crop (strideP H) (point x) := (m.crop_apply _ hx.1.1).symm
    _ = m.crop (strideP H') (point x) := by rw [m.crop_stride, m.crop_stride, e]
    _ = _ := m.crop_apply _ hx.1.1

/-! ## Wind -/

-- Full context for the solves.
variable [Selected] [Ray]
variable [Layout] [Skyline] [SkylineLaw] [ReadySlot]

namespace Inp
variable {p : Inp} {slow : Bool} {r : ℝ}

abbrev blank (p : Inp) : Blank := ⟨p.u, p.k, p.low⟩
abbrev Audit (p : Inp) := Blank.Audit p.s.b p.s.i p.h p.blank
abbrev resid (p : Inp) := lhs p.u (p.h.flux p.u)
abbrev wind (p : Inp) := p.blank.wind p.h
abbrev Lit (p : Inp) (x : PlainPt) :=
  d p.s x.2 ≠ 0 ∨ e p.s x.2 ≠ 0 ∨ 2 / 3 ≤ Frame.t x

omit [MovingLoop.Wind] [MovingLoop.Room] [SkylineLaw] [ReadySlot] in
theorem Audit.light (a : p.Audit) : p.LightAll := fun _ => a.tiny

omit [ReadySlot] in
theorem Good.vacuum (g : p.Good slow r) (a : p.Audit) (hx : x ∈ plain.dom)
    (h : Skyline.thread p.s.b p.s.i x.2 = 0) :
    dqP p.u x = 0 := by
  have ne := ne_of_eq_of_ne h zero_ne_one
  exact g.flat (Fiber.here hx)
    (ne_of_eq_of_ne (SkylineLaw.thread_night hx.2 ne) one_ne_zero)
    (SkylineLaw.thread_gamma hx.2 ne)
    (fun _ hy => a.flux ((Fiber.here hx).mem hy) (.inr h))
    (point x) hx.1.1

omit [MovingLoop.Wind] [MovingLoop.Room] [SkylineLaw] [ReadySlot] in
theorem wind_def (p : Inp) :
    p.wind = -(σ • p.resid) * Ring.inverse p.low := rfl

theorem flux_clear (g : p.Good slow r) : Clear slow r (p.h.flux p.u) :=
  u_build.flux.ok g Clear.zero

namespace Good

variable (g : p.Good slow r)
include g

theorem residual_clear : Clear slow r p.resid :=
  (((u_build.clear g).dt g.rate_one).add ((Clear.strain g.rate_one).mul (u_build.clear g))).add
    ((flux_clear g).stride g.rate_one)

theorem residual_bound : ‖p.resid‖ ≤ scalePowerNorm 4 := by
  have m : ‖strainP‖ ≤ 1 :=
    TrigonometricField.norm_le fun x hx => by
      rw [strain_apply hx, norm_algebraMap']
      exact (MovingLoop.jet_m _).norm
  have t : ‖dtP p.u‖ ≤ scalePowerNorm 4 := TrigonometricField.norm_le fun x hx => by
    refine ((u_build.clear g).toSilk.dt_bound hx
      (fun _ _ _ => (p.u.norm_apply_le _).trans g.u_global)).trans ?_
    have ht : Frame.t x ∈ hours.dom := hx.1.1.1
    trop [tempo_pos (slow := slow) ht, tempo_le (slow := slow) ht]
  have f : ‖strideP (p.h.flux p.u)‖ ≤ scalePowerNorm 4 := by
    refine (flux_clear g).norm_stride.trans ?_
    rw [Co.flux]
    trop [g.unit, g.u_global, g.bn, g.inorm]
  rw [resid, lhs_def, densityTime]
  trop [m, g.u_global, t, f]

theorem residual_zero (hx : x ∈ plain.dom) (l : p.Lit x) : p.resid x = 0 := by
  rcases l with h | h | h
  · exact g.live hx (.inl h)
  · exact g.still (InNight.lab hx h)
  · exact g.live hx (.inr h)

theorem wind_zero (hx : x ∈ plain.dom) (l : p.Lit x) : p.wind x = 0 := by
  rw [wind_def, TrigonometricField.mul_apply, TrigonometricField.neg_apply,
    TrigonometricField.smul_apply, g.residual_zero hx l, smul_zero,
    neg_zero, zero_mul]

variable (a : p.Audit)
include a

theorem low_unit : IsUnit p.low :=
  TrigonometricField.isUnit_of_jet (Real.exp_pos _) (fun _ => g.low_lower a.light) fun _ hx =>
    (g.low_jet a.light hx).mono_set (plain_cap_sub hx g.rate_one g.rate_le)

theorem wind_clear : Clear slow r p.wind :=
  (g.residual_clear.smul σ).neg.mul (g.low_clear.inverse_rel g.rate_one
    (g.low_unit a) (fun _ => g.low_jet a.light))

theorem wind_bound : ‖p.wind‖ ≤ scalePowerNorm 20 := by
  rw [wind_def, σ]
  trop [TrigonometricField.norm_inverse_le (g.low_unit a)
    (Real.exp_pos _) (fun _ => g.low_lower a.light),
    g.residual_bound]

theorem wind_low : p.wind * p.low = -(σ • p.resid) := by
  rw [wind_def, mul_assoc, Ring.inverse_mul_cancel _ (g.low_unit a), mul_one]

theorem momentum : p.resid + p.wind * dqP p.u = 0 := by
  ext x hx
  rw [TrigonometricField.add_apply, TrigonometricField.mul_apply, TrigonometricField.zero_apply]
  by_cases l : p.Lit x
  · rw [g.residual_zero hx l, g.wind_zero hx l, zero_mul, add_zero]
  unfold Lit at l
  push Not at l
  have h := DFunLike.congr_fun (g.wind_low a) x
  rw [TrigonometricField.mul_apply, TrigonometricField.neg_apply,
    TrigonometricField.smul_apply _ p.resid, p.low_gap hx l.1 l.2.1,
    mul_smul_comm, ← smul_neg] at h
  have s : σ ≠ 0 := (cpowN_pos _).ne'
  rw [smul_right_injective _ s h, add_neg_cancel]

end Good

/-!
## Horizontal evolution

Continuity requires the horizontal continuity operator `cont` on
floor density equals the transverse derivative of residual.
Check before mixing:

* On day and night regions, the respective densities have
  zero horizontal contribution; residual vanishes locally.
* On corridors, applying to transverse slope is differentiating
  the residual, thanks to the audit identity.
-/

def cont (p : Inp) (u : Plain) := lhs u (p.vel * u)

omit [MovingLoop.Wind] [MovingLoop.Room] [SkylineLaw] [ReadySlot] in
theorem cont_smul (p : Inp) (c : 𝓡) (u) :
    p.cont (c • u) = c • p.cont u := by
  rw [cont, mul_smul_comm, lhs_smul]
  rfl

omit [MovingLoop.Wind] [MovingLoop.Room] [SkylineLaw] [ReadySlot] in
theorem cont_mix (p : Inp) (f) (u v) :
    p.cont (mix (pick f) u v) = mix (pick f) (p.cont u) (p.cont v) := by
  rw [cont, mix, sub_mul, one_mul, mul_add, mul_sub, mul_left_comm p.vel (pick f),
    mul_left_comm p.vel (pick f), lhs_add, lhs_sub, lhs_pick, lhs_pick]
  rw [mix, sub_mul, one_mul]
  rfl

omit [SkylineLaw] [ReadySlot] in
theorem cont_slope (a : p.Audit) (hx : x ∈ plain.dom) (l : lane p.s x.2) :
    p.cont (dqP p.u) x = dqP p.resid x := by
  rw [cont, resid, dq_lhs]
  exact lhs_congr _ hx (fun _ hy h => (a.flux hy (.inl (h.symm ▸ l))).symm)

omit [MovingLoop.Wind] [MovingLoop.Room] [ReadySlot] in
theorem night_velocity (hx : x ∈ plain.dom) (h : p.InNight x.2) :
    p.vel x = p.slowV x := by
  change (1 + p.h.a x) * p.u x + _ = (1 + p.h.a x) * p.tiny x + _
  rw [h.one hx]

namespace Good

variable (g : p.Good slow r)
include g

theorem dq_zero {f} (hf : SkyMask f)
    (hl : ∀ {x : PlainPt}, f x.2 ≠ 0 → p.Lit x)
    (hx : x ∈ plain.dom) (hn : f x.2 ≠ 0) :
    dqP p.resid x = 0 := by
  apply TrigonometricField.pd_germ_zero hx
  exact (near_mask hf hx hn).mono (fun _ hy => g.residual_zero hy.1 (hl hy.2))

theorem cont_day (hx : x ∈ plain.dom) (h : d p.s x.2 ≠ 0) :
    p.cont p.pad x = dqP p.resid x := by
  rw [pad, cont_smul, cont, TrigonometricField.smul_apply, g.k_live hx (.inl h), smul_zero,
    g.dq_zero (dayMask p.s) (fun n => .inl n) hx h]

theorem cont_night (hx : x ∈ plain.dom) (h : e p.s x.2 ≠ 0) :
    p.cont p.slowK x = dqP p.resid x := by
  rw [g.dq_zero (nightMask p.s) (fun n => .inr (.inl n)) hx h]
  exact (lhs_congr _ hx (by
    intro y hy k
    rw [TrigonometricField.mul_apply, TrigonometricField.mul_apply,
      night_velocity hy (k.symm ▸ h)])).trans
      (DFunLike.congr_fun g.slowK_lhs x)

theorem continuity (a : p.Audit) :
    lhs p.low (p.vel * p.low) + dqP (p.wind * p.low) = 0 := by
  have eqn : p.cont p.floor = dqP p.resid := by
    ext x hx
    rw [Inp.floor, cont_mix, cont_mix, mix_pick (dayMask _) hx, mix_pick (nightMask _) hx]
    exact cast_mix (g.cont_day hx) fun d' =>
      cast_mix (g.cont_night hx) fun e' => cont_slope a hx ⟨d', e'⟩
  change p.cont p.low + _ = 0
  rw [g.wind_low a, map_neg, dq_smul, low, cont_smul, eqn, add_neg_cancel]

end Good
end Inp

/-! ## Assembling the blank momentum solver -/

abbrev rod (b : Block) (i : Strip) : Reed := ⟨b, i⟩
abbrev task (b : Block) (i : Strip) (c : 𝓡) (h : Co Plain) : Inp :=
  ⟨rod b i, c, h⟩

local instance hammer : Mallet where
  tap b i c h := (task b i c h).blank
  nominal b i := Inp.σ • Inp.nominal (rod b i)
  pp b i := (rod b i).P

variable {p : Inp} {slow : Bool} {r : ℝ}

theorem verified (g : p.Good slow r) (a : p.Audit) :
    Blank.Verified slow r p.s.b p.s.i p.h p.blank where
  low_pos := g.low_pos a.light
  low_lower := g.low_lower a.light
  low_jet := g.low_jet a.light
  low_rel := g.low_rel a.light
  low_unit := g.low_unit a
  slope_lower := g.slope_lower a.light
  vacuum := g.vacuum a
  wind_clear := g.wind_clear a
  wind_bound := g.wind_bound a
  wind_zero := g.wind_zero
  momentum := g.momentum a
  continuity := g.continuity a

theorem result (g : p.Good slow r) :
    Blank.Result slow r p.s.b p.s.i p.c p.h p.blank where
  fed := g
  ub_clear := Inp.u_build.clear g
  k_clear := Inp.k_build.clear g
  low_clear := g.low_clear
  ub_bound hx := (g.u_bound hx).trans (max_le_max le_rfl
    ((p.s.P_le hx).trans_eq (p.s.V_norm hx)))
  ub_dilute hx := (g.u_bound hx).trans (max_le (le_max_left ..) (p.s.P_size hx))
  k_bound := g.k_bound
  k_pos := g.k_pos
  k_lower hx := ((show scalePowerNorm (-4) ≤ scalePowerNorm (-3.2) by trop []).trans
    (p.s.G_lower hx)).trans_eq (g.k_norm hx).symm
  k_dilute hx ht := by simpa only [← g.k_norm hx] using! p.s.G_dilute hx ht
  low_bound := g.low_bound
  residual_zero := g.residual_zero
  ub_close hx l := unfold_near (cost := max 1) (p.s.ray hx (p.s.onRay hx l)).1 (g.u_close hx)
  vel_close hx l := unfold_near (cost := max 1) (p.s.ray hx (p.s.onRay hx l)).1 (g.vel_close hx)
  k_close hx l := unfold_near (cost := id) (p.s.ray hx (p.s.onRay hx l)).2 (g.k_close hx)
  low_day := p.low_day
  k_continuity := g.k_live
  ub_mass ht hy hq l v :=
    (fill_crop ⟨_, _, hy, hq⟩ p.u ht).symm.trans (g.mass ht l v)
  k_mass ht hy hq l :=
    (fill_crop ⟨_, _, hy, hq⟩ p.k ht).symm.trans (g.k_mass ht l)
  ub_night {x} hx hn := by
    change ‖p.u x‖ ≤ _
    rw [Inp.InNight.one hx hn]
    exact (p.tiny.norm_apply_le x).trans g.tiny_bound
  ub_join hx hn d t :=
    (Inp.InNight.one hx hn).trans (g.tiny_join hx d t)
  ub_flat hy hq := g.flat ⟨_, _, hy, hq⟩
  verify := verified g

theorem slope_day (s : Reed) (hx : x ∈ plain.dom) (l : s.Live x) :
    dqP s.P x = cOfReal (dirDerivWithin Set.univ 1 s.v x.2 * Ray.J (s.v x.2) (point x)) := by
  rw [s.slope, TrigonometricField.mul_apply, s.vp.dq hx, (s.ray hx (s.onRay hx l)).2,
    ← deriv_as_dirDerivWithin, map_mul]

theorem hammer_law : MalletLaw where
  result b i {_ _ c h} := result (p := task b i c h)
  disc b i {slow r c h} dc dh g := by
    have s : Sweep slow r (fun z => task b i (c z) (h z)) := ⟨fun _ => rfl, dc, dh, g⟩
    exact ⟨Inp.u_build.disk s, Inp.k_build.disk s, Inp.low_disc s⟩
  congr {_ _ c h _ _ h' b i _ _ b' i' _ _}
      g g' hy hq hy' hq' a v d e w z f y hY := by
    have k : Match (task b i c h) (task b' i' c h') ⟨_, _, hy, hq⟩ ⟨_, _, hy', hq'⟩ :=
      ⟨rfl, crop_ext _ _ _ _ (fun x hx => congrArg Co.a (f x hx)),
        crop_ext _ _ _ _ (fun x hx => congrArg Co.b (f x hx)),
        crop_ext _ _ _ _ (fun x hx => congrArg Co.i (f x hx)),
        v, w, z⟩
    exact ⟨Inp.u_build.point g g' k hY, Inp.k_build.point g g' k hY,
      Inp.low_point g g' k a d e hY⟩
  pp_clear b i := (rod b i).P_clear le_rfl
  pp_eq {b i _} hx h := ((rod b i).ray hx ((rod b i).onRay hx (.inl h))).1
  pp_slope {b i _} hx h := slope_day (rod b i) hx (.inl h)
  wind_disc := Blank.Disc.wind

end LayerCharging.Mallet
end HarmonicTransfer
end

public noncomputable section
namespace HarmonicTransfer.LayerCharging
open Analysis.AsymptoticField

theorem putMallet :
    WStep (FarApart SkylineLaw ChargingGeometry.ReadySlot ChargingGeometry.Ray MovingLoop.Room)
      (Mallet : MalletLaw) := by
  filter_upwards with p
  intros
  exact ⟨Mallet.hammer, Mallet.hammer_law⟩

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
