module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Geometry
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Stride
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Anchoring the film

Paper II (eq:A4.5): solve for the inner graph offset given a trial inner
velocity trace. Also get metric and calibration. As with other fixed
points in this construction, this solve is analytic in the trial data;
we do not truncate.

* Weighted stamps and zero-data inverse of ∂t + m
* Anchoring, including calibration
* Refinement (used *after* coupling): flux estimate via slow bridge.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging.Drive

open Analysis.AsymptoticField Set Filter Topology
open MovingLoop
open scoped FastPack

open scoped Pointwise

/-!
## Costs at each bank

We often use three weights (unit, area scale r², and passage on the
disk/one on the neck). All three are preserved by cheap arclength
differentiation. They are also preserved by the inverse time evolution
for densities, `(∂t + m)y = f`, normalized at the join.
-/

section

inductive Warp
  | level
  | area
  | passage

variable [Scale] [Params] [FarApart] [MovingLoop]

def Warp.w : Warp → SkinPt → ℝ
  | .level, _ => 1
  | .area, p => ‖r p‖ ^ 2
  | .passage, p => weight p

structure Stamp (slow : Bool) (W : Warp) (u : Skin) (M : ℝ) : Prop where
  clean : Clean slow u
  bound : ∀ p ∈ skin.dom, ‖u p‖ ≤ W.w p * M

/-- Zero-data inverse of `∂t + m` at fixed reference label. -/
def spread : Skin →L[𝓒] Skin :=
  (invG : Skin) • (since.comp ((metric : Skin) • ContinuousLinearMap.id 𝓒 Skin))

theorem spread_def (u : Skin) :
    spread u = invG * since (metric * u) := rfl

theorem spread_join (u : Skin) (ξ) : spread u (ChargingGeometry.join, ξ) = 0 := by
  have hx : (ChargingGeometry.join, ξ) ∈ skin.dom := ⟨join_mem, trivial⟩
  rw [spread_def, TrigonometricField.mul_apply, since_apply _ hx,
    show Frame.t (ChargingGeometry.join, ξ) = ChargingGeometry.join from rfl,
    intervalIntegral_same, mul_zero]

theorem z_near (s) {p : SkinPt} (hp : p ∈ skin.dom) {z}
    (hz : ‖z - p.2‖ < ‖g p‖⁻¹) : horizNear s p (p.1, z) :=
  ⟨(horizNear_self (slow := s) hp).1, hz⟩

variable [Wind] [Room]

namespace Warp

variable (W : Warp)

section

omit [FarApart]

theorem pos (p) : 0 < W.w p := by
  cases W
  · exact one_pos
  · exact pow_pos (r_norm_pos p) _
  · exact weight_pos p

theorem unit (p) : W.w p ≤ 1 := by
  cases W
  · exact le_rfl
  · exact pow_le_one₀ (norm_nonneg _) (Room.r_upper p)
  · exact weight_le p

theorem expand {s t} (h : Outward s t) (x) :
    ‖g (s, x)‖ * W.w (s, x) ≤ ‖g (t, x)‖ * W.w (t, x) := by
  cases W with
  | level => simpa [w] using Room.expand h x
  | area => exact Room.expand_area h x
  | passage =>
    rcases h with h | h
    · have e (u) (hu : u ≤ ChargingGeometry.join) :
          ‖g (u, x)‖ * passage.w (u, x) = 1 := by
        rw [w, weight, ite_eq_left hu]
        exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr (g_pos _).ne')
      rw [e _ h.2, e _ (h.1.trans h.2)]
    · rw [w, w, neck_weight h.1, neck_weight (h.1.trans h.2)]
      simpa using Room.expand (Or.inr h) x

end

theorem near {p q} {s} (hp : p ∈ skin.dom) (h : horizNear s p q) : W.w q = W.w p := by
  cases W
  · rfl
  · rw [w, w, h.norm_r hp]
  · exact h.weight_eq hp

end Warp

theorem metric_spread (u : Skin) : metric * spread u = since (metric * u) := by
  rw [spread_def, ← mul_assoc, metric_invG, one_mul]

theorem spread_eqn (u : Skin) : TrigonometricField.dt (spread u) + strain * spread u = u := by
  have he : metric * (TrigonometricField.dt (spread u) + strain * spread u) = metric * u := by
    calc
      _ = TrigonometricField.dt (metric * spread u) := by
        rw [TrigonometricField.pd_mul, dt_metric]; ring
      _ = metric * u := by rw [metric_spread, dt_since]
  have em : (invG : Skin) * metric = 1 := (mul_comm ..).trans metric_invG
  simpa only [← mul_assoc, em, one_mul] using congrArg ((invG : Skin) * ·) he

variable {s : Bool} {W W' : Warp} {u v : Skin} {M N : ℝ}

namespace Stamp

theorem nonneg (h : Stamp s W u M) : 0 ≤ M := by
  have hx : (ChargingGeometry.join, 0) ∈ skin.dom := ⟨join_mem, trivial⟩
  exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (h.bound _ hx)) (W.pos _)

omit [Wind] [Room] in
theorem mono' (h : Stamp s W u M)
    (hle : ∀ p ∈ skin.dom, W.w p * M ≤ W'.w p * N) :
    Stamp s W' u N :=
  ⟨h.clean, fun p hp => (h.bound p hp).trans (hle p hp)⟩

theorem mono (h : Stamp s W u M) (hle : M ≤ N) : Stamp s W u N :=
  h.mono' (fun p _ => mul_le_mul_of_nonneg_left hle (W.pos p).le)

theorem norm_le (h : Stamp s W u M) : ‖u‖ ≤ M :=
  TrigonometricField.norm_le (fun p hp => (h.bound p hp).trans
    (mul_le_of_le_one_left h.nonneg (W.unit p)))

omit [Wind] [Room] in
theorem level (h : Clean s u) (hle : ‖u‖ ≤ M) : Stamp s .level u M where
  clean := h
  bound p _ := by rw [Warp.w, one_mul]; exact (u.norm_apply_le p).trans hle

theorem zero : Stamp s W 0 0 where
  clean := .zero
  bound _ _ := by rw [TrigonometricField.zero_apply, norm_zero, mul_zero]

section

omit [Wind] [Room]

theorem add (h : Stamp s W u M) (h' : Stamp s W v M) : Stamp s W (u + v) M where
  clean := h.clean.add h'.clean
  bound p hp := by
    rw [TrigonometricField.add_apply]
    exact um_add (h.bound p hp) (h'.bound p hp)

theorem neg (h : Stamp s W u M) : Stamp s W (-u) M where
  clean := h.clean.neg
  bound p hp := by rw [TrigonometricField.neg_apply, norm_neg]; exact h.bound p hp

theorem sub (h : Stamp s W u M) (h' : Stamp s W v M) : Stamp s W (u - v) M := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem smul (h : Stamp s W u M) (a : 𝓡) : Stamp s W (a • u) (‖a‖ * M) where
  clean := h.clean.smul _
  bound p hp := by
    rw [TrigonometricField.smul_apply, norm_smul, mul_left_comm (W.w p)]
    exact mul_le_mul_of_nonneg_left (h.bound p hp) (norm_nonneg _)

end

theorem mul (h : Stamp s W u M) (h' : Stamp s W' v N) : Stamp s W (u * v) (M * N) where
  clean := h.clean.mul h'.clean
  bound p hp := by
    rw [TrigonometricField.mul_apply, norm_mul, ← mul_assoc]
    exact mul_le_mul (h.bound p hp) ((v.norm_apply_le p).trans h'.norm_le)
      (norm_nonneg _) (mul_nonneg (W.pos _).le h.nonneg)

theorem stride (h : Stamp s W u M) : Stamp s W (stride u) M where
  clean := h.clean.stride
  bound p hp := by
    refine h.clean.toSilk.stride_bound hp ?_
    intro z hz
    rw [Frame.setZ_base, ← W.near hp (z_near s hp hz)]
    exact h.bound _ ⟨hp.1, trivial⟩

theorem spread (h : Stamp s W u M) : Stamp s W (spread u) M where
  clean := by
    rw [spread_def]
    exact Clean.invG.mul (Clean.metric.mul h.clean).since
  bound p hp := by
    have step (q) (hq : q ∈ skin.dom) : ‖(metric * u : Skin) q‖ ≤ ‖g q‖ * W.w q * M := by
      rw [TrigonometricField.mul_apply, norm_mul, metric_apply hq, norm_algebraMap', mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.bound q hq) (norm_nonneg _)
    have hs : ‖since (metric * u) p‖ ≤ ‖g p‖ * W.w p * M := by
      apply since_bound _ hp
      intro t ht
      change t ∈ uIcc ChargingGeometry.join p.1 at ht
      have ho : Outward t p.1 := (mem_uIcc.mp ht).elim Or.inr Or.inl
      have ht' := hours.ordConnected.uIcc_subset join_mem hp.1 ht
      rw [Frame.setT_base]
      exact (step (t, p.2) ⟨ht', trivial⟩).trans ((mul_le_mul_of_nonneg_right
        (W.expand ho p.2) h.nonneg).trans
        (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (norm_nonneg _) (W.pos p).le) h.nonneg)
          (tempo_one_le (slow := false) ht')))
    rw [mul_assoc, ← metric_spread, TrigonometricField.mul_apply, norm_mul, metric_apply hp,
      norm_algebraMap'] at hs
    exact le_of_mul_le_mul_left hs (one_pos.trans_le (one_le_g p))

theorem box (s W) (hm : 0 ≤ M) : IsBox {u | Stamp s W u M} where
  zero := zero.mono hm
  add _ _ := add
  smul := by
    intro a u ha hu
    exact ((show Stamp s W u M from hu).smul a).mono (mul_le_of_le_one_left hm ha)
  isClosed := by
    have e : {u | Stamp s W u M} = {u | Clean s u} ∩
        ⋂ p ∈ skin.dom, {u : Skin | ‖u p‖ ≤ W.w p * M} := by
      refine Set.ext fun u => ?_
      simp only [mem_ofPred, mem_inter_iff, mem_iInter]
      exact ⟨fun h => ⟨h.clean, h.bound⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [e]
    refine isClosed_clean.inter (isClosed_iInter fun p => isClosed_iInter fun _ => ?_)
    exact isClosed_le (TrigonometricField.continuous_apply p).norm continuous_const
  isBounded := (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨M, fun u h => mem_closedBall_zero_iff.mpr (Stamp.norm_le h)⟩

theorem rescale (h : Stamp s W u M) {a : 𝓡} (ha : a ≠ 0) (hle : M ≤ ‖a‖ * N) :
    Stamp s W (a⁻¹ • u) N :=
  (h.smul _).mono (by rw [norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr ha)]; exact hle)

end Stamp

theorem spread_stride (u : Skin) : spread (stride u) = stride (since u) := by
  rw [spread_def, stride_apply, ← mul_assoc, metric_invG, one_mul, ← dz_since, stride_apply]

omit [MovingLoop] [Wind] [Room] in
theorem since_dt (hu : ∀ ξ, u (ChargingGeometry.join, ξ) = 0) :
    since (TrigonometricField.dt u) = u := by
  have h := (clockAxis skin).prim_pd (s := ChargingGeometry.join) join_mem u
  rw [since_def]
  change (clockAxis skin).prim ChargingGeometry.join
    (TrigonometricField.pd (clockAxis skin).dir u) = _
  rw [h, sub_eq_self]
  refine TrigonometricField.ext fun p hp => ?_
  rw [TrigonometricField.pull_apply _ _ hp, TrigonometricField.zero_apply]
  change u (Frame.setT p ChargingGeometry.join) = 0
  rw [Frame.setT_base, hu]

end

/-! ## Bank anchoring -/

section

/-- Allowance for trial traces. -/
abbrev allowance := scalePowerNorm (-0.85)

theorem allowance_span : allowance ≤ scalePowerNorm (-0.1) := by trop []
theorem allowance_pos : 0 < allowance := Real.exp_pos _

abbrev yBall := scalePowerNorm (-0.8)

private theorem yBall_le : yBall ≤ scalePowerNorm (-0.1) := by trop []

section

variable [Scale] [Params] [FarApart] [MovingLoop] [Wind] [Meter]

def liftStep (t : Trace) (y : Skin) : Skin :=
  spread (t.2 - stride (driftPot y))

def origin (t : Trace) : Skin :=
  sealImpl (boxLimit (liftStep t))

def tape (t : Trace) : Skin :=
  sealImpl (1 + radius ^ 2 * indexHat tHat (origin t) (stride (origin t)))

def calibrate (u : Skin) :=
  intervalIntegral 0 1 (fun ξ => g (ChargingGeometry.calm, ξ) *
    cre (u (1 - Slot.t0, ξ))) / len ChargingGeometry.calm

def cal (t : Trace) : 𝓡 :=
  sealImpl (calibrate (tape t))

theorem origin_def (t) : origin t = boxLimit (liftStep t) := sealImpl_eq _

theorem tape_def (t) :
    tape t = 1 + radius ^ 2 * indexHat tHat (origin t) (stride (origin t)) :=
  sealImpl_eq _

theorem cal_def (t) : cal t = calibrate (tape t) := sealImpl_eq _

end

variable [Scale] [Params] [FarApart] [MovingLoop]

/-! ### Calibration at a quiet epoch -/

omit [MovingLoop] in
private theorem terminal_mem : 1 - Slot.t0 ∈ hours.dom :=
  hours.Icc_dom
    ⟨by change (0.4 : 𝓡) ≤ 1 - Slot.t0; linarith only [t_end],
      sub_le_sub_left (half_le_self Slot.t0_pos.le) _⟩

omit [Params] [FarApart] in
private theorem gi_ni : NearlyInternalOn (fun ξ => g (ChargingGeometry.calm, ξ)) (uIcc 0 1) :=
  regular_g.ni.comp (by fun_prop) (fun _ _ => trivial)

private theorem cal_ni (u : Skin) :
    NearlyInternalOn (fun ξ => g (ChargingGeometry.calm, ξ) * cre (u (1 - Slot.t0, ξ))) (uIcc 0 1) :=
  gi_ni.mul ((u.reg.ni.comp
    (show NearlyInternalOn (fun ξ => (1 - Slot.t0, ξ)) _ by fun_prop)
    (fun _ _ => ⟨terminal_mem, trivial⟩)).cre)

theorem calibrate_norm (u : Skin) : ‖calibrate u‖ ≤ ‖u‖ := by
  rw [calibrate, norm_div, div_le_iff₀ (norm_pos_iff.mpr (len_pos _).ne')]
  refine norm_intervalIntegral_le_norm_intervalIntegral (cal_ni u) gi_ni (fun _ _ => (g_pos _).le)
    (norm_nonneg _) ?_
  intro ξ _
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_cre_le _).trans (u.norm_apply_le _)) (norm_nonneg _)

theorem calibrate_one : calibrate 1 = 1 := by
  simp only [calibrate, TrigonometricField.one_apply, cre_one, mul_one]
  exact div_self (len_pos _).ne'

/-- Calibration is a bounded linear operation. -/
private def calibrateL : Skin →L[𝓡] 𝓡 :=
  let l : Skin →ₗ[𝓡] 𝓡 := {
    toFun := calibrate
    map_add' u v := by
      simp only [calibrate, TrigonometricField.add_apply, map_add, mul_add]
      rw [intervalIntegral_add (cal_ni u) (cal_ni v), add_div]
    map_smul' r u := by
      simp only [RingHom.id_apply, calibrate, TrigonometricField.smul_apply, map_smul, mul_smul_comm]
      rw [intervalIntegral_smul (cal_ni u), smul_eq_mul, smul_eq_mul, mul_div_assoc]
  }
  l.mkContinuous 1 (fun u => (calibrate_norm u).trans_eq (one_mul _).symm)

/-! ### Trial stamps and drift costs -/

variable {s : Bool} {t : Trace} {y z : Skin} {p : SkinPt} {M : ℝ}

theorem trace_tan (h : Trial s t) : Stamp s .level t.1 allowance :=
  .level h.tan h.small.tan

theorem trace_flux (h : Trial s t) : Stamp s .area t.2 allowance :=
  ⟨h.flux, h.small.flux⟩

variable [Wind] [Room]

namespace Stamp

theorem site (h : Stamp s .area y M) (hm : M ≤ scalePowerNorm (-0.1)) :
    Site s y (LayerCharging.stride y) :=
  ⟨h.clean, h.stride.clean, (h.mono hm).bound, (h.stride.mono hm).bound⟩

end Stamp

def bankAim (y : Skin) (p : SkinPt) :=
  aim p (cre (y p)) (cre (stride y p))

theorem bank_mem (h : Site s y (stride y)) (hp : p ∈ skin.dom) :
    bankAim y p ∈ offTube :=
  aim_mem (h.y_le _ hp) (h.z_le _ hp)

theorem bank_small (h : Stamp s .area y M) (hp : p ∈ skin.dom) :
    ‖(bankAim y p).2‖ ≤ M := by
  have step {u : Skin} (hu : Stamp s .area u M) : ‖cre (u p) / r p ^ 2‖ ≤ M := by
    rw [norm_div, norm_pow, div_le_iff₀' (pow_pos (r_norm_pos _) _)]
    exact (norm_cre_le _).trans (hu.bound p hp)
  exact max_le (step h) (step h.stride)

theorem radius_norm (hp : p ∈ skin.dom) : ‖(radius : Skin) p‖ = ‖r p‖ := by
  rw [radius_apply hp, point_skin, norm_algebraMap']

theorem stamp_radius_sq : Stamp s .area (radius ^ 2) 1 where
  clean := Clean.radius.pow _
  bound p hp := by rw [TrigonometricField.pow_apply, norm_pow, radius_norm hp, Warp.w, mul_one]

variable [Meter] [MeterLaw]

omit [Wind] [Room] in
theorem norm_index (h : Site s y (stride y)) {f} (hf : Symbol f) (hp : p ∈ skin.dom) :
    ‖indexHat f y (stride y) p‖ = ‖f (bankAim y p)‖ := by
  rw [h.index_apply hf p hp, cOfReal_apply, norm_algebraMap', bankAim]

theorem vanishing_index (h : Stamp s .area y M) (hm : M ≤ scalePowerNorm (-0.1))
    {f} (hf : Symbol f) (vanish : ∀ p, f (p, 0) = 0) :
    Stamp s .level (indexHat f y (stride y)) M where
  clean := (h.site hm).index hf
  bound p hp := by
    rw [norm_index (h.site hm) hf hp, Warp.w, one_mul]
    have hle : ‖f (bankAim y p) - f (p, 0)‖ ≤ ‖(bankAim y p).2 - 0‖ :=
      symbol_sub hf (bank_mem (h.site hm) hp) (zero_off p)
    rw [vanish, sub_zero, sub_zero] at hle
    exact hle.trans (bank_small h hp)

theorem drift_clean (h : Site s y (stride y)) : Clean s (driftPot y) :=
  (Clean.radius.pow 4).mul (h.index symbol_vpHat)

theorem drift_stamp (h : Stamp s .area y M) (hm : M ≤ scalePowerNorm (-0.1)) :
    Stamp s .area (driftPot y) (M ^ 2) where
  clean := drift_clean (h.site hm)
  bound p hp := by
    rw [driftPot, TrigonometricField.mul_apply,
      TrigonometricField.pow_apply, norm_mul, norm_pow, radius_norm hp,
      norm_index (h.site hm) symbol_vpHat hp, Warp.w]
    have small : ‖vpHat (bankAim y p)‖ ≤ M ^ 2 :=
      (norm_vpHat (bank_mem (h.site hm) hp)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (bank_small h hp) _)
    exact mul_le_mul (by trop [Room.r_upper p]) small (norm_nonneg _) (sq_nonneg _)

/-! ### Inner offset fixed point

The zero-data response to trial flux costs `allowance` in area-class.
We must feed back drift, which is quadratically small (vpHat
and first vertical derivatives vanish on reference). -/

theorem lift_step_bound (hy : Stamp s .area y yBall)
    (ht : Trial s t) :
    Stamp s .area (liftStep t y) allowance :=
  ((trace_flux ht).sub ((drift_stamp hy yBall_le).stride.mono (by trop []))).spread

theorem lift_rig :
    RigOn (Function.uncurry liftStep)
      ({t | Trial s t} ×ˢ {y | Stamp s .area y yBall}) := by
  intro p dp hp
  have hd := MeterLaw.index_disc symbol_vpHat dp.snd (Disc.cmap dp.snd stride)
    (s := s) (fun _ hz => Stamp.site (hp _ hz).2 yBall_le)
  have hd' : Disc (fun z => driftPot (p z).2) :=
    (Disc.const _).mul hd
  exact Disc.cmap (dp.fst.snd.sub (Disc.cmap hd' stride)) spread

private theorem origin_result (s : Bool) :
    RigOn origin {t | Trial s t} ∧
      ∀ t, Trial s t →
        Stamp s .area (origin t) yBall ∧ origin t = liftStep t (origin t) := by
  let a := cpowN (-0.05)
  have ha : a ≠ 0 := (cpowN_pos _).ne'
  have hsmall : ‖a‖ < 1 := by unfold a; trop []
  have hb := Stamp.box s .area (M := yBall) (Real.exp_nonneg _)
  have hm t (ht : Trial s t) y (hy : Stamp s .area y yBall) :
      liftStep t y ∈ a • {y | Stamp s .area y yBall} := by
    have h := lift_step_bound hy ht
    exact ⟨_, h.rescale ha (by unfold a; trop []), smul_inv_smul₀ ha _⟩
  obtain ⟨hr, hs⟩ := hb.boxLimit_spec liftStep lift_rig hsmall hm
  rw [show origin = _ from funext origin_def]
  exact ⟨hr, fun t ht => ⟨hb.smul_subset hsmall.le (hs t ht).1, (hs t ht).2.1.symm⟩⟩

theorem origin_rig (s) : RigOn origin {t | Trial s t} := (origin_result s).1

theorem origin_fixed (h : Trial s t) : origin t = liftStep t (origin t) :=
  ((origin_result s).2 t h).2

theorem origin_stamp (h : Trial s t) : Stamp s .area (origin t) allowance := by
  rw [origin_fixed h]
  exact lift_step_bound ((origin_result s).2 t h).1 h

theorem origin_site (h : Trial s t) : Site s (origin t) (stride (origin t)) :=
  (origin_stamp h).site allowance_span

theorem flux_origin (h : Trial s t) : bankFlux (origin t) = t.2 := by
  have e := spread_eqn (t.2 - stride (driftPot (origin t)))
  rw [← liftStep, ← origin_fixed h] at e
  rw [bankFlux, e, sub_add_cancel]

/-! ### Tape and calibration -/

theorem tape_rig (s) : RigOn tape {t | Trial s t} := by
  intro p dp hp
  have dy := origin_rig s dp hp
  have hd := MeterLaw.index_disc symbol_tHat dy (Disc.cmap dy stride)
    (fun _ hz => origin_site (hp _ hz))
  simp only [tape_def]
  exact (Disc.const _).add ((Disc.const _).mul hd)

theorem tape_stamp (h : Trial s t) : Stamp s .area (tape t - 1) allowance := by
  rw [tape_def, add_sub_cancel_left]
  have ht := vanishing_index (origin_stamp h) allowance_span symbol_tHat tHat_zero
  simpa only [one_mul] using stamp_radius_sq.mul ht

theorem tape_clean (h : Trial s t) : Clean s (tape t) := by
  simpa only [sub_add_cancel] using (tape_stamp h).clean.add .one

theorem norm_tape (h : Trial s t) : ‖tape t‖ ≤ 1 := by
  exact um_pass ((tape_stamp h).norm_le.trans (by trop [])) norm_one.le

theorem cal_rig (s) : RigOn cal {t | Trial s t} := by
  intro p dp hp
  simp only [cal_def]
  exact (tape_rig s dp hp).map calibrateL

theorem cal_sub (h : Trial s t) : ‖cal t - 1‖ ≤ allowance := by
  have e : calibrate (tape t - 1) = calibrate (tape t) - calibrate 1 :=
    map_sub calibrateL _ _
  rw [cal_def, ← calibrate_one, ← e]
  exact (calibrate_norm _).trans (tape_stamp h).norm_le

theorem anchor (h : Trial s t) (d : Log) (yi : d.yi = origin t)
    (tt : d.tape = tape t) (c : d.cal = cal t) :
    d.Anchor s t where
  inner := by rw [yi]; exact origin_site h
  yi_le := by rw [yi]; exact (origin_stamp h).bound
  inner_eq := by rw [yi]; exact flux_origin h
  join ξ := by rw [yi, origin_fixed h, liftStep, spread_join]
  tape := by rw [tt]; exact tape_clean h
  tape_eq := by rw [tt, yi, tape_def]
  tape_sub := by rw [tt]; exact (tape_stamp h).norm_le
  cal := by rw [c, tt, cal_def, calibrate, mul_div_cancel₀ _ (len_pos _).ne']
  cal_sub := by rw [c]; exact cal_sub h

end

/-!
## Slow bridge: extra saving for normal flux

To get an important sharper estimate on the ultimate inputs, we go
back to bank kinematics. Their nonlinear drift-potential term is
cheap at costs of through width. For the time derivative term, we
compare to a quieter solution which has slower time rates.

See also Paper II A6 (quiet vs. actual). This argument uses rigidity
of the charging solve itself.
-/

variable [Scale] [Params] [FarApart] [MovingLoop] [Wind] [Room]

variable {s : Bool} {W : Warp} {y z : Skin} {p : SkinPt} {M : ℝ}

namespace Stamp

theorem dt_bound (h : Stamp s W y M) (hp : p ∈ skin.dom) :
    ‖TrigonometricField.dt y p‖ ≤ W.w p * M * tempo s p.1 := by
  refine h.clean.toSilk.dt_bound hp ?_
  intro t ht hn
  have he : horizNear s p (t, p.2) := ⟨hn, (horizNear_self (slow := s) hp).2⟩
  rw [Frame.setT_base, ← W.near hp he]
  exact h.bound _ ⟨ht, trivial⟩

theorem dt_slow (h : Stamp true W y M) : Stamp true W (TrigonometricField.dt y) M where
  clean := h.clean.dt
  bound p hp := by simpa [tempo] using h.dt_bound hp

theorem dt_bridge {P : 𝓡 → Skin} (d : Disc P)
    (h : ∀ z, ‖z‖ < 1 → Stamp false W (P z) M)
    (h0 : Stamp true W (P 0) M) {x} (hx : ‖x‖ ≤ scalePowerNorm (-100)) :
    Stamp false W (TrigonometricField.dt (P x)) M := by
  let θ := ns (-10)
  have hx1 := hx.trans_lt (show _ < 1 by trop [])
  have hxθ := hx.trans_lt (show _ < ‖θ‖ by unfold θ; trop [])
  have hb := Stamp.box false W h0.nonneg
  obtain ⟨u, hu, he⟩ := d.schwarz hb.toIsDisk hb.isClosed h hx1 hxθ
  change Stamp false W u M at hu
  change θ • u = P x - P 0 at he
  refine ⟨(h x hx1).clean.dt, ?_⟩
  intro p hp
  rw [← sub_add_cancel (P x) (P 0), ← he,
    map_add, ContinuousLinearMap.map_smul_of_tower,
      TrigonometricField.add_apply, TrigonometricField.smul_apply]
  refine um_add ?_ (h0.dt_slow.bound _ hp)
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (hu.dt_bound hp) (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  apply mul_le_of_le_one_right (mul_nonneg (W.pos _).le hu.nonneg)
  refine (mul_le_mul_of_nonneg_left (tempo_le hp.1) (norm_nonneg _)).trans ?_
  unfold θ; trop []

end Stamp

theorem strain_stamp : Stamp s .level strain 1 where
  clean := .strain
  bound p hp := by
    rw [strain_apply hp, norm_algebraMap', Warp.w, one_mul]
    exact (jet_m _).norm

variable [Meter] [MeterLaw]

theorem drift_sub (hy : Site s y (stride y)) (hz : Site s z (stride z))
    (h : Stamp s W (y - z) M) :
    Stamp s W (driftPot y - driftPot z) M where
  clean := (drift_clean hy).sub (drift_clean hz)
  bound p hp := by
    have dif {u v} (hs : Stamp s W (u - v) M) :
        ‖cre (u p) / r p ^ 2 - cre (v p) / r p ^ 2‖ ≤ W.w p * M / ‖r p‖ ^ 2 := by
      rw [← sub_div, ← map_sub, norm_div, norm_pow]
      exact div_le_div_of_nonneg_right ((norm_cre_le _).trans (hs.bound p hp)) (sq_nonneg _)
    have hle : ‖vpHat (bankAim y p) - vpHat (bankAim z p)‖ ≤ W.w p * M / ‖r p‖ ^ 2 := by
      refine (show _ ≤ ‖(bankAim y p).2 - (bankAim z p).2‖ from
        symbol_sub symbol_vpHat (bank_mem hy hp) (bank_mem hz hp)).trans ?_
      have hs := h.stride
      rw [map_sub] at hs
      exact max_le (dif h) (dif hs)
    rw [driftPot, driftPot, ← mul_sub, TrigonometricField.mul_apply,
      TrigonometricField.pow_apply, TrigonometricField.sub_apply,
      hy.index_apply symbol_vpHat _ hp, hz.index_apply symbol_vpHat _ hp, ← map_sub,
      norm_mul, cOfReal_apply, norm_algebraMap', norm_pow, radius_norm hp]
    refine (mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg _) _)).trans ?_
    rw [mul_div_assoc', div_le_iff₀' (pow_pos (r_norm_pos _) _)]
    exact mul_le_mul_of_nonneg_right (by trop [Room.r_upper p])
      (mul_nonneg (W.pos _).le h.nonneg)

theorem flux_diff (hy : Site s y (stride y)) (hz : Site s z (stride z))
    (h : Stamp s W (y - z) M) (hd : Stamp s W (TrigonometricField.dt (y - z)) M) :
    Stamp s W (bankFlux y - bankFlux z) M := by
  have hs := h.mul strain_stamp
  rw [mul_one] at hs
  rw [bankFlux, bankFlux, add_sub_add_comm, add_sub_add_comm (TrigonometricField.dt y),
      ← map_sub, ← mul_sub, ← map_sub, mul_comm strain]
  exact (hd.add hs).add (drift_sub hy hz h).stride

variable [Choir] [Play] [Protocol] [Riff] [Engine] [BankJump] [EngineLaw] [EngineSpec]

omit [Room] [MeterLaw] in
private theorem width {red l} (h : Valid s red l) :
    Stamp s .passage (perform l).offer.1.2 thin :=
  ⟨(perform_lit h).offer_valid.width, (perform_lit h).coda.width⟩

/-- Sharper bound on change of normal flux, using outer kinematics. -/
theorem flux_sharp : ∀ {l}, SlowBridge l →
    bankFlux (perform l).yo = (bank l).2 + (perform l).offer.2.2 →
    ∀ p ∈ skin.dom,
      ‖(perform l).offer.2.2 p‖ ≤ weight p * ‖r p‖ ^ 2 * scalePowerNorm (-0.99) := by
  rintro l ⟨P, x, d, hx, rfl, h0, h⟩ outer
  have vx := h x (hx.trans_lt (show _ < 1 by trop []))
  have hd := Stamp.dt_bridge (perform_disc d h).offer.fst.snd (fun _ hz => width (h _ hz))
    (width h0) hx
  have wx := width vx
  have e : (perform (P x)).yo - (perform (P x)).yi = (perform (P x)).offer.1.2 :=
    add_sub_cancel_left _ _
  rw [← e] at hd wx
  have lit := perform_lit vx
  have hh := flux_diff lit.coda.outer lit.anchor.inner wx hd
  rw [outer, lit.anchor.inner_eq, add_sub_cancel_left] at hh
  intro p hp
  refine (hh.bound p hp).trans ?_
  rw [Warp.w]
  trop [weight_pos p, r_cost_lower p]

end HarmonicTransfer.LayerCharging.Drive

end

end OAI.MathematicalPhysics.NavierStokes
