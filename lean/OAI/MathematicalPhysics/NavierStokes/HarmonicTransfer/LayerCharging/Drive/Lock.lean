module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Drive.Step
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Analysis of the through iteration and fixed point
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging.Drive

open Analysis.AsymptoticField Set Filter Topology
open MovingLoop
open scoped FastPack

section Graph

/-!
## Graph control and stability

Paper II A4+A6, in the charging iteration step. Having controlled
the departure of the graph fields from their initial values, we can
estimate geometric coefficients. We can also go on to show qualitative
stability of all fields in the step.
-/

theorem allowance_small : allowance ≤ 1 := by trop []
theorem slip_le : slip ≤ allowance := by trop []
theorem thin_le : thin ≤ allowance := by trop []
theorem thin_pos : 0 < thin := Real.exp_pos _
theorem slip_pos : 0 < slip := Real.exp_pos _

variable [Scale] [Params] [FarApart] [MovingLoop] [Wind] [Room]

theorem thin_bound (p) : weight p * thin ≤ ‖r p‖ ^ 2 * allowance := by
  trop [weight_le p, r_cost_lower p]

variable {slow red : Bool} {i : Input} {x : PlainPt} {f : Off → 𝓡}

theorem generization (d) {y z} (h : Site slow y z) :
    StageSpot slow d (sing y) (sing z) where
  y_ok := .sing h.y_ok
  z_ok := .sing h.z_ok
  y_le _ hx := .sing hx sticker_nonneg (h.y_le _ hx.1.1)
  z_le _ hx := .sing hx sticker_nonneg (h.z_le _ hx.1.1)

variable [Meter] [MeterLaw]

/-- Initial geometric correction A−1 etc., on the inner bank. -/
def initial (f : Off → 𝓡) (t : Trace) :=
  radius ^ 2 * indexHat f (origin t) (stride (origin t))

theorem initial_stamp {t} (ht : Trial slow t) (hf : Symbol f) (vanish : ∀ p, f (p, 0) = 0) :
    Stamp slow .area (initial f t) allowance := by
  have hv := vanishing_index (origin_stamp ht) allowance_span hf vanish
  simpa only [one_mul, initial] using stamp_radius_sq.mul hv

theorem initial_tape {t} (ht : Trial slow t) :
    (1 + initial aHat t) * tape t ^ 2 = 1 := by
  have h := origin_site ht
  refine TrigonometricField.ext fun p hp => ?_
  rw [mul_comm, tape_def, initial]
  simp only [TrigonometricField.add_apply, TrigonometricField.mul_apply,
    TrigonometricField.pow_apply, TrigonometricField.one_apply, radius_apply hp,
    h.index_apply symbol_aHat _ hp, h.index_apply symbol_tHat _ hp]
  have e := congrArg cOfReal (MovingLoop.tape (bank_mem h hp))
  simp only [map_add, map_pow, map_mul, map_one] at e
  exact e

variable [Choir] [Protocol] [Play] [Riff] [PlayPrice]

theorem due_density : Due 0 density where
  toSong := .D
  degree := Nat.zero_le _
  token _ _ _ _ _ _ sl := by
    rw [pow_zero, mul_one]
    exact sl.here.D.weaken (gain_tariff _) le_rfl

variable [RiffLaw]

theorem song_y : Song graphY := Song.yi.add due_density.toSong.takeUp
theorem song_z : Song slope := song_y.bar

namespace Legal

variable (h : Legal slow red i) (b : Block) (s : Strip)
include h

theorem inc_y (hx : x ∈ plain.dom) :
    Token (dial b s) x (graphY i b s - sing (origin i.trace))
      sticker (weight (point x) * thin) := by
  rw [graphY, add_sub_cancel_left, ← fare_y]
  exact due_density.inc h b s hx

theorem inc_z (hx : x ∈ plain.dom) :
    Token (dial b s) x (slope i b s - sing (stride (origin i.trace)))
      sticker (weight (point x) * thin) := by
  rw [slope, bar, graphY, spine_add, spine_sing, add_sub_cancel_left, ← fare_y]
  exact due_density.bar_inc h b s hx

theorem cost_y (hx : x ∈ plain.dom) :
    Token (dial b s) x (graphY i b s) sticker (‖r (point x)‖ ^ 2 * allowance) := by
  rw [← sub_add_cancel (graphY i b s) (sing (origin i.trace))]
  exact ((h.inc_y b s hx).mono (thin_bound _)).add
    (.sing hx sticker_nonneg ((origin_stamp h.trial).bound _ hx.1.1))

theorem cost_z (hx : x ∈ plain.dom) :
    Token (dial b s) x (slope i b s) sticker (‖r (point x)‖ ^ 2 * allowance) := by
  rw [← sub_add_cancel (slope i b s) (sing (stride (origin i.trace)))]
  exact ((h.inc_z b s hx).mono (thin_bound _)).add
    (.sing hx sticker_nonneg ((origin_stamp h.trial).stride.bound _ hx.1.1))

theorem spot : StageSpot slow (dial b s) (graphY i b s) (slope i b s) where
  y_ok := song_y.voice h b s
  z_ok := song_z.voice h b s
  y_le _ hx := (h.cost_y b s hx).mono (mul_le_mul_of_nonneg_left allowance_span (sq_nonneg _))
  z_le _ hx := (h.cost_z b s hx).mono (mul_le_mul_of_nonneg_left allowance_span (sq_nonneg _))

theorem cost_hat (hf : Symbol f) (hx : x ∈ plain.dom) :
    Token (dial b s) x (hat f i b s) sticker 1 :=
  (h.spot b s).token hf _ hx

theorem geom_diff (hf : Symbol f) (hx : x ∈ plain.dom) :
    Token (dial b s) x (sing radius ^ 2 * hat f i b s - sing (initial f i.trace))
      sticker (weight (point x) * thin) := by
  have ho := origin_site h.trial
  rw [hat, initial, sing_mul, sing_pow, ← ho.meter_sing hf, ← mul_sub]
  have hd := (h.spot b s).diff (generization _ ho) hf hx (h.inc_y b s hx) (h.inc_z b s hx)
  exact (((slot_radius_cost hx sticker_nonneg).pow sticker_small 2).mul hd sticker_small).mono
    (mul_div_cancel₀ _ (pow_pos (r_norm_pos _) _).ne').le

theorem geom_cost (hf : Symbol f) (vanish : ∀ p, f (p, 0) = 0) (hx : x ∈ plain.dom) :
    Token (dial b s) x (sing radius ^ 2 * hat f i b s) sticker allowance := by
  rw [← sub_add_cancel (sing radius ^ 2 * hat f i b s) (sing (initial f i.trace))]
  exact ((h.geom_diff b s hf hx).mono
    ((mul_le_of_le_one_left thin_pos.le (weight_le _)).trans thin_le)).add
    (.sing hx sticker_nonneg ((TrigonometricField.norm_apply_le ..).trans
      (initial_stamp h.trial hf vanish).norm_le))

theorem cost_drift (hx : x ∈ plain.dom) :
    Token (dial b s) x (drift i b s) sticker allowance :=
  h.geom_cost b s symbol_vHat vHat_zero hx

theorem cost_newA (hx : x ∈ plain.dom) :
    Token (dial b s) x (newA i b s) sticker allowance :=
  h.geom_cost b s symbol_aHat aHat_zero hx

theorem cost_one_A (hx : x ∈ plain.dom) :
    Token (dial b s) x (1 + newA i b s) sticker 1 :=
  (Token.one hx sticker_nonneg).add ((h.cost_newA b s hx).mono allowance_small)

/-- Compare the arclength metric with that on the inner bank. -/
theorem cost_tape (hx : x ∈ plain.dom) :
    Token (dial b s) x ((1 + newA i b s) * sing (tape i.trace) ^ 2 - 1)
      sticker (weight (point x) * thin) := by
  have e := congrArg sing (initial_tape h.trial)
  rw [sing_mul, map_add, sing_one, sing_pow] at e
  nth_rw 2 [← e]
  rw [← sub_mul, add_sub_add_left_eq_sub]
  have t : Token (dial b s) x (sing (tape i.trace)) sticker 1 :=
    .sing hx sticker_nonneg ((TrigonometricField.norm_apply_le ..).trans (norm_tape h.trial))
  exact ((h.geom_diff b s symbol_aHat hx).mul (t.pow sticker_small 2) sticker_small).mono
    (by rw [one_pow, mul_one])

end Legal

/-! ## Songs -/

theorem song_hat (hf : Symbol f) : Song (hat f) :=
  song_y.meter song_z Legal.spot hf

theorem song_drift : Song drift := Song.radius.sq.mul (song_hat symbol_vHat)

theorem song_current : Song current :=
  (((Song.one.add Song.a).mul Song.u).add Song.b).sub song_drift

theorem song_advect : Song advect := Song.D.mul song_current

theorem song_fluxG' : Song fluxG' := song_advect.bar.neg

theorem song_fluxG : Song fluxG := Song.g0.add song_fluxG'.takeUp

theorem song_transverse : Song transverse :=
  ((song_hat symbol_mHat).mul song_current).add
    ((Song.invR.sq.mul (song_hat symbol_nHat)).mul song_fluxG)

theorem song_psi' : Song psi' := Song.D.mul song_transverse

theorem song_psi : Song psi := song_psi'.takeUp

theorem song_corr : Song corr := Song.c0.add song_psi.bar

theorem song_corr' : Song corr' := song_psi'.bar

theorem song_newA : Song newA := Song.radius.sq.mul (song_hat symbol_aHat)

theorem song_bias : Song bias := song_corr.sub ((song_hat symbol_mHat).mul song_fluxG)

theorem song_newB : Song newB := song_drift.add ((Song.one.add song_newA).mul song_bias)

theorem song_hat' (hf : Symbol f) : Song (hat' f) :=
  Song.invR.sq.mul (((song_hat (symbol_dy hf)).mul Song.D).add
    ((song_hat (symbol_dz hf)).mul Song.D.bar))

theorem song_drift' : Song drift' := Song.radius.sq.mul (song_hat' symbol_vHat)

theorem song_newA' : Song newA' := Song.radius.sq.mul (song_hat' symbol_aHat)

theorem song_bias' : Song bias' :=
  song_corr'.sub (((song_hat' symbol_mHat).mul song_fluxG).add
    ((song_hat symbol_mHat).mul song_fluxG'))

theorem song_newB' : Song newB' :=
  song_drift'.add ((song_newA'.mul song_bias).add ((Song.one.add song_newA).mul song_bias'))

theorem song_radius : Song radiusNow := Song.radius.mul (song_hat symbol_rHat)

theorem song_radius' : Song radiusNow' := Song.radius.mul (song_hat' symbol_rHat)

theorem song_raw : Song raw :=
  (((song_newA'.mul Song.u.sq).smul _).add (song_newB'.mul Song.u)).neg

theorem song_source : Song source := song_raw.sub (song_radius'.mul Song.stress)

theorem song_newI : Song newI := song_source.takeUp.add (song_radius.mul Song.stress)

end Graph

section Budget

/-!
## Costs for velocity and Hamiltonian reconstruction

Paper II A4.6 and "Increments containing a width" in A6. Through
increments of G and C are charged with one speed factor. This
allows the I increment (two speed factors), using also the bound on
G / radius². The local part of the stress term is the only part not
charged to width; it vanishes at the ends of the whole stack.
-/

section
variable [Scale] [MovingLoop]

private theorem slip_charge (p) : weight p * fare 1 ≤ weight p * slip :=
  mul_le_mul_of_nonneg_left fare_slip (weight_pos _).le

private theorem slip_charge' (p) : weight p * slip ≤ slip :=
  mul_le_of_le_one_left slip_pos.le (weight_le p)

end

variable [Scale] [Params] [FarApart] [MovingLoop] [Wind]
  [Choir] [Protocol] [Play] [Riff] [Meter]
  [Room] [MeterLaw] [PlayPrice] [RiffLaw]

variable {slow red : Bool} {i : Input} {b : Block} {s : Strip} {x : PlainPt}
  {m v : ℝ} {f : Off → 𝓡}

/-! ## Velocity -/

theorem Legal.cost_current (h : Legal slow red i) (sl : Slice i b s x m v) :
    Token (dial b s) x (current i b s) veer v :=
  ((h.draft b s).velocity_cost (ceiling_small.trans sl.one_le)
      sticker_le_veer veer_small sl.here.u).sub
    ((h.cost_drift b s sl.mem).weaken sticker_le_veer (allowance_small.trans sl.one_le))

theorem due_fluxG' : Due 1 fluxG' where
  toSong := song_fluxG'
  degree := by decide
  token h _ _ _ _ _ sl := by
    rw [pow_one]
    exact (h.bar_gain song_advect sl (fun _ sv => sv.here.D.mul_gain (h.cost_current sv))).neg

namespace Legal

variable (h : Legal slow red i)
include h

theorem inc_G (b s) (hx : x ∈ plain.dom) :
    Token (dial b s) x (fluxG i b s - sing i.trace.2) sticker (weight (point x) * slip) := by
  rw [fluxG, add_sub_cancel_left]
  exact (due_fluxG'.inc h b s hx).mono (slip_charge _)

theorem cost_G (b s) (hx : x ∈ plain.dom) :
    Token (dial b s) x (fluxG i b s) sticker
      (max (‖r (point x)‖ ^ 2 * allowance) slip) := by
  rw [← add_sub_cancel (sing i.trace.2) (fluxG i b s)]
  exact (Token.sing hx sticker_nonneg ((trace_flux h.trial).bound _ hx.1.1)).add_max
    ((h.inc_G b s hx).mono (slip_charge' _))

theorem small_G (b s) (hx : x ∈ plain.dom) :
    Token (dial b s) x (fluxG i b s) sticker allowance :=
  (h.cost_G b s hx).mono (max_le
    (mul_le_of_le_one_left allowance_pos.le (pow_le_one₀ (norm_nonneg _) (Room.r_upper _)))
    slip_le)

/-- Paying for flux at area scale by the speed budget. -/
theorem scaled_G (sl : Slice i b s x m v) :
    Token (dial b s) x (fluxG i b s) sticker (‖r (point x)‖ ^ 2 * v) :=
  (h.cost_G b s sl.mem).mono (by trop [sl.floor, r_cost_lower (point x)])

theorem cost_transverse (sl : Slice i b s x m v) :
    Token (dial b s) x (transverse i b s) veer v := by
  apply Token.add
  · have t := (h.cost_hat b s symbol_mHat sl.mem).weaken sticker_le_veer le_rfl
    exact (t.mul (h.cost_current sl) veer_small).mono (one_mul _).le
  · have t := ((slot_inv_cost sl.mem sticker_nonneg).pow sticker_small 2).mul
      (h.cost_hat b s symbol_nHat sl.mem) sticker_small
    exact (t.mul (h.scaled_G sl) sticker_small).weaken sticker_le_veer
      (by rw [mul_one, inv_pow, inv_mul_cancel_left₀ (pow_pos (r_norm_pos _) _).ne'])

theorem gain_psi' (sl : Slice i b s x m v) :
    Token (dial b s) x (psi' i b s) (gain b) (weight (point x) * m * v) :=
  sl.here.D.mul_gain (h.cost_transverse sl)

theorem cost_corr' (sl : Slice i b s x m v) :
    Token (dial b s) x (corr' i b s) (tariff b) (weight (point x) * m * v) :=
  h.bar_gain song_psi' sl (fun _ => h.gain_psi')

end Legal

theorem due_psi' : Due 1 psi' where
  toSong := song_psi'
  degree := by decide
  token h _ _ _ _ _ sl := by
    rw [pow_one]
    exact (h.gain_psi' sl).weaken (gain_tariff _) le_rfl

namespace Legal

variable (h : Legal slow red i)
include h

theorem cost_psi (b s) (hx : x ∈ plain.dom) :
    Token (dial b s) x (psi i b s) sticker (weight (point x) * slip) :=
  (due_psi'.inc h b s hx).mono (slip_charge _)

theorem inc_corr (b s) (hx : x ∈ plain.dom) :
    Token (dial b s) x (corr i b s - sing i.trace.1) sticker (weight (point x) * slip) := by
  rw [corr, add_sub_cancel_left]
  exact (due_psi'.bar_inc h b s hx).mono (slip_charge _)

theorem cost_corr (b s) (hx : x ∈ plain.dom) :
    Token (dial b s) x (corr i b s) sticker allowance := by
  rw [← sub_add_cancel (corr i b s) (sing i.trace.1)]
  exact ((h.inc_corr b s hx).mono ((slip_charge' _).trans slip_le)).add
    (.sing hx sticker_nonneg
      ((TrigonometricField.norm_apply_le ..).trans (trace_tan h.trial).norm_le))

/-! ## Coefficients -/

theorem cost_bias (b s) (hx : x ∈ plain.dom) :
    Token (dial b s) x (bias i b s) sticker allowance :=
  (h.cost_corr b s hx).sub
    (((h.cost_hat b s symbol_mHat hx).mul (h.small_G b s hx) sticker_small).mono (one_mul _).le)

theorem cost_newB (b s) (hx : x ∈ plain.dom) :
    Token (dial b s) x (newB i b s) sticker allowance :=
  (h.cost_drift b s hx).add
    (((h.cost_one_A b s hx).mul (h.cost_bias b s hx) sticker_small).mono (one_mul _).le)

theorem cost_hat' (hf : Symbol f) (sl : Slice i b s x m v) :
    Token (dial b s) x (hat' f i b s) (tariff b)
      ((‖r (point x)‖ ^ 2)⁻¹ * (weight (point x) * m)) := by
  have hd := sl.here.D.weaken (gain_tariff b) le_rfl
  have dz : Token (dial b s) x (bar density i b s) (tariff b) (weight (point x) * m) := by
    rw [← mul_one (weight (point x) * m)]
    exact h.bar_gain due_density.toSong sl (by intro _ sv; rw [mul_one]; exact sv.here.D)
  rw [← inv_pow]
  refine mul_st ((slot_inv_cost sl.mem sticker_nonneg).pow sticker_small 2) ?_
  exact ((mul_st (h.cost_hat b s (symbol_dy hf) sl.mem) hd).add
    (mul_st (h.cost_hat b s (symbol_dz hf) sl.mem) dz)).mono (one_mul _).le

theorem scaled_hat' (hf : Symbol f) (sl : Slice i b s x m v) :
    Token (dial b s) x (sing radius ^ 2 * hat' f i b s) (tariff b) (weight (point x) * m) :=
  (mul_st ((slot_radius_cost sl.mem sticker_nonneg).pow sticker_small 2)
    (h.cost_hat' hf sl)).mono (mul_inv_cancel_left₀ (pow_pos (r_norm_pos _) _).ne' _).le

theorem cost_newA' (sl : Slice i b s x m v) :
    Token (dial b s) x (newA' i b s) (tariff b) (weight (point x) * m) :=
  h.scaled_hat' symbol_aHat sl

theorem cost_bias' (sl : Slice i b s x m v) :
    Token (dial b s) x (bias' i b s) (tariff b) (weight (point x) * m * v) := by
  apply (h.cost_corr' sl).sub
  apply Token.add
  · refine (mul_ts (h.cost_hat' symbol_mHat sl) (h.scaled_G sl)).mono ?_
    rw [mul_mul_mul_comm, inv_mul_cancel₀ (pow_pos (r_norm_pos _) _).ne', one_mul]
  · exact (mul_st (h.cost_hat b s symbol_mHat sl.mem) (due_fluxG'.token h sl)).mono
      (by rw [one_mul, pow_one])

theorem cost_newB' (sl : Slice i b s x m v) :
    Token (dial b s) x (newB' i b s) (tariff b) (weight (point x) * m * v) := by
  have nn := mul_nonneg (weight_pos (point x)).le sl.pos.le
  apply ((h.scaled_hat' symbol_vHat sl).mono (le_mul_of_one_le_right nn sl.one_le)).add
  have bias_v := (h.cost_bias b s sl.mem).mono (allowance_small.trans sl.one_le)
  exact (mul_ts (h.cost_newA' sl) bias_v).add
    ((mul_st (h.cost_one_A b s sl.mem) (h.cost_bias' sl)).mono (one_mul _).le)

theorem cost_radius (b s) (hx : x ∈ plain.dom) :
    Token (dial b s) x (radiusNow i b s) sticker 1 :=
  (((slot_radius_cost hx sticker_nonneg).mono (Room.r_upper _)).mul
    (h.cost_hat b s symbol_rHat hx) sticker_small).mono (one_mul _).le

omit [Wind] [Room] [Meter] [MeterLaw] [RiffLaw] in
theorem cost_stress (b s) (hx : x ∈ plain.dom) :
    Token (dial b s) x (stress i b s) sticker (scalePowerNorm (-90)) :=
  ((Token.call hx sticker_nonneg ((TrigonometricField.norm_apply_le ..).trans
    (PlayPrice.thread_le _ _))).smul _).mono (by rw [mul_one]; exact PlayPrice.stress h.valid)

end Legal

theorem due_newA' : Due 0 newA' where
  toSong := song_newA'
  degree := Nat.zero_le _
  token h _ _ _ _ _ sl := by rw [pow_zero, mul_one]; exact h.cost_newA' sl

theorem due_newB' : Due 1 newB' where
  toSong := song_newB'
  degree := by decide
  token h _ _ _ _ _ sl := by rw [pow_one]; exact h.cost_newB' sl

theorem due_raw : Due 2 raw where
  toSong := song_raw
  degree := le_rfl
  token h _ _ _ _ _ sl :=
    (((mul_tv (h.cost_newA' sl) (sl.here.u.pow veer_small 2)).smul (1 / 2)).mono
      (by rw [col_half_norm, one_mul]) |>.add
      ((mul_tv (h.cost_newB' sl) sl.here.u).mono (by rw [pow_two, mul_assoc]))).neg

theorem due_source : Due 2 source where
  toSong := song_source
  degree := le_rfl
  token h b s x _ _ sl := by
    have hr := mul_st (slot_radius_cost sl.mem sticker_nonneg) (h.cost_hat' symbol_rHat sl)
    apply (due_raw.token h sl).sub
    exact (mul_ts hr (h.cost_stress b s sl.mem)).mono
      (by trop [sl.one_le, sl.pos, r_cost_lower (point x), weight_pos (point x)])

theorem Legal.cost_newI (h : Legal slow red i) (b s) (hx : x ∈ plain.dom) :
    Token (dial b s) x (newI i b s) sticker allowance := by
  refine ((due_source.inc h b s hx).mono ?_).add
    (((h.cost_radius b s hx).mul (h.cost_stress b s hx) sticker_small).mono (by trop []))
  trop [weight_le (point x)]

end Budget

section Lock

/-!
## The through fixed point

Paper II A4.7+ and A6. This is inside the vacuum iteration, so the
inner velocity traces are inputs. Updating the Hamiltonian
coefficients with those inputs strictly pays for itself. The iteration
also preserves seam matching and identicality on fronts.
-/

open scoped Pointwise

/-! ### Closed conditions and the drafts box -/

variable [Scale]

private abbrev slack := ns (-0.001)
private theorem slack_nz : slack ≠ 0 := (cpowN_pos _).ne'
private theorem slack_small : ‖slack‖ < 1 := by trop []

variable [Params] [FarApart] {slow red : Bool}

private theorem front_closed : IsClosed {p : Staff × Staff | SameFront p.1 p.2} := by
  simp only [SameFront, ofPred_forall]
  refine isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_iInter fun s => ?_
  have e : Continuous (fun a : Staff => a b s) := (continuous_apply _).comp (continuous_apply _)
  exact isClosed_eq (e.comp continuous_fst) (e.comp continuous_snd)

section
variable [Choir]

private theorem seam_closed {F G} (hk : Kiss F G) :
    IsClosed {a : Staff | SeamCo F G (F.pick a) (G.pick a)} := by
  have cf (F : Face) : Continuous (fun a : Staff => F.pick a) :=
    (continuous_apply _).comp (continuous_apply _)
  have step (p : Coeff → Echo) (hp : Continuous p) :
      IsClosed {a : Staff | Seam F G (p (F.pick a)) (p (G.pick a))} := by
    simp only [Seam.cut_iff hk, ofPred_forall]
    exact isClosed_iInter fun e => isClosed_iInter fun _ =>
      isClosed_eq ((F.cut e).continuous.comp (hp.comp (cf F)))
        ((G.cut e).continuous.comp (hp.comp (cf G)))
  exact (step _ continuous_fst).inter
    ((step _ continuous_snd.fst).inter (step _ continuous_snd.snd))

end

variable [MovingLoop] [Wind] [Room]

private def pen (slow : Bool) (d : Dial) : Set Echo :=
  {f | Voice slow d f ∧ ∀ x ∈ plain.dom, Token d x f sticker ceiling}

private theorem pen_box (d : Dial) : IsBox (pen slow d) where
  zero := ⟨.zero, fun _ hx => (Token.zero hx sticker_nonneg).mono (Real.exp_nonneg _)⟩
  add _ _ h k := ⟨h.1.add k.1, fun x hx => (h.2 x hx).add (k.2 x hx)⟩
  smul _ _ ha h := ⟨h.1.smul _, fun x hx => ((h.2 x hx).smul _).mono
    (mul_le_of_le_one_left (Real.exp_nonneg _) ha)⟩
  isClosed := by
    unfold pen
    rw [ofPred_and]
    simp only [ofPred_forall]
    exact isClosed_voice.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      d.isClosed_token ..)
  isBounded := (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨ceiling, fun _ h => mem_closedBall_zero_iff.mpr
      (d.norm_le fun x hx => (h.2 x hx).at_small sticker_small)⟩

omit [Wind] [Room] in
private theorem prepared {d : Dial} {h : Coeff} :
    Draft slow d h ↔ h ∈ pen slow d ×ˢ pen slow d ×ˢ pen slow d := by
  constructor
  · intro k
    exact ⟨⟨k.voice.1, fun _ hx => (k.cost _ hx).1⟩,
      ⟨k.voice.2.1, fun _ hx => (k.cost _ hx).2.1⟩,
      ⟨k.voice.2.2, fun _ hx => (k.cost _ hx).2.2⟩⟩
  · rintro ⟨m, n, o⟩
    exact ⟨⟨m.1, n.1, o.1⟩, fun _ hx => ⟨m.2 _ hx, n.2 _ hx, o.2 _ hx⟩⟩

private theorem draft_box (slow d) : IsBox {h | Draft slow d h} := by
  simp only [prepared, ofPred_mem_eq]
  exact (pen_box d).prod ((pen_box d).prod (pen_box d))

variable [Choir]

private def drafts (slow : Bool) : Set Staff :=
  {a | ∀ b s, Draft slow (dial b s) (a b s)}

private theorem box (slow) : IsBox (drafts slow) :=
  IsBox.pi' fun _ => IsBox.pi' fun _ => draft_box ..

/-! ### Iteration -/

variable [Protocol] [Play] [Riff] [Meter] [MeterLaw] [PlayPrice] [RiffLaw]

structure Fixed (slow red : Bool) (i : Input) : Prop extends Legal slow red i where
  staff : i.staff = update i
  seam {F G} : Kiss F G → SeamCo F G (F.pick i.staff) (G.pick i.staff)

def retune (p : Load × Trace) (a : Staff) :=
  update ⟨p.1, p.2, a⟩

def locked (l : Load) (t : Trace) : Input where
  load := l
  trace := t
  staff := boxLimit (retune (l, t))

private theorem safe {i : Input} (h : Legal slow red i) :
    update i ∈ slack • drafts slow := by
  refine ⟨slack⁻¹ • update i, ?_, smul_inv_smul₀ slack_nz _⟩
  intro b s
  have ok {f : Line} (hf : Song f)
      (hc : ∀ x ∈ plain.dom, Token (dial b s) x (f i b s) sticker allowance) :
      slack⁻¹ • f i b s ∈ pen slow (dial b s) :=
    ⟨(hf.voice h b s).smul _, fun x hx => ((hc x hx).smul _).mono (by trop [])⟩
  exact prepared.mpr
    ⟨ok song_newA (fun _ => h.cost_newA b s), ok song_newB (fun _ => h.cost_newB b s),
      ok song_newI (fun _ => h.cost_newI b s)⟩

private def inputs (slow red : Bool) : Set (Load × Trace) :=
  {p | Valid slow red p.1 ∧ Trial slow p.2}

private theorem strict {p} (hp : p ∈ inputs slow red) {a} (ha : a ∈ drafts slow) :
    retune p a ∈ slack • drafts slow :=
  safe ⟨hp.1, hp.2, ha⟩

private theorem inside {p} (hp : p ∈ inputs slow red) (n) :
    (retune p)^[n] 0 ∈ drafts slow := by
  induction n with
  | zero => exact (box slow).zero
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (box slow).smul_subset slack_small.le (strict hp ih)

private theorem rig :
    RigOn (Function.uncurry retune) (inputs slow red ×ˢ drafts slow) := by
  intro p dp hp
  have cv : Curve slow red (fun z => ⟨(p z).1.1, (p z).1.2, (p z).2⟩) :=
    ⟨fun z hz => ⟨(hp z hz).1.1, (hp z hz).1.2, (hp z hz).2⟩, dp.fst.fst, dp.fst.snd, dp.snd⟩
  exact Disc.pi fun b => Disc.pi fun s =>
    (song_newA.disc cv b s).prodMk ((song_newB.disc cv b s).prodMk (song_newI.disc cv b s))

private theorem solved (slow red) :
    RigOn (fun p => (locked p.1 p.2).staff) (inputs slow red) ∧
    ∀ p ∈ inputs slow red, Legal slow red (locked p.1 p.2) ∧
      (locked p.1 p.2).staff = update (locked p.1 p.2) ∧
      Tendsto (fun n => (retune p)^[n] 0) atTop (𝓝 (locked p.1 p.2).staff) := by
  have hb := box slow
  obtain ⟨r, h⟩ := hb.boxLimit_spec retune (rig (red := red)) slack_small
    (fun _ hp _ ha => strict hp ha)
  exact ⟨r, fun p hp => ⟨⟨hp.1, hp.2, hb.smul_subset slack_small.le (h p hp).1⟩,
    (h p hp).2.1.symm, (h p hp).2.2 _ hb.zero⟩⟩

theorem curve_locked {l : 𝓡 → Load} {t : 𝓡 → Trace} (dl : Disc l) (dt : Disc t)
    (hl : ∀ z, ‖z‖ < 1 → Valid slow red (l z)) (ht : ∀ z, ‖z‖ < 1 → Trial slow (t z)) :
    Curve slow red (fun z => locked (l z) (t z)) := by
  have d := (solved slow red).1 (dl.prodMk dt) (fun z hz => ⟨hl z hz, ht z hz⟩)
  exact ⟨fun z hz => ((solved slow red).2 (l z, t z) ⟨hl z hz, ht z hz⟩).1, dl, dt, d⟩

variable {l l' : Load} {t : Trace}

theorem fixed_locked (v : Valid slow red l) (h : Trial slow t) :
    Fixed slow red (locked l t) := by
  have hp : (l, t) ∈ inputs slow red := ⟨v, h⟩
  obtain ⟨legal, eq, lim⟩ := (solved slow red).2 (l, t) hp
  refine ⟨legal, eq, fun {F G} hk => (seam_closed hk).mem_of_tendsto lim ?_⟩
  refine Eventually.of_forall fun n => ?_
  induction n with
  | zero =>
    have z : Seam F G 0 0 := (Seam.cut_iff hk).mpr fun _ _ => by simp only [map_zero]
    exact ⟨z, z, z⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hi : Legal slow red ⟨l, t, (retune (l, t))^[n] 0⟩ := ⟨v, h, inside hp n⟩
    exact ⟨song_newA.seam hi hk ih, song_newB.seam hi hk ih, song_newI.seam hi hk ih⟩

private theorem front_update {i j : Input} (h : Linked i j) :
    SameFront (update i) (update j) := by
  intro b hb s
  rw [update, update, song_newA.front h b hb, song_newB.front h b hb, song_newI.front h b hb]

theorem link_locked (v : Valid slow red l) (v' : Valid slow red l') (h : Trial slow t)
    (e : l.1 = l'.1) (g : SameFront l.2 l'.2) : Linked (locked l t) (locked l' t) := by
  have lim := ((solved slow red).2 (l, t) ⟨v, h⟩).2.2
  have lim' := ((solved slow red).2 (l', t) ⟨v', h⟩).2.2
  refine ⟨e, g, Eq.refl t, front_closed.mem_of_tendsto (lim.prodMk_nhds lim') ?_⟩
  refine Eventually.of_forall fun n => ?_
  change SameFront ((retune (l, t))^[n] 0) ((retune (l', t))^[n] 0)
  induction n with
  | zero =>
    -- Rewrite the two iterates first; using defeq here is expensive for kernel replay.
    simp only [Function.iterate_zero_apply]
    exact fun _ _ _ => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', retune, retune]
    exact front_update ⟨e, g, Eq.refl t, ih⟩

namespace Fixed

variable {i : Input} (h : Fixed slow red i)
include h

section
omit [Room] [MeterLaw] [PlayPrice] [RiffLaw]

theorem a (b s) : (i.staff b s).a = newA i b s := by rw [h.staff]; rfl
theorem b (b s) : (i.staff b s).b = newB i b s := by rw [h.staff]; rfl

end

theorem seams {F G} (hk : Kiss F G) :
    SeamReel F G (F.pick (reels i)) (G.pick (reels i)) :=
  ⟨h.seam hk, h.seam_notes hk (h.seam hk),
    song_y.seam h.toLegal hk (h.seam hk),
    song_z.seam h.toLegal hk (h.seam hk),
    song_fluxG.seam h.toLegal hk (h.seam hk),
    song_psi.seam h.toLegal hk (h.seam hk),
    song_corr.seam h.toLegal hk (h.seam hk)⟩

end Fixed

theorem Linked.reels {i j : Input} (h : Linked i j) : SameFront (reels i) (reels j) := by
  intro b hb s
  rw [Drive.reels, Drive.reels, h.staff b hb, h.notes b hb, song_y.front h b hb,
    song_z.front h b hb, song_fluxG.front h b hb, song_psi.front h b hb, song_corr.front h b hb]

theorem Curve.reels {p} (h : Curve slow red p) (b s) : Reel.Disc (fun z => reels (p z) b s) :=
  ⟨h.triple b s, h.notes b s, song_y.disc h b s, song_z.disc h b s,
    song_fluxG.disc h b s, song_psi.disc h b s, song_corr.disc h b s⟩

end Lock

end HarmonicTransfer.LayerCharging.Drive

end

end OAI.MathematicalPhysics.NavierStokes
