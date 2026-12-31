module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.BeaconRegistration.SensingAnchor
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.BeaconRegistration.SensingPlayback
import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.Decode.Velocity

/-!
# The periscope: from null observations to weak recovery

Paper IV. We already have reduction to an aperture lamp, and
analyzed playback through a mixed transcript. Now:

* With null observations, get the weak estimate on the aperture,
  then continue projecting to hear both parts of the mixed jet.
* On the regular part, apply beacon and anchoring.
* On the exterior part, recover shell readings of the emitted
  probe (to test viscosity).

The result is a `Periscope`, for the final viscosity probes.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.BeaconRegistration
open Analysis.AsymptoticField StableCascade FrameRegistration SensingAperture TwoRegionControl VJet
open Set
open scoped FastNormed FastVector FastRealJet FastCol FastMatrix FastVJet
open scoped Matrix Matrix.Norms.Elementwise Topology

/-! ## From aperture samples to hearing -/

section

open Transcript RotatingShear RotatingShear.Decode

variable [Scale] [p : Params]

section Gauge

/-- Match the gauge conventions and axes in `Decode` with the slot
versions in `Dossier`. Note the sign in the time gauge (`gauge_q`). -/
def resolveGauge (G : Gauge) : Compass where
  θ := ((-(G.g 4) / 2, -(G.g 5)), (G.g 0 + G.g 4 / 2, ![G.g 1, -G.g 3, G.g 2]), 0)
  T t := ferry (G.T t)

lemma gauge_q (G : Gauge) (t) : (resolveGauge G).q t = - G.g.age t := by
  change 2 * (-(G.g 4) / 2) * t + -(G.g 5) = _
  rw [Generator.age]
  ring

lemma gauge_rate (G : Gauge) : (resolveGauge G).rate = - G.g 4 := by
  change 2 * (-(G.g 4) / 2) = _
  ring

lemma gauge_read (G : Gauge) (t v) :
    ferry (G.g.mat *ᵥ v) = swivel ((resolveGauge G).frame t) *ᵥ ferry v := by
  have e : (resolveGauge G).θ.ell = G.g 0 := by
    change -(G.g 4) / 2 + (G.g 0 + G.g 4 / 2) = _
    ring
  have k : axesᵀ * G.g.mat = swivel ((resolveGauge G).frame t) * axesᵀ := by
    simp only [swivel, Compass.frame, poseOf, e]
    rw [Matrix.eta_fin_three (crossHat _), transpose_axes]
    simp [Generator.mat, add_mul, crossHat, resolveGauge, Θ.spin]
  rw [ferry_apply, ferry_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, k, Matrix.mulVec_mulVec]

variable [FarApart] {G : Gauge} {s : Stops}

lemma gauge_T' (h : GaugeBound a (win s) G) (t) :
    ferry (G.T' t) = (resolveGauge G).T' t :=
  (((h.reg.regAt Filter.univ_mem).cdat _).clm ferry).eqn.symm

lemma fair (h : GaugeBound a (win s) G) :
    (resolveGauge G).Fair s where
  shape := by
    dsimp [resolveGauge]
    have k (i) : ‖G.g i‖ ≤ ‖G.g‖ := norm_le_pi_norm _ _
    have e : ‖![G.g 1, -G.g 3, G.g 2]‖ ≤ ‖G.g‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      fin_cases i <;> simp <;> apply k
    trop [e, h.linear, k 4, k 5, k 0]
  reg := h.reg.clm ferry
  position i t ht := by
    change ‖ferry _‖ ≤ _
    rw [ferry_norm]
    trop [h.offset i t ht]
  velocity i t ht := by
    rw [← gauge_T' h, ferry_norm]
    trop [h.rate i t ht]

end Gauge

variable [FarApart] [Capacity] {l : Lease} {ε : ℝ} {g : Lamp} {G : Gauge}

def returning (e : Scene) (g : Lamp) (G : Gauge) (t y) :=
  ferry (corrected g.motion e.r g.fields t y - response g.fields G t y)

section Capture

variable {e : Scene}

def cap (e : Scene) (g : Lamp) : Capture where
  window := win e.stops
  r := e.r
  pilot := g.pilot
  fields := g.fields

lemma valid (w : Works e l ε g) : Valid a g.motion (cap e g) where
  strong := by
    change _ ≤ 1.18 * vp
    tfast
  ordered i := by
    cases i
    · exact le_rfl
    · change 0.78 * p.B 900 ≤ 1.18 * vp
      tfast
  window := w.window
  pilot := w.pilot
  fields := w.kinematics

lemma receipt {i x} (read : Read g.motion G (cap e g) i x) :
    Weak (win e.stops i) (fun t => returning e g G t (g.motion.F t x)) (fine i 0.988) := by
  have n : ‖ferry‖ ≤ ‖rSide‖ :=
    ferry.opNorm_le_bound (norm_nonneg _) fun v => (ferry_norm v).le
  refine (Weak.lin read (Lin.of_clm ferry)).mono ?_
  change _ * fine i 0.99 ≤ _
  trop [n, room_below i]

end Capture

def grid (g : Lamp) : Grid where
  R t := axesᵀ * g.rotation t
  jitter := g.jitter

section Strip

omit [Capacity] in
lemma in_frame {x} (hx : x ∈ plane) : stripWidth • x ∈ a.core := by
  refine ⟨?_, ?_⟩
  · trop [hx.1]
  · rw [Pi.smul_apply, hx.2, smul_zero, norm_zero]
    exact Real.exp_nonneg _

lemma position {e} (w : Works e l ε g) (t x) :
    (grid g).z x t = rSide⁻¹ • ferry (g.motion.F t (stripWidth • x)) := by
  rw [← ferry_out, Assembly.ofSide_abs, inv_smul_smul₀ (by tfast)]
  change asymptoticUnitVec 2 + stripWidth • ((axesᵀ * g.rotation t) *ᵥ
    (x + (stripWidth⁻¹ • ((g.rotation t)ᵀ *ᵥ _) - x))) = _
  rw [add_sub_cancel, Matrix.mulVec_smul, smul_inv_smul₀ (by tfast), Matrix.mulVec_mulVec,
    mul_assoc, w.orthogonal, mul_one]
  rfl

end Strip

variable [Scheme] [Beacon] [Sized] [HarmCol] [HarmColShift] [HarmGauge]
variable {u : Transcript} {r : Dossier} {z : Altimeter}

/-- Exact change of gauge for correction terms in the nominal model. -/
lemma return_eq (h : u.Apt r)
    (w : Works (u.scene r z) l ε g) (b : GaugeBound a (win r.s) G)
    {i t} (ht : t ∈ (win r.s i).span) {y} (hy : out y ∈ SensingAperture.inner) :
    returning (u.scene r z) g G t y = ferry (g.fields.U t y) +
      listen (u.adjustment r (resolveGauge G) t) (ferry y) := by
  obtain ⟨m, s, k⟩ := playback_model h w ht hy
  rw [returning, corrected, response]
  simp only [map_add, map_sub, map_smul]
  rw [k, map_add, gauge_read G t, gauge_read G t, gauge_T' b, m, s]
  have f : ferry (G.T t) = ((resolveGauge G).frame t).2.2 := rfl
  have c : g.motion.clock t = r.rate t := ((w.window i).clock t ht).symm
  have d : (u.scene r z).r t = r.age t := rfl
  conv_rhs =>
    rw [← listener_apply, adjustment, map_sub, map_add, map_smul, map_smul]
    simp only [listener_apply, listen_promote]
    rw [listen_drift _ _ _ (ferry_wing hy), swing, gauge_q, gauge_rate,
      sub_smul, sub_smul, neg_smul, neg_smul]
  rw [f, c, d]
  abel

variable [Score] [Tests.Cuts] [Registry]

/-- Return the weak estimate for corrected minus gauge response
as a weak estimate for the mixed jet heard along the path. -/
lemma playback_read (hr : r.Sound) (h : u.Apt r) (f : r.Facing z)
    (w : Works (u.scene r z) l ε g) (b : GaugeBound a (win r.s) G)
    {i x} (hx : x ∈ a.core) (read : Read g.motion G (cap (u.scene r z) g) i x) :
    Weak (win r.s i)
      (fun t => listen (u.mix r g (resolveGauge G) t) (ferry (g.motion.F t x))) (fine i 0.988) := by
  let P t := listen (u.mix r g (resolveGauge G) t) (ferry (g.motion.F t x))
  let R t := returning (u.scene r z) g G t (g.motion.F t x)
  have e {t} (ht : t ∈ (win r.s i).span) :=
    w.offsets t (span_times _ _ ht) x (a.core_subset_domain hx)
  have nF : NearlyInternalOn (fun t => ferry (g.motion.F t x)) (win r.s i).span :=
    (w.controls.regular_F.ni.after (NearlyInternalOn.id.prod (.const x))).clm ferry
  have n : NearlyInternalOn P (win r.s i).span := by
    have m := (listen_joint _).ni.comp ((mix_ni h w (fair b) i).prod nF)
    exact m (fun t ht => show _ ∧ ferry (g.motion.F t x) ∈ wing from ⟨trivial, ferry_wing (e ht)⟩)
  have k : Weak (win r.s i) R (fine i 0.988) := receipt read
  have q : Weak (win r.s i) (fun t => P t - R t) (fine i 0.988) := by
    refine Weak.of_bound (n.sub k.ni) ?_
    intro t ht
    have v := playback_probe hr h f w (span_times _ _ ht) (e ht)
    rw [ferry_out, loc_out] at v
    unfold P R
    rw [return_eq h w b ht (e ht), mix, ← listener_apply, map_add, listener_apply,
      listener_apply, add_sub_add_right_eq_sub]
    exact v.trans (by trop [room_above i])
  simpa only [sub_add_cancel, max_self] using q.add k

variable [Propagation] [Beacon.Price] [Score.Valid]

/-- This now gives weak readings on the whole jittered grid. The
propagation theorem pulls out both regular and exterior coefficients.
See `heard_of_scan`; temporal smoothing drops out. -/
lemma decipher (hr : r.Sound) (h : u.Apt r) (f : r.Facing z)
    (w : Works (u.scene r z) l ε g) {v p₀} (n : MaterialKernel.NullSignal a g.motion v p₀) :
    ∃ c, ∀ i, u.Hears r c i := by
  obtain ⟨G, b, read⟩ := samples w.controls (valid w) n
  change GaugeBound a (win r.s) G at b
  refine ⟨_, fun i => heard_of_scan (grid := grid g) hr h w (fair b) ?_⟩
  refine ⟨mix_ni h w (fair b) i, fun _ => mix_cost hr h w (fair b),
    ?_, ?_, fun x hx => w.jitter i x hx.1 hx.2, ?_⟩
  · intro t
    dsimp [grid]
    rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc (g.rotation t),
      w.orthogonal, one_mul, Matrix.transpose_transpose, axes_ortho]
  · exact ((Band.const _).matMul (w.rotation i)).mono (by simp)
  · intro x hx
    have hi := in_frame hx
    refine (playback_read hr h f w b hi (read i _ hi)).congr ?_
    intro t _
    dsimp only
    rw [position w, shrink_listen]

end

/-!
## Unwinding the transcript

Regular jet: return to Main resolution and ideal nominal pulse. Apply
the beacon and translation elimination.

Exterior jet: on the short reading window, actual clock and placement
in the effective probe **match the gauging** to excellent accuracy,
except translation which matches only weakly. Subtracting the
translational term (acting on a *slow* nominal field), read off a tiny
weak extension of the probe signal.
-/

namespace Transcript

open Hyper

variable [Scale] [p : Params] [FarApart]

lemma session (s : Stops) {t} (ht : t ∈ row) :
    t ∈ colRange (win s false).span ∧ 0.128 ≤ t.col := by
  have h := col_box (projectsTo_ofScientific ..) (projectsTo_ofScientific ..) (Ioo_subset_Icc_self ht)
  rw [span]
  exact ⟨colRange_sub (Icc_subset_Icc (by norm_num [start]) (s.le_stop _)) h,
    le_trans (by norm_num) h.2.1⟩

/-! ### Regular part -/

variable [Beacon] [Capacity] [Scheme] [Score]
variable {c : Compass} {u : Transcript} {r : Dossier} {i : Bool} (m : u.Hears r c i)

/-- Re-normalize the regular part at Main resolution. -/
def narrow (u : Transcript) (r : Dossier) (c : Compass) (t : Tm) :=
  resize ((u.variation r t + u.adjustment r c t.col).1)

include m in
lemma narrow_soft [HarmColShift] : Soft (win r.s i) (narrow u r c) (fine i 0.977) := by
  have h := m.weak.contract (ContinuousLinearMap.norm_fst_le ..)
  apply (h.contract (norm_cscale_le_one (r := rm / rSide) (by tfast) _)).congr
  intro t _
  unfold narrow resize
  change cscale _ (cscale (rSide / Rc) (u.variation r t + u.adjustment r c t.col).1) = _
  rw [cscale_cscale, mul_comm, div_mul_div_cancel₀ (by tfast)]

variable [NominalLaunch.Main] [BufferedCylinder.Signal] [FrameRegistration.Anchor] [Anchor.Foreshadow]

include m in
lemma channel_residual : Channel (win r.s i).span (residual r c) := by
  have pose := (m.toFair.regular_frame.ni.clm (atRadius rm)).bilinear thin_regular.ni cgen
  have boost := m.toFair.reg'.ni.clm (cconstant (p.K 1070))
  have clock := c.regular_q.ni.smul thin'_regular.ni
  have rate := (NearlyInternalOn.const c.rate).smul thin_regular.ni
  exact ((channel _).clm resize).sub (Channel.curve (((pose.add boost).sub clock).sub rate).onSet)

variable [HarmColShift] [Tone] [Tests.Cuts] [Registry]
variable [HarmCol] [HarmColRecovery] [HarmGauge]
variable [Beacon.Price] [Tethered]

include m in
/-- Now replace both nominal inputs (`Score.H` and `broad`) and
their derivatives by the ideal (`thin`). This cancels `r`'s gauging
and leaves just `c`'s gauging on the probe. -/
theorem Hears.recognized (hr : r.Sound) : Match r c i := by
  refine ⟨m.toFair,
    (narrow_soft m).transfer (by trop [room_below i]) (channel_residual m) ?_⟩
  intro t ht
  let x := t.col
  let ph := resize (Score.H t) - thin x
  let qh := resize (Score.H' t) - thin' x
  let pb := resize (broad x) - thin x
  let qb := resize (broad' x) - thin' x
  have e : narrow u r c t - residual r c t =
      r.age x • qh + r.rate x • ph +
      (c.q x - r.age x) • qb + (c.rate - r.rate x) • pb -
        cgen (atRadius rm (c.frame x)) pb := by
    simp only [x, ph, qh, pb, qb, narrow, residual,
      variation, adjustment, Dossier.regular, drift, promote,
      model, slope, image, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, map_add, map_sub, map_smul,
      atRadius_apply, resize_gen, resize_const, smul_sub, sub_smul]
    simp only [Compass.frame, poseOf]
    abel
  have xw : x ∈ (win r.s i).span := ht.2
  have xt := span_times _ _ xw
  have h₁ : ‖ph‖ ≤ _ := Tone.tone t (colRange_sub span_read ht)
  have h₂ : ‖qh‖ ≤ _ := Tethered.fine' _ _ _ ht
  have b₁ : ‖pb‖ ≤ _ := Tethered.skim x (span_read xw)
  have b₂ : ‖qb‖ ≤ _ := Tethered.skim' _ _ _ xw
  rw [norm_sub_rev, e]
  trop [room_above i, h₁, h₂, b₁, b₂, hr.age xt, hr.rate xt, m.toFair.frame xw, m.toFair.rate,
    m.toFair.clock xw, norm_cgen (p.K 1070)]

/-! ### Exterior part -/

/-- An extension of the would-be exterior jet of the variations.
Subtract pure translation acting on the smooth echo. On the session
there is full clock gauging; we will be able to neglect what remains
of the gauging, by beacon recognition. -/
def whisper (u : Transcript) (r : Dossier) (c : Compass) (t : Tm) :=
  (u.adjusted r c t).2 -
    reel (cgenOut (pureShift innerRing (gap r c t)) (u.echo t.col))

variable [Anchor.Afford] [Registry.Law]
variable [NominalLaunch.Insignia] [NominalLaunch.Embossed] [BufferedCylinder.SignalOK] [Trill]

include m in
lemma weak_whisper (hr : r.Sound) (a : u.Apt r) :
    Soft (win r.s i) (whisper u r c) (fine i 0.969) := by
  have h := ((m.recognized hr).position_error hr).clm (pureShift innerRing)
  have k := h.bilinear cgenOut a.reg (fun t ht => a.jet _ t (span_buffer _ _ ht))
  refine ((m.weak.contract (ContinuousLinearMap.norm_snd_le ..)).sub
    (k.contract (norm_reel _))).mono ?_
  trop [norm_cgenOut (p.K 1070), room_below i]

omit [Anchor.Afford] [Registry.Law] in
/-- On the session this extension is indeed excellent. -/
lemma whisper_error (m : u.Hears r c false) (hr : r.Sound) (a : u.Apt r)
    {t} (ht : t ∈ row) :
    ‖whisper u r c t - reel (raise (u.probe t))‖ ≤ fine false 0.97 := by
  let x := t.col
  let z := atRadius innerRing (r.helm t)
  let diff := z - atRadius innerRing (c.frame x) - pureShift innerRing (gap r c t)
  have e : whisper u r c t - reel (raise (u.probe t)) =
      reel (cgenOut z (u.nominal t - u.echo x) + cgenOut diff (u.echo x) -
        (r.θ.q x - c.q x) • raise (u.echo' x) -
        (2 * r.θ.lam - c.rate) • raise (u.echo x)) := by
    unfold whisper adjusted
    change reel (u.variation r t + u.adjustment r c t.col).2 - _ - _ = _
    simp only [← map_sub]
    refine congrArg reel ?_
    obtain ⟨h, g⟩ := Ramp.full r.θ ((session r.s ht).2)
    simp only [variation, adjustment, promote, slope, drift, model, Prod.snd_add, Prod.snd_sub,
      Prod.smul_snd, diff, map_sub, sub_apply, x, z,
        Dossier.age, Dossier.rate, h, g, hr.row ht, sub_smul]
    abel
  have hw := (session r.s ht).1
  have xw : x ∈ (win r.s false).span := hw.2
  have xb := span_buffer _ _ xw
  have g := m.recognized hr
  have hz : ‖z‖ ≤ seed := by
    unfold z
    rw [← hr.row ht]
    trop [hr.pose, MCad.norm_apply_le r.pose t]
  have d : ‖diff‖ ≤ _ := g.frame_error t innerRing
  have n : ‖u.nominal t - u.echo x‖ ≤ _ := a.close false t ⟨hw.1, xb⟩
  rw [e]
  trop [d, hz, n, g.q_error xw, g.rate_error, (a.jet _ x xb).norm, a.echo'_bound xb,
    room_below false, norm_reel (p.K 1070 + 1), norm_cgenOut (p.K 1070),
    norm_ccut_le (p.K 1070) (p.K 1070 + 1)]

theorem decode (hr : r.Sound) (a : u.Apt r) (h : ∀ i, u.Hears r c i) :
    ShellMeasurement.Recovered r.k r.w := by
  apply recovered hr (fun i => (h i).recognized hr)
  intro x hx
  have hx' : ‖rSide⁻¹ • x‖ = 1 := by trop [hx]
  have norm : ‖couterL (d := p.K 1070 + 1) (rSide⁻¹ • x)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun j =>
      (cjet_couter_unit j hx').norm.trans_eq (one_mul _).symm
  have price : fine false 0.969 ≤ SensingAperture.V (-1.09) := by
    simp only [fine, gain, Bool.false_eq_true, ↓reduceIte]
    tfast
  have s := ((weak_whisper (h false) hr a).contract norm).mono price
  obtain ⟨v, hv⟩ := s.channel
  refine ⟨v, s.congr hv.symm, fun t ht => ?_⟩
  have hw := (session r.s ht).1
  rw [hv hw, ← sub_add_sub_cancel _ (couterL (rSide⁻¹ • x) (reel (raise (u.probe t))))]
  apply um_add
  · rw [← map_sub]
    trop [norm, whisper_error (h false) hr a ht, price, room_below false]
  · change ‖couter _ _ - _‖ ≤ _
    rw [outer_reel, outerWide, raise, couter_ccut _ (Nat.le_succ _), norm_sub_rev]
    exact (a.probe.accuracy _ (colRange_sub (span_times _ _) hw) _ hx).norm.trans (by tfast)

end Transcript

open Transcript RotatingShear RotatingShear.Decode

public theorem periscope [HarmCol] [HarmColShift] [HarmColOutgoing]
    [HarmFrame] [HarmColRecovery] [HarmGauge] :
    WStep (FarApart Propagation Trill
      Anchor.Afford Beacon.Price Score.Valid Registry.Law
      Sized NominalLaunch.Embossed BufferedCylinder.SignalOK
        Tone Tethered Anchor.Foreshadow Tests.Cuts)
      (: Periscope) := by
  filter_upwards with p
  intros
  apply launch
  intro r u z l ε g hr h f w _ _ n
  obtain ⟨c, heard⟩ := decipher hr h f w n
  exact decode hr h heard

end StableCascade.BeaconRegistration

end

end OAI.MathematicalPhysics.NavierStokes
