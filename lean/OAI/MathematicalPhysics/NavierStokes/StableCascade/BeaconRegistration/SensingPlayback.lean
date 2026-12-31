module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.BeaconRegistration.Resonance
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.FineTimeSmoothingOnClosedInterval

/-!
# Playing the dossier

We can now launch the aperture scene and obtain all bookings and lamp
data. The scene inputs use both levels of the expansion: rough tracking
of the prediction (during the whole motion), and the excellent mixed
jet with smooth proxy on the windows.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section

namespace StableCascade.BeaconRegistration
open ReturnCalibration (screen)
open Analysis.AsymptoticField StableCascade FrameRegistration SensingAperture TwoRegionControl VJet
open Set
open scoped FastNormed FastVector FastRealJet FastCol FastMatrix FastVJet
open scoped Matrix Matrix.Norms.Elementwise Topology
open Hyper

variable [Scale]

/-! ## Lighting up -/

section Light

open Scheme

variable [p : Params] [FarApart]

private lemma outer_nonzero {x} (hx : x ∈ wing) : innerRing⁻¹ • x ≠ 0 :=
  smul_ne_zero (by tfast) (norm_ne_zero_iff.mp (by rw [hx]; tfast))

namespace Transcript

/-- Exterior proxy expressed in CW aperture coordinates. -/
@[expose] def extra (u : Transcript) (t) := beneath (outerWide (u.echo t))

variable [Capacity] [Scheme] [Beacon]

@[expose] def scene (u : Transcript) (r : Dossier) (z : Altimeter) : Scene where
  toScript := draft
  stops := r.s
  U := z.velocity.primitive
  variation := z.variation.primitive
  r := r.age
  extra := u.extra

section

variable [Sized] [HarmColShift]

omit [Beacon] in
private lemma broadcast (t x) :
    stream draft.wave t x = beneath (evalWide (broad t)) x := by
  rw [stream, beneath, broad]
  rw [command, ← ceval_ccut _ Sized.le]
  rfl

lemma scene_model (u : Transcript) (r z t) :
    (u.scene r z).model t = beneath (listen (u.model t)) := by
  funext x
  change stream draft.wave t x + u.extra t x = _
  rw [broadcast, extra, beneath, beneath, ← smul_add]
  rfl

end

section

omit [Capacity] [Scheme] [Beacon]

variable [HarmCol] {u : Transcript} {r : Dossier}

private lemma extra_reg (h : u.Apt r) :
    RegularOn (Function.uncurry u.extra) (buffer r.s true ×ˢ room) := by
  refine (RegularOn.const _).smul (NearlyInternal.RegOn.couter (h.reg.after RegularOn.id.fst)
    ((RegularOn.const innerRing⁻¹).smul (regular_side.after RegularOn.id.snd)) ?_)
  exact fun _ hq => outer_nonzero (side_mem hq.2)

private lemma extra_jet (h : u.Apt r)
    (i) (t) (ht : t ∈ buffer r.s i) (x) (hx : x ∈ room) :
    JetBound ((win r.s i).dirs ×ˢ room) (Function.uncurry u.extra) (t, x) old := by
  let D := (win r.s i).dirs ×ˢ room
  have tJ := (h.jet i t ht).comp_fst (R := D) (p := (t, x)) (fun _ he => he.1)
  have xJ := (side_jet hx).comp_snd (R := D) (p := (t, x)) (fun _ he => he.2)
  exact ((JetBound.const rSide⁻¹).smul (outerWide_app tJ xJ (side_mem hx))).mono (by tfast)

end

end Transcript

variable [Score] {r : Dossier} {z : Altimeter}

open Score

private lemma base [Beacon] (f : r.Facing z) {t} (ht : t ∈ colRange times) {x} (hx : x ∈ room) :
    z.velocity x t = beneath (evalWide (H t)) x + beneath (screen r.f t) x := by
  rw [beneath, beneath, ← smul_add]
  change _ = _ • r.velocity _ _
  rw [f.base t ht x hx, inv_smul_smul₀ (by tfast)]

variable [Capacity] [Scheme] [Sized] [HarmCol] [HarmColShift]
  [NominalLaunch.Main] [BufferedCylinder.Signal] [Tethered]

private lemma broadcast_gap {t} (ht : t ∈ colRange times) {x} (hx : x ∈ room) :
    ‖beneath (evalWide (H t)) x - stream draft.wave t.col x‖ ≤ fleck := by
  let y := rSide⁻¹ • ofSide x
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul, norm_inv, side_mem hx, inv_mul_cancel₀ (by tfast)]
  have b := Tethered.wide t ht
  have e : evalWide (H t) (ofSide x) - evalWide (broad t.col) (ofSide x) =
      ceval (onDeck (H t - broad t.col)) y := by
    unfold y
    rw [← eval_onDeck, ← eval_onDeck, map_sub, ceval_sub]
  rw [Transcript.broadcast, beneath, beneath, ← smul_sub, e]
  trop [b, (cjet_ceval_unit (onDeck (H t - broad t.col)) hy.le).norm]

variable [Beacon]

private lemma tracking (f : r.Facing z) (h : Luff (screen r.f)) :
    Agrees times z.velocity.primitive draft.predicted (SensingAperture.V (-0.93)) := by
  refine Dial.agrees ordConnected_Icc
    (fun x hx => Sized.sound.joint.app .id (.const x) (fun _ ht => ⟨ht, hx⟩)) ?_
  intro t ht x hx
  have b : draft.predicted t.col x = stream draft.wave t.col x + gust t.col x := by
    unfold Script.predicted gust
    split <;> simp
  rw [base f ht hx, b, add_sub_add_comm]
  have k : ‖beneath (screen r.f t) x - gust t.col x‖ ≤ SensingAperture.V (-0.95) := h t ht x hx
  trop [broadcast_gap ht hx, k]

namespace Transcript

variable {u : Transcript}

private lemma agrees (f : r.Facing z) (h : u.Apt r) (i) :
    Agrees (buffer r.s i) z.velocity.primitive (u.scene r z).model (fine i 1.005) := by
  have n := Scene.joint_model (e := u.scene r z) Sized.sound (extra_reg h) i
  refine Dial.agrees ordConnected_Icc
    (fun x hx => n.app .id (.const x) (fun _ ht => ⟨ht, hx⟩)) ?_
  intro t ht x hx
  have tt := colRange_sub (buffer_times _ _) ht
  rw [base f tt hx]
  change ‖_ - (stream draft.wave _ _ + beneath (outerWide (u.echo _)) _)‖ ≤ _
  rw [add_sub_add_comm]
  have err : ‖beneath (screen r.f t) x - beneath (outerWide (u.echo t.col)) x‖ ≤ fine i 1.01 := by
    rw [beneath, beneath, ← smul_sub]
    have a : ‖screen r.f t (ofSide x) - outerWide (u.nominal t) (ofSide x)‖ ≤ fleck :=
      (h.nominal.accuracy _ tt _ (side_mem hx)).norm
    have b : ‖outerWide (u.nominal t) (ofSide x) -
      outerWide (u.echo t.col) (ofSide x)‖ ≤ fine i 1.01 :=
      calc
        _ = ‖outerWide (u.nominal t - u.echo t.col) (ofSide x)‖ := by rw [outerWide_sub]; rfl
        _ ≤ _ := (outerWide_jet _ (side_mem hx)).norm.trans (h.close i t ht)
    rw [← sub_add_sub_cancel _ (outerWide (u.nominal t) (ofSide x))]
    trop [a, b, room_above i]
  trop [err, broadcast_gap tt hx, room_above i, room_below i]

variable [Tests.Cuts] [Registry] [Beacon.Price]

lemma live (h : u.Apt r) (good : r.Sound) (f : r.Facing z) :
    (u.scene r z).Sound where
  toSound := Sized.sound
  pool := f.ok.1.pool
  pool_variation := f.ok.2.pool
  tracking := tracking f good.luff
  reg := r.regular_age
  norm _ ht := (good.age ht).trans (by tfast)
  clock _ ht := (good.rate ht).trans (by tfast)
  clock_lip t ht s hs := by
    change ‖r.rate s - r.rate t‖ ≤ _
    rw [mul_comm]
    refine r.regular_rate.ni.onSet.norm_sub_le'
      (fun x _ => (RotatingShear.dt_spec r.regular_rate x).hasDerivWithinAt) ?_
    intro x hx
    exact ((good.clocks (times_norm (times_sub ht hs hx))).2.cd
      (by change ‖(1 : 𝓡)‖ ≤ 1; simp)).norm.trans (by tfast)
  extra_reg := extra_reg h
  extra_jet := extra_jet h
  agrees := agrees f h

end Transcript

variable [Tests.Cuts] [Registry]

/-- Construct the periscope. It remains to show `read`: on a working
lamp for a good transcript, null observations lead to recovery. -/
lemma launch [Beacon.Price] [HarmColOutgoing] [HarmFrame] [Score.Valid]
    (read : ∀ {r u z l ε g},
      Dossier.Sound r → Transcript.Apt u r → r.Facing z → Works (u.scene r z) l ε g →
      ∀ {v h}, MaterialKernel.NullSignal a g.motion v h → ShellMeasurement.Recovered r.k r.w) :
    Periscope where
  examine r good := by
    obtain ⟨u, h⟩ := good.record
    obtain ⟨z, f⟩ := good.receive
    obtain ⟨l, ticket, play⟩ := Sized.offers.light _ (Transcript.live h good f) rfl rfl
    refine ⟨z, l, f, ticket, ?_, ?_⟩
    · obtain ⟨g, w⟩ := play 1 zero_lt_one
      obtain ⟨ψ, m⟩ := w.mirror
      intro t ht x hx
      have e : l.X t x = g.motion.F t (ψ x t x) := by
        simpa [Lease.place] using! (m.place x hx t ht (self_mem_patch x)).symm
      rw [e]
      exact inner_room (w.offsets _ ht _ (patch_domain hx (m.maps hx ht (self_mem_patch x))))
    · intro ε he
      obtain ⟨g, w⟩ := play ε he
      obtain ⟨ψ, m⟩ := w.mirror
      exact ⟨g.motion, ψ, m, w.controls, w.dwell, fun _ _ n => read good h f w n⟩

end Light

/-!
## Time blur seen weakly

On any bounded velocity signal, smoothing the derivative of its
integral gives the same weak signal, with a small error controlled
just by its bound (and fineness). Apply before aperture continuation
to the estimated price of the blur; apply after continuation for
passing to the almost-unblurred observation.
-/

section Flicker

open RotatingShear

variable {X Y : Type} {E F : ℕ → Type} [Model X E] [Model Y F]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
  [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 X] [NormedSpace 𝓡 Y]
  [ModelNorm X E] [ModelNorm Y F]

variable {f : Hyper ℝ → X}

variable [Params]

@[expose] def collected (f : Hyper ℝ → X) (t : 𝓡) := fold tApproach t f

/-- Smooth out the possibly jumpy signal using the same time-blur
as in the aperture. -/
@[expose] def flicker (h : 𝓡) (f : Hyper ℝ → X) := blur h (collected f)

namespace Channel

section

omit [∀ (i : ℕ), CompleteSpace (E i)]

private lemma fold_times {v : MCad X} (hv : EqOn v f (colRange times))
    {a b} (ha : a ∈ times) (hb : b ∈ times) :
    fold a b f = MCad.ii a b v :=
  fold_eq fun _ ht => hv ⟨ht.1, ordConnected_Icc.uIcc_subset ha hb ht.2⟩

lemma collected_sub (hf : Channel times f) {a b} (ha : a ∈ times) (hb : b ∈ times) :
    collected f b - collected f a = fold a b f := by
  obtain ⟨v, hv⟩ := hf
  rw [collected, collected,
    fold_times hv approach_mem_times hb, fold_times hv approach_mem_times ha, fold_times hv ha hb]
  exact MCad.ii_sub ..

lemma ni_collected (hf : Channel times f) : NearlyInternalOn (collected f) times := by
  obtain ⟨v, hv⟩ := hf
  have n := MCad.ni_ii.after ((NearlyInternalOn.const (S := times) tApproach).prod
    (NearlyInternalOn.id.prod (NearlyInternalOn.const v)))
  exact n.congr fun _ ht => fold_times hv approach_mem_times ht

lemma lip_collected (hf : Channel times f) {M : ℝ}
    (cost : ∀ t ∈ colRange times, ‖f t‖ ≤ M)
    (a) (ha : a ∈ times) (b) (hb : b ∈ times) :
    ‖collected f b - collected f a‖ ≤ M * ‖b - a‖ := by
  rw [hf.collected_sub ha hb, mul_comm]
  have s := ordConnected_Icc.uIcc_subset ha hb
  exact norm_fold (hf.mono s) (fun _ t => cost _ ⟨t.1, s t.2⟩)

end

variable {h : 𝓡} {M : ℝ} (hf : Channel times f) (d : Fine h)
include hf d

omit [∀ (i : ℕ), CompleteSpace (E i)] in
lemma flicker_regular : Regular (flicker h f) :=
  d.regular_blur hf.ni_collected

omit [∀ (i : ℕ), CompleteSpace (E i)] in
lemma flicker_bound (m : 0 ≤ M) (cost : ∀ t ∈ colRange times, ‖f t‖ ≤ M)
    {t} (ht : t ∈ times) : ‖flicker h f t‖ ≤ M := by
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  exact d.norm_blur hf.ni_collected ht m (hf.lip_collected cost _ ht)

lemma flicker_diff [FiniteDimensional 𝓡 X] (m : 0 ≤ M)
    (cost : ∀ t ∈ colRange times, ‖f t‖ ≤ M)
    (W : Window) (s : W.span ⊆ times) :
    Soft W (fun t => flicker h f t.col - f t) (W.rate * (M * ‖h‖)) := by
  have n := (hf.flicker_regular d).ni
  refine Soft.of_primitive ((Channel.curve n.onSet).sub (hf.mono s)) ?_
  intro t ht
  have ha := s W.left_mem
  have z := n.mono (subset_univ (uIcc W.a t))
  rw [fold_sub (Channel.curve z) (hf.mono (ordConnected_Icc.uIcc_subset ha (s ht))),
    fold_curve z, ← hf.collected_sub ha (s ht)]
  have : IsUltrametricDist X := ModelVectorSpace.ultraDist
  exact d.primitive hf.ni_collected m (hf.lip_collected cost) ha (s ht)

lemma flicker_compare [FiniteDimensional 𝓡 X] (L : X →L[𝓡] Y) (u : MCad Y)
    (m : 0 ≤ M) (cost : ∀ t ∈ colRange times, ‖L (f t) - u t‖ ≤ M)
    {t} (ht : t ∈ times) :
    ‖L (flicker h f t) - blur h (fun s => MCad.ii tApproach s u) t‖ ≤ M := by
  have e : collected u = fun s => MCad.ii tApproach s u :=
    funext fun _ => fold_eq fun _ _ => rfl
  have k : Channel times u := channel u
  rw [← e, flicker, ← blur_clm hf.ni_collected, ← blur_sub (hf.ni_collected.clm L) k.ni_collected]
  refine le_trans (le_of_eq (congrArg norm ?_)) (((hf.clm L).sub k).flicker_bound d m cost ht)
  apply intervalIntegral_congr
  rw [times_eq]
  intro s hs
  have c := hf.mono (ordConnected_Icc.uIcc_subset approach_mem_times hs)
  simp only [Pi.sub_apply, collected, fold_sub (c.clm L) (channel u), fold_clm L c]

end Channel

end Flicker

/-!
## From transcript back to the lamp

For a sampled velocity we need:

* a static slot jet representing the field-model (`scene_model`);
* exact identities for its value and gauge generators;
* the same for its time derivative;
* a finely smoothed slot field representing the variation, also
  excellent on the lamp.

`Periscope` will combine these estimates in the clock correction.
-/

open Transcript

section Spatial

variable [p : Params]

section
variable [HarmCol]

/-- Slot listening at one point. -/
def listener {d} (x : AsymptoticVector3) : PortChord d →L[𝓡] AsymptoticVector3 :=
  (cevalL (Rc⁻¹ • x)).coprod (couterL (innerRing⁻¹ • x))

lemma listener_apply {d} (j : PortChord d) (x) : listener x j = listen j x := by rfl

end

omit p in
lemma swivel_mulVec (z) (v : AsymptoticVector3) :
    swivel z *ᵥ v = z.1 • v + crossProduct z.2.1 v := by
  rw [swivel, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, crossHat_mulVec]

omit p in
private lemma swing_length {ρ : 𝓡} (z) {F : AsymptoticVector3 → AsymptoticVector3} {x} :
    swing z (fun y => F (ρ⁻¹ • y)) x =
      swing (atRadius ρ z) F (ρ⁻¹ • x) := by
  rw [swing, swing, jacobianWithin_comp_smul, Matrix.smul_mulVec, ← Matrix.mulVec_smul, smul_add,
    ← Matrix.mulVec_smul]
  rfl

lemma eval_gen [HarmGauge] (z j x) :
    evalWide (cgen (atRadius Rc z) j) x = swing z (evalWide j) x := by
  change _ = swing z (fun y => ceval j (Rc⁻¹ • y)) x
  rw [swing_length, evalWide, Slot.regField,
    atRadius_apply, ceval_cgen, swing, swivel_mulVec, swivel_mulVec]

variable [FarApart] {x : AsymptoticVector3}

lemma outer_gen [HarmGauge] {d} (z) (j : Col (VJet d)) (hx : x ∈ wing) :
    outerWide (cgenOut (atRadius innerRing z) j) x = swing z (outerWide j) x := by
  have h := outer_nonzero hx
  unfold outerWide
  rw [swing_length, atRadius_apply, couter_cgenOut _ _ _ _ h,
    swing, swivel_mulVec, swivel_mulVec]

lemma listen_joint [HarmCol] (d) :
    RegularOn (fun q : PortChord d × AsymptoticVector3 => listen q.1 q.2) (univ ×ˢ wing) := by
  refine (evalWide_regular.after (RegularOn.id.fst.fst.prod RegularOn.id.snd)).add ?_
  exact NearlyInternal.RegOn.couter RegularOn.id.fst.snd
    ((RegularOn.const innerRing⁻¹).smul RegularOn.id.snd)
    fun _ h => outer_nonzero h.2

lemma listen_drift [HarmCol] [HarmGauge] (z v j) (hx : x ∈ wing) :
    listen (drift z v j) x = swing z (listen j) x + v := by
  change _ = swing z (evalWide j.1 + outerWide j.2) x + _
  rw [swing_add (evalWide_jet _ hx).reg (outerWide_jet _ hx).reg,
    ← eval_gen, ← outer_gen _ _ hx]
  simp only [listen, drift, evalWide, Slot.regField, ceval_add, ceval_cconstant]
  abel

variable [HarmColShift]

omit [FarApart] in
lemma listen_promote (j) (x) : listen (promote j) x = listen j x := by
  simp only [listen, promote, outerWide, couter_ccut _ (Nat.le_succ _)]

end Spatial

variable [p : Params] [FarApart]
namespace Transcript

section Signal

variable [Beacon] [Score] {r : Dossier} {u : Transcript}

lemma channel_variation (h : u.Apt r) :
    Channel times (u.variation r) :=
  (r.channel_regular).pair ((h.probe.channel.clm raise).add
    (((channel r.pose).clm (atRadius innerRing)).bilinear cgenOut h.nominal.channel))

variable [HarmColShift] [Capacity] [Scheme] [Tests.Cuts] [Registry]

lemma variation_cost [Score.Valid] [Beacon.Price] (hr : r.Sound) (h : u.Apt r)
    (t) (ht : t ∈ colRange times) : ‖u.variation r t‖ ≤ budget := by
  unfold variation
  trop [hr.regular (times_norm ht.2), (MCad.norm_apply_le _ t).trans hr.pose,
    h.nominal.bound t ht, h.probe.bound t ht, norm_cgenOut (p.K 1070),
    norm_ccut_le (p.K 1070) (p.K 1070 + 1)]

variable [HarmCol] [HarmGauge]

omit [Capacity] [Scheme] [Tests.Cuts] [Registry] in
private lemma heard (r : Dossier) (u : Transcript) (t) {x} (hx : x ∈ wing) :
    listen (u.variation r t) x =
      evalWide (r.regular t) x + outerWide (u.probe t) x +
        swing (r.pose t) (outerWide (u.nominal t)) x := by
  rw [← outer_gen _ _ hx]
  simp only [listen, variation, outerWide, couter_add, couter_ccut _ (Nat.le_succ _), add_assoc]

private lemma noise (hr : r.Sound) (h : u.Apt r) {t} (ht : t ∈ colRange times)
    {x} (hx : x ∈ wing) :
    ‖r.variation t x - listen (u.variation r t) x‖ ≤ SensingAperture.V (-100) := by
  have j := h.nominal.accuracy t ht x hx
  rw [heard _ _ _ hx, Dossier.variation, add_sub_add_comm, add_sub_add_left_eq_sub]
  have e := swing_add j.reg (outerWide_jet (u.nominal t) hx).reg (r.pose t)
  rw [sub_add_cancel] at e
  rw [e, add_sub_cancel_right]
  have b : ‖screen r.w t x - outerWide (u.probe t) x‖ ≤ fleck :=
    (h.probe.accuracy _ ht _ hx).norm
  trop [b, (swing_jet hx j (r.pose t)).norm, (MCad.norm_apply_le _ t).trans hr.pose]

end Signal

end Transcript

section
omit [FarApart]

/-- For vectors *and absolute positions* in aperture CO units, return
the value in slot units. -/
@[expose] def ferry : AsymptoticVector3 →L[𝓡] AsymptoticVector3 where
  toFun v := rSide • (axesᵀ *ᵥ v)
  map_add' v w := by rw [Matrix.mulVec_add, smul_add]
  map_smul' c v := by rw [Matrix.mulVec_smul, smul_comm]; rfl
  cont := by fun_prop

lemma ferry_apply (v) : ferry v = rSide • (axesᵀ *ᵥ v) := rfl

lemma ferry_norm (v) : ‖ferry v‖ = ‖rSide‖ * ‖v‖ := by
  rw [ferry_apply, norm_smul, norm_axesT_mulVec]

lemma ferry_loc (x) : ferry (loc x) = ofSide x := (ofSide_loc x).symm

lemma Transcript.ferry_out (y) : ofSide (out y) = ferry y := by rw [← ferry_loc, loc_out]

end

lemma ferry_cross (v) : ferry (axes *ᵥ (rSide⁻¹ • v)) = v := by
  rw [ferry_apply, axesT_axes, smul_inv_smul₀ (by tfast)]

lemma Transcript.ferry_wing {y} (h : out y ∈ SensingAperture.inner) : ferry y ∈ wing := by
  rw [← ferry_out]
  exact side_mem (inner_room h)

variable [Capacity] {l : Lease} {ε : ℝ} {g : Lamp}

namespace Transcript

variable [Scheme] [Beacon] {r : Dossier} {u : Transcript} {z : Altimeter}

section

variable [Score]

/-- Variation with time smearing as in the aperture motion. -/
@[expose] def flashed (u : Transcript) (r : Dossier) (g : Lamp) :=
  flicker g.h (u.variation r)

variable [HarmColShift] [HarmCol] [Tests.Cuts] [Registry]

/-- Variation played through slot listening of a (flashed) mixed
jet. This agrees well with the CO lamp variation field on the accessible
region, since both use the same time blur. -/
lemma playback_probe [HarmGauge] (hr : r.Sound) (h : u.Apt r) (f : r.Facing z)
    (w : Works (u.scene r z) l ε g)
    {t} (ht : t ∈ times) {x} (hx : x ∈ SensingAperture.inner) :
    ‖listen (u.flashed r g t) (ofSide x) - ferry
      (g.fields.U t (loc x))‖ ≤ SensingAperture.V (-99) := by
  let L : Raised →L[𝓡] AsymptoticVector3 := rSide⁻¹ • listener (ofSide x)
  have a : ∀ j, L j = rSide⁻¹ • listen j (ofSide x) := fun _ => rfl
  have err :
      ‖L (u.flashed r g t) - blur g.h (fun s => (u.scene r z).variation s x) t‖ ≤
        SensingAperture.V (-100) := by
    refine (channel_variation h).flicker_compare w.fine L (z.variation x)
      (Real.exp_nonneg _) ?_ ht
    intro s hs
    have b := noise hr h hs (side_mem (inner_room hx))
    rw [norm_sub_rev, a, ← inv_smul_smul₀ (by tfast : rSide ≠ 0) (z.variation x s),
      ← smul_sub, ← f.probe s hs x (inner_room hx)]
    trop [b]
  rw [w.variation _ ht _ hx, ferry_apply, axesT_axes]
  rw [← smul_inv_smul₀ (by tfast : rSide ≠ 0) (listen _ _),
    ← smul_sub, ← a]
  trop [err]

end

open Filter

section

variable [Sized] {i : Bool} {t : 𝓡}

omit [Beacon] in
private lemma change_model (h : u.Apt r) (ht : t ∈ (win r.s i).span) :
    HasRegularDerivAlongAt t (1 : 𝓡) u.model (u.slope t) :=
  (((broad_reg _).regAt (buffer_nhd ht)).cdat _).prod ((h.reg.regAt univ_mem).cdat _)

omit [Beacon] in
lemma models (h : u.Apt r) (i) :
    NearlyInternalOn u.model (win r.s i).span ∧ NearlyInternalOn u.slope (win r.s i).span := by
  have g : RegularOn u.model (openBuf r.s i) :=
    ((broad_reg _).mono open_sub).prod h.reg.onSet
  have g' := g.cds_univ isOpen_Ioo [1]
  exact ⟨g.ni.mono span_open, (g'.ni.mono span_open).congr (fun _ ht => (change_model h ht).eqn.symm)⟩

variable [HarmColShift]

omit [Beacon] in
lemma model_cost (h : u.Apt r) (ht : t ∈ (win r.s i).span) :
    ‖u.model t‖ ≤ old ∧ ‖u.slope t‖ ≤ old := by
  have b := mem_of_mem_nhds (buffer_nhd ht)
  constructor
  · unfold model
    trop [(broad_jet b).norm, (h.jet _ _ b).norm]
  · unfold slope
    trop [(broad'_jet b).norm, h.echo'_bound b]

/-- Playback for the velocity model, including its derivatives. -/
lemma playback_model [HarmCol] (h : u.Apt r) (w : Works (u.scene r z) l ε g)
    (ht : t ∈ (win r.s i).span) {y} (hy : out y ∈ SensingAperture.inner) :
    ferry (g.fields.H t y) = listen (u.model t) (ferry y) ∧
    ferry (RotatingShear.Decode.dt g.fields.H t y) = listen (u.slope t) (ferry y) ∧
    ∀ v, ferry (jacobianWithin univ (g.fields.H t) y *ᵥ v) =
      jacobianWithin univ (listen (u.model t)) (ferry y) *ᵥ ferry v := by
  have e : ∀ᶠ s in 𝓝 t, ∀ x, out x ∈ SensingAperture.inner →
      ferry (g.fields.H s x) = listen (u.model s) (ferry x) := by
    filter_upwards [w.model _ _ ht] with s hs x hx
    rw [← loc_out x, hs _ hx, loc_out, scene_model, beneath, ferry_cross, ferry_out]
  have k := (w.kinematics i).reg
  refine ⟨e.self_of_nhds y hy, ?_, ?_⟩
  · have e' : (fun s => ferry (g.fields.H s y)) =ᶠ[𝓝 t]
        (fun s => listener (ferry y) (u.model s)) :=
      e.mono fun _ hs => hs y hy
    have kt : Regular (fun s => g.fields.H s y) :=
      k.after (RegularOn.id.prod (.const y))
    rw [RotatingShear.Decode.dt, ← (((kt.regAt univ_mem).cdat _).clm ferry).eqn, ← listener_apply,
      ← ((change_model h ht).clm _).eqn, dirDerivWithin_congr_near e']
  · intro v
    have e' : (fun x => ferry (g.fields.H t x)) =ᶠ[𝓝 y]
        (fun x => listen (u.model t) (ferry x)) := by
      exact ((regular_out.regAt univ_mem).diff.continuousAt.eventually
        (isOpen_inner.eventually_mem hy)).mono (fun x hx => e.self_of_nhds x hx)
    have ky : Regular (g.fields.H t) :=
      k.after ((RegularOn.const _).prod .id)
    have p : RegularAt (listen (u.model t)) (ferry y) :=
      ((listen_joint _).comp ((RegularOn.const (u.model t)).prod .id)
        (fun _ hx => ⟨trivial, hx⟩)).regAt (wing_open.mem_nhds (ferry_wing hy))
    rw [jacobianWithin_mulVec, jacobianWithin_mulVec, ← (((ky.regAt univ_mem).cdat _).clm ferry).eqn,
      ← ((HasRegularDerivAlongAt.id.clm ferry).after _ p).eqn, dirDerivWithin_congr_near e']

end

variable [Score] {c : Compass}

/-- What to propagate (still flashed). -/
@[expose] def mix (u : Transcript) (r : Dossier) (g : Lamp) (c : Compass) (t) :=
  u.flashed r g t + u.adjustment r c t

lemma mix_ni [Sized] (h : u.Apt r) (w : Works (u.scene r z) l ε g)
    (j : c.Fair r.s) (i) :
    NearlyInternalOn (u.mix r g c) (win r.s i).span := by
  have b := subset_univ (win r.s i).span
  refine (((channel_variation h).flicker_regular w.fine).ni.mono b).add ?_
  have q := (c.regular_q.ni.sub r.regular_age.ni).mono b
  have q' := ((NearlyInternalOn.const c.rate).sub r.regular_rate.ni).mono b
  have f := j.regular_frame.ni.mono b
  obtain ⟨m, s⟩ := models h i
  exact ((q.smul (s.fst.prod (s.snd.clm raise))).add
      (q'.smul (m.fst.prod (m.snd.clm raise)))).sub
    ((((f.clm (atRadius Rc)).bilinear m.fst cgen).add
      ((j.reg'.ni.mono b).clm (cconstant _))).prod
    ((f.clm (atRadius innerRing)).bilinear m.snd cgenOut))

variable [HarmColShift] [Tests.Cuts] [Registry] [Beacon.Price] [Score.Valid]

lemma mix_cost [Sized] (hr : r.Sound) (h : u.Apt r)
    (w : Works (u.scene r z) l ε g) (j : c.Fair r.s) {i t} (ht : t ∈ (win r.s i).span) :
    ‖u.mix r g c t‖ ≤ Real.exp (0.001 * gain i) := by
  have tt := span_times _ _ ht
  have a : ‖u.flashed r g t‖ ≤ budget :=
    (channel_variation h).flicker_bound w.fine (Real.exp_nonneg _)
      (variation_cost hr h) tt
  obtain ⟨m, s⟩ := model_cost h ht
  unfold mix adjustment drift promote
  trop [a, m, s, j.clock ht, j.rate, j.frame ht, j.velocity i t ht, hr.age tt, hr.rate tt,
    norm_cgen (p.K 1070), norm_ccut_le (p.K 1070) (p.K 1070 + 1),
    norm_cconstant (p.K 1070), norm_cgenOut (p.K 1070), room_below i]

/-- After propagation through space we can strip off the time
blur to obtain the key weak estimate at the first-window or
second-window precision, ready for translation elimination. -/
lemma heard_of_scan [Propagation] (hr : r.Sound) (h : u.Apt r)
    (w : Works (u.scene r z) l ε g) (j : c.Fair r.s)
    {i grid} (scan : Scan r.s i grid (u.mix r g c)) :
    u.Hears r c i := by
  refine ⟨j, ?_⟩
  have b := Soft.lift (Propagation.continueWeak scan)
  have n := (channel_variation h).flicker_diff w.fine (Real.exp_nonneg _)
    (variation_cost hr h) (win r.s i) (span_times _ _)
  refine ((b.sub (n.clm shrink)).congr ?_).mono ?_
  · intro t _
    dsimp only
    rw [← map_sub, adjusted, mix, flashed, add_sub_right_comm, sub_sub_cancel]
  · refine max_le le_rfl ?_
    trop [norm_shrink (p.K 1070) (p.K 1070 + 1), room_above i, (le_min_iff.mp w.h_bound).2,
      rate_cost r.s i]

end Transcript
end StableCascade.BeaconRegistration

end

end OAI.MathematicalPhysics.NavierStokes
