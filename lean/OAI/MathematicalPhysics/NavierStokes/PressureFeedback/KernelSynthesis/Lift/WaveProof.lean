module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Wave
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.KernelSynthesis.Lift.Send
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Correction
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Loop.Beat
import OAI.Analysis.AsymptoticField.TimeDuringRest
import OAI.Analysis.AsymptoticField.Integral


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.KernelSynthesis
open Analysis.AsymptoticField Set PlaneKinematics PressureLaw Matrix
open scoped FastCol Matrix.Norms.Elementwise Quick

namespace Lift

variable [Scale]

/-! ## Tangents on the measured components -/

lemma dshape_D (R : GramTriple) {M : AsymptoticMatrix3} (hM : M.trace = 0) :
    (R.dshape M).D = -R.D * contract (screen R.d) M :=
  stretch_screen hM R.d

lemma dshape_Q (R : GramTriple) (M : AsymptoticMatrix3) :
    (R.dshape M).Q = -2 * R.shape.Q * contract (ray R) M := by
  rw [ray, smul_contract, outer_contract]
  change -(R.shape.Q ^ 2) * (2 * ((M *ᵥ R.X) ⬝ᵥ R.X)) = _
  ring

/-! ### Differential relation of diagonal coefficients -/

section
variable [Params]

lemma cd_incline (R V : GramTriple) (k) : HasRegularDerivAlongAt R V (incline k) (incline k V) := by
  have h : HasRegularDerivAlongAt R V (fun s => s) V := .id
  have leg (w) : HasRegularDerivAlongAt R V (fun s => s.leg w) (V.leg w) :=
    (h.fst.fst.const_smul w.1).add (h.fst.snd.const_smul w.2)
  exact ((leg _).prod (leg _)).prod h.snd

lemma incline_deriv {r : 𝓡 → GramTriple} {t} {A} (hr : HasDerivAt r ((r t).push A) t) (k) :
    HasDerivAt (fun u => incline k (r u)) ((incline k (r t)).push A) t :=
  ((cd_incline _ _ k).comp_hasDerivAt hr).congr_deriv ((r t).rotate_push _ _).symm

end

section Diagonal
variable {R : GramTriple}

/-- The integrating factor. -/
def medium (R : GramTriple) := R.D / R.shape.Q

lemma cd_medium {A : AsymptoticMatrix3} (r : R.Valid) (tr : A.trace = 0) :
    HasRegularDerivAlongAt R (R.push A) medium (contract (pol R) A * medium R) := by
  have h := r.cd_shape A
  have q := r.shape_pos.1.ne'
  refine (h.snd.div h.fst.fst q).of_eq ?_
  change ((R.dshape A).D * R.shape.Q - R.D * (R.dshape A).Q) / R.shape.Q ^ 2 = _
  rw [dshape_D R tr, dshape_Q, pol, sub_contract, smul_contract, medium]
  field_simp
  ring

variable {r : 𝓡 → GramTriple} {A : AsymptoticMatrix3} {t : 𝓡}
variable {T w f fee : 𝓡 → 𝓡} {S : Set 𝓡}

/-- Differentiated energy relation at a time in the track.

`r` is already the inclined triad; `T` the clock. We input the
energy charge `fee` (so the extended density is
`f pol − D fee screen`), and a clock waveform matching the normal
entry (`W` is the value required so the Echo has the target normal entry).
The moment sought in integrating by parts is `f/Q`.
Instead of differentiating the target `f`, differentiate the
product representing the moment.
-/
lemma moment_deriv (valid : ∀ u ∈ S, (r u).Valid) (ht : t ∈ S)
    (hr : HasDerivAt r ((r t).push A) t) (tr : A.trace = 0)
    (hT : HasDerivAt T (r t).shape.Q t)
    (hw : DifferentiableAt 𝓡 w (T t))
    (hg : HasDerivAt fee (contract A (f t • pol (r t)) / (r t).D) t)
    (eq : ∀ u ∈ S, w (T u) = f u / (r u).D + fee u) :
    HasDerivWithinAt (fun u => f u / (r u).shape.Q)
      ((r t).D * deriv w (T t)) S t := by
  have h := (cd_medium (valid _ ht) tr).comp_hasDerivAt hr
  refine (((h.mul ((hw.hasDerivAt.comp t hT).sub hg)).congr_deriv
    ?_).hasDerivWithinAt).congr_of_mem ?_ ht
  · simp only [medium, Function.comp_apply, Pi.sub_apply, eq t ht, add_sub_cancel_right,
      contract_comm A, smul_contract]
    obtain ⟨q, d⟩ := (valid _ ht).shape_pos
    change 0 < (r t).D at d
    field_simp
    ring
  · intro u hu
    simp only [medium, Function.comp_apply, Pi.sub_apply, Pi.mul_apply, eq u hu,
      add_sub_cancel_right]
    have := (valid u hu).D_pos
    field_simp

end Diagonal

/-- Data for one scalar pickup. -/
structure Radio where
  c : Chart
  s : Bool
  k : Fin 2
  x : AsymptoticVector3
  W : 𝓡 → 𝓡

variable [p : Params]

namespace Radio

variable (r : Radio)

def D (t) := (r.c.axes (t, r.x)).D
def Q (t) := rate r.c r.k (t, r.x)
def L (t) := ray (r.c.tri r.k (t, r.x))
def screen (t) := curtain r.c (t, r.x)
abbrev clock := r.c.clock r.k r.x

def volume (t) := r.D t * r.W (r.clock t)
def sound (t) := r.D t * deriv r.W (r.clock t)

def resonance (t) := intervalIntegral (anchor r.s) t r.sound

/-- Density testing matrix probes on the whole tape. -/
def echo (t) := (2 * (r.Q t * r.resonance t)) • r.L t - r.volume t • r.screen t

def pulseShape (m : 𝓡 → AsymptoticMatrix3) (t) := (r.c.tri r.k (t, r.x)).dshape (m t)
def pitch (m : 𝓡 → AsymptoticMatrix3) (t) := (r.pulseShape m t).Q
def shift (m : 𝓡 → AsymptoticMatrix3) (t) := intervalIntegral (r.c.tip r.s) t (r.pitch m)
def reading (m : 𝓡 → AsymptoticMatrix3) (t) :=
  (r.pulseShape m t).D * r.W (r.clock t) + r.D t * (deriv r.W (r.clock t) * r.shift m t)

abbrev pick := r.c.pick r.k r.x r.s r.W

lemma pitch_eq (m t) :
    r.pitch m t = -2 * r.Q t * contract (r.L t) (m t) :=
  dshape_Q ..

end Radio

/-- Properties used for testing pairings on the entire tape.
In particular, we still have low-speed jet prices at early clock positions. -/
structure Active (r : Radio) (I) : Prop where
  stage : Stage r.c I
  patch : r.x ∈ r.c.U
  reg : Regular r.W
  quiet : EqOn r.W (fun _ => 0) (Iio (r.clock lo))
  early : r.s = true → EqOn r.W (fun _ => 0) (Iio (r.clock (hand 5)))
  price : ∀ z, z < r.clock (hand 5) → JetBound (band (resolution .low)) r.W z fare

variable [Separated p]

/-! ## Slow price of the echo

The full window where an early test loop can live. `Soft` for this
window gives the regularity on the whole tape that we will also need
for the integration-by-parts.
-/

def Stage.hush {c : Chart} {I} (h : Stage c I) : Loop where
  a := c.launch + margin
  b := hand (-1)
  order := h.lead.trans (hand_mono (by norm_num))
  U := I
  openU := h.openI.isOpen
  ord := h.interval
  left := h.tape_mem ⟨le_add_of_nonneg_right margin_pos.le, h.lead.trans finish_wide.1⟩
  right := h.wide_mem (dwell_wide (tick_dwell (by norm_num) (by norm_num)))
  width := Real.exp (-p.S 206)
  pos := Real.exp_pos _

namespace Active

variable {r : Radio} {I} (a : Active r I)
include a

lemma backdrop : Backdrop r.c (LitBox (session r.c) r.c I) :=
  a.stage.backdrop a.stage.session_OK

lemma reg_clock : RegularOn r.clock I :=
  a.stage.column_clock _ a.patch

lemma width : a.stage.hush.width ≤ pulse .low := by
  change Real.exp (-p.S 206) ≤ _
  tfast

lemma span_tape : a.stage.hush.span ⊆ r.c.tape := a.stage.session_OK.core

lemma soft_tab
    {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] {f : FieldOn Y} {A}
    (j : Tab (LitBox (session r.c) r.c I) f A) :
    a.stage.hush.Soft (fun t => f (t, r.x)) :=
  ⟨reg_column j.reg a.patch, A, fun _ ht =>
    ((j.column a.patch).cjet (a.stage.tape_mem (a.span_tape ht)) (a.span_tape ht)).mono_set
      fun _ hv => ⟨ht, le_trans hv a.width⟩⟩

lemma soft_D : a.stage.hush.Soft r.D := a.soft_tab a.backdrop.D
lemma soft_Q : a.stage.hush.Soft r.Q := a.soft_tab (a.backdrop.Q r.k)

omit [Separated p] in
lemma regular_deriv : Regular (deriv r.W) := by
  rw [deriv_as_dirDerivWithin]
  exact a.reg.cd uniqueDiffOn_univ 1

lemma price_pair {z} (hz : z < r.clock (hand 5)) :
    JetBound (band (resolution .low)) (fun u => (r.W u, deriv r.W u)) z fare := by
  rw [deriv_as_dirDerivWithin]
  have h := a.price z hz
  have one : ‖(1 : 𝓡)‖ ≤ resolution .low := by tfast
  exact (h.prod (h.cd one)).mono (max_le le_rfl le_rfl)

/-- Sharp *motion* of the clock on the temporal ray. Needed only
on the playback interval intersecting the low loop. Take the
centered playback clock, take the jet in time (the centering doesn't
matter for movement), and shrink to the Loop width. -/
lemma loop_clock {t} (ht : t ∈ run .low) :
    CJetOffset a.stage.hush.step r.clock t (resolution .low) := by
  let z := r.clock (hand 0)
  have j : JetBound (band (pulse .low)) (fun t => r.clock t - z) t sizeQ :=
    (playback_jet (a.stage.centered .low r.k) ht
      ⟨a.stage.wide_mem (run_wide .low ht), a.patch⟩).left fun _ h => ⟨h, steps_zero⟩
  have o : CJetOffset (band (pulse .low)) r.clock t sizeQ := by
    simpa only [sub_add_cancel] using j.toOffset.add_const z
  exact o.narrow a.stage.hush.pos a.width (by unfold Stage.hush; tfast)

lemma loop_wave {t} (ht : t ∈ a.stage.hush.span) :
    JetBound a.stage.hush.step (fun t => (r.W (r.clock t), deriv r.W (r.clock t))) t fare := by
  have h := a.stage
  have tape := a.span_tape ht
  have right : t ≤ hand (-1) := ht.2
  have mono := h.clock_mono r.k a.patch
  rcases le_or_gt lo t with e | e
  · have five := mono tape
      (h.wide_tape five_wide)
      (right.trans_lt (hand_strictMono (by norm_num)))
    exact (a.price_pair five).comp_offset
      (a.loop_clock ⟨e, right.trans (hand_mono (by norm_num))⟩)
  · have near := mono tape (h.wide_tape lo_wide) e
    refine ((JetBound.const (0 : 𝓡 × 𝓡)).mono (by rw [norm_zero]; tfast)).congr ?_
    have c := (a.reg_clock.regAt (h.openI.isOpen.mem_nhds (h.tape_mem tape))).diff.continuousAt
    filter_upwards [c.eventually (gt_mem_nhds near)] with s hs
    exact Prod.ext (a.quiet hs) ((a.quiet.deriv isOpen_Iio hs).trans (deriv_const _ _))

lemma soft_volume : a.stage.hush.Soft r.volume :=
  (show a.stage.hush.Soft (fun t => r.W (r.clock t)) from
    ⟨a.reg.after a.reg_clock, _, fun _ ht => (a.loop_wave ht).fst⟩).smul a.soft_D

lemma soft_sound : a.stage.hush.Soft r.sound :=
  (show a.stage.hush.Soft (fun t => deriv r.W (r.clock t)) from
    ⟨a.regular_deriv.after a.reg_clock, _, fun _ ht => (a.loop_wave ht).snd⟩).smul a.soft_D

lemma soft_res : a.stage.hush.Soft r.resonance :=
  ((Loop.Soft.const (r.resonance a.stage.hush.a)).add a.soft_sound.primitive).congr fun _ ht =>
    (a.soft_sound.reg.ni.intervalIntegral_adjacent a.stage.interval
      (a.stage.wide_mem (anchor_wide r.s)) a.stage.hush.left ht).symm

lemma soft_L : a.stage.hush.Soft r.L := a.soft_tab (a.backdrop.ray_price r.k)

lemma soft : a.stage.hush.Soft r.echo :=
  (a.soft_L.smul ((a.soft_res.smul a.soft_Q).smul (.const 2))).sub
    ((a.soft_tab a.backdrop.curtain_price).smul a.soft_volume)

/-! ## Scalar pickup -/

lemma ni_echo : NearlyInternalOn r.echo r.c.tape :=
  a.soft.reg.ni.mono a.stage.tape_mem

omit [Separated p] in
lemma tip_mem : r.c.tip r.s ∈ r.c.tape := by
  cases r.s
  · exact a.stage.launch_tape
  · exact a.stage.finish_tape

lemma resonance_deriv {t} (ht : t ∈ r.c.tape) :
    HasDerivWithinAt r.resonance (r.sound t) r.c.tape t :=
  hasDerivWithinAt_intervalIntegral ordConnected_Icc (a.soft_sound.reg.ni.mono a.stage.tape_mem)
    (a.stage.span_tape (anchor_span _)) ht

lemma edge (hs : r.s = true) : r.resonance r.c.launch = 0 := by
  apply intervalIntegral_eq_zero_of_uIcc
  have h := a.stage
  rw [show anchor r.s = start by rw [hs]; rfl, uIcc_comm, uIcc_of_le h.start_tape.1]
  intro t ht
  have e := h.clock_mono r.k a.patch ⟨ht.1, ht.2.trans start_wide.2⟩
    (h.wide_tape five_wide)
    (ht.2.trans_lt (hand_strictMono (by norm_num)))
  exact mul_eq_zero_of_right _ (((a.early hs).deriv isOpen_Iio e).trans (deriv_const _ _))

lemma boundary (m) :
    r.shift m r.c.launch * r.resonance r.c.launch = 0 ∧
    r.shift m finish * r.resonance finish = 0 := by
  have p : r.shift m (r.c.tip r.s) = 0 := intervalIntegral_same ..
  have q : r.resonance (anchor r.s) = 0 := intervalIntegral_same ..
  cases hs : r.s <;> rw [hs] at p q
  · exact ⟨mul_eq_zero_of_left p _, mul_eq_zero_of_right _ q⟩
  · exact ⟨mul_eq_zero_of_right _ (a.edge hs), mul_eq_zero_of_left p _⟩

omit a [Separated p] in
lemma reading (m : 𝓡 → AsymptoticMatrix3) {t} (trace : (m t).trace = 0) :
    r.reading m t = contract (r.echo t) (m t) +
      (r.pitch m t * r.resonance t + r.shift m t * r.sound t) := by
  have d : (r.pulseShape m t).D = -r.D t * contract (r.screen t) (m t) :=
    dshape_D (r.c.tri _ _) trace
  rw [Radio.reading, d, Radio.echo, sub_contract, smul_contract, smul_contract,
    r.pitch_eq, Radio.sound, Radio.volume]
  ring

variable {m : 𝓡 → AsymptoticMatrix3}

lemma ni_pitch (hm : NearlyInternalOn m r.c.tape) : NearlyInternalOn (r.pitch m) r.c.tape := by
  rw [funext (r.pitch_eq m)]
  have b := a.stage.tape_mem
  exact ((NearlyInternalOn.const _).mul (a.soft_Q.reg.ni.mono b)).mul
    (ni_contract (a.soft_L.reg.ni.mono b) hm)

/-- Whole-tape IBP; when the probe vanishes through `u`, one
can test against the echo starting at `u`. -/
theorem pairing {u} (hm : Probe r.c u m) (hu : u ∈ r.c.tape) :
    r.pick m = intervalIntegral u finish (fun t => contract (r.echo t) (m t)) := by
  let f t := contract (r.echo t) (m t)
  let F t := intervalIntegral u t f + r.shift m t * r.resonance t
  have ord : r.c.tape.OrdConnected := ordConnected_Icc
  have fn := ni_contract a.ni_echo hm.ni
  have pn := a.ni_pitch hm.ni
  have sn : NearlyInternalOn (r.shift m) r.c.tape := pn.intervalIntegral_right ord a.tip_mem
  have gn : NearlyInternalOn F r.c.tape :=
    (fn.intervalIntegral_right ord hu).add (sn.mul (a.soft_res.reg.ni.mono a.stage.tape_mem))
  have hd (t) (ht : t ∈ r.c.tape) :
      HasDerivWithinAt F (r.reading m t) r.c.tape t := by
    rw [reading m (hm.trace t ht)]
    have ds : HasDerivWithinAt (r.shift m) (r.pitch m t) r.c.tape t :=
      hasDerivWithinAt_intervalIntegral ord pn a.tip_mem ht
    exact (hasDerivWithinAt_intervalIntegral ord fn hu ht).add (ds.mul (a.resonance_deriv ht))
  have zero : intervalIntegral u r.c.launch f = 0 := by
    apply intervalIntegral_eq_zero_of_uIcc
    rw [uIcc_comm, uIcc_of_le hu.1]
    exact fun t ht => by simp only [f, hm.silent t ht, contract_zero]
  refine (intervalIntegral_eq_sub_of_derivWithin ord gn
    hd a.stage.launch_tape a.stage.finish_tape).trans ?_
  simp only [F, (a.boundary m).1, (a.boundary m).2, zero, add_zero, sub_zero]
  rfl

end Active

/-! ### Identify on the pressure span -/

lemma Active.match_profile {r : Radio} {I} (a : Active r I)
    {f fee : 𝓡 → 𝓡} (nf : NearlyInternalOn f span) (zero : f (anchor r.s) = 0)
    (der : ∀ t ∈ span, HasDerivAt fee (contract (r.c.A (t, r.x))
      (f t • pol (r.c.tri r.k (t, r.x))) / r.D t) t)
    (play : ∀ t ∈ span, r.W (r.clock t) = f t / r.D t + fee t)
    {t} (ht : t ∈ span) :
    r.echo t = f t • pol (r.c.tri r.k (t, r.x)) -
      (r.D t * fee t) • r.screen t := by
  have h := a.stage
  have mem := span_wide.trans h.wide_mem
  let tri (t) := r.c.tri r.k (t, r.x)
  have valid (u) (hu : u ∈ span) : (tri u).Valid :=
    h.tri_valid r.k a.patch (h.span_tape hu)
  have d : r.D t ≠ 0 := (valid t ht).D_pos.ne'
  have nj : NearlyInternalOn (fun u => f u / r.Q u) span :=
    nf.div (a.soft_Q.reg.ni.mono mem) (fun u hu => (valid u hu).shape_pos.1.ne')
  have hd (u) (hu : u ∈ span) :
      HasDerivWithinAt (fun v => f v / r.Q v) (r.sound u) span u :=
    moment_deriv (T := r.clock) valid hu
      (incline_deriv (h.track r.x a.patch u (span_wide hu)) r.k)
      (h.trace _ ⟨span_wide hu, a.patch⟩) (h.clock_deriv r.k a.patch (mem hu))
      (a.reg.diff.differentiableAt Filter.univ_mem) (der u hu) play
  have moment : r.Q t * r.resonance t = f t := by
    rw [Radio.resonance, intervalIntegral_eq_sub_of_derivWithin ordConnected_Icc nj hd
      (anchor_span _) ht,
      zero, zero_div, sub_zero]
    exact mul_div_cancel₀ _ (valid t ht).shape_pos.1.ne'
  rw [Radio.echo, moment, Radio.volume, play t ht, mul_add, mul_div_cancel₀ _ d]
  change _ = _ • ((2 : 𝓡) • r.L t - r.screen t) - _
  rw [smul_sub, smul_smul, mul_comm (f t) 2, add_smul, sub_sub]

/-! ## Two-flag result -/

variable {J : Type}

def Track.radio (r : Track J) (k j x) :=
  Radio.mk r.c r.s k x (r.send.wave k j x)

omit [Separated p] in
lemma Track.test (r : Track J) (j x m) :
    r.send.test r.c r.s j x m = (r.radio 0 j x).pick m + (r.radio 1 j x).pick m :=
  Fin.sum_univ_two _

namespace Loaded

variable [Index J] {r : Track J} {I L} (g : Loaded r I L)
include g

lemma active (k j) {x} (hx : x ∈ r.c.U) : Active (r.radio k j x) I := by
  let f (v) (z) := r.send k v j (z, x)
  have fr (v) : Regular (f v) :=
    ((g.send_bill k v).tab j).reg.comp (RegularOn.id.prod (.const x)) (fun _ _ => ⟨trivial, hx⟩)
  have quiet (v z) (hz : z < r.c.clock k x lo) : f v z = 0 :=
    of_not_not fun n => hz.not_ge (g.send_support hx n).1.start
  have slow (z) (hz : z < r.c.clock k x (hand 5)) : r.send.wave k j x z = f .low z := by
    have h : f .high z = 0 :=
      of_not_not fun n => hz.not_ge ((g.send_support hx n).1.high rfl)
    change f .low z + f .high z = _
    rw [h, add_zero]
  refine ⟨g.stage, hx, (fr .low).add (fr .high), fun z hz => ?_, fun s z hz => ?_, fun z hz => ?_⟩
  · change f .low z + f .high z = 0
    rw [quiet _ _ hz, quiet _ _ hz, add_zero]
  · exact (slow z hz).trans (g.send_off k j hx s z)
  · have cl : JetBound (band (resolution .low)) (f .low) z fare :=
      (((g.send_bill k .low).tab j).jet_cjet ⟨trivial, hx⟩).left fun _ h => ⟨h, steps_zero⟩
    exact cl.congr (Filter.eventually_of_mem (gt_mem_nhds hz) slow)

lemma echo (k j) {x} (hx : x ∈ r.c.U) {t} (ht : t ∈ span) :
    (r.radio k j x).echo t = r.density k j (t, x) := by
  have nf : NearlyInternalOn (fun t => r.tone k j (t, x)) span :=
    (reg_column ((g.tone_price .low k).tab j).reg hx).ni.mono (span_wide.trans g.mem)
  exact (g.active k j hx).match_profile (fee := fun t => r.charge k j (t, x))
    nf (g.tone_anchor k j hx)
    (fun _ hu => g.charge_deriv k j hx (span_wide hu))
    (fun _ hu => g.play_wave k j hx hu) ht

theorem pick_test (j) {x} (hx : x ∈ r.c.U) {m} (hm : Probe r.c start m) :
    r.send.test r.c r.s j x m =
      intervalIntegral start finish (fun t => contract (r.target j (t, x)) (m t)) := by
  let f k t := contract ((r.radio k j x).echo t) (m t)
  have sub : uIcc start finish ⊆ span := (uIcc_of_le start_lt_finish.le).subset
  have nf (k) : NearlyInternalOn (f k) (uIcc start finish) :=
    (ni_contract (g.active k j hx).ni_echo hm.ni).mono (sub.trans g.stage.span_tape)
  have pk (k) : (r.radio k j x).pick m = intervalIntegral start finish (f k) :=
    (g.active k j hx).pairing hm g.stage.start_tape
  rw [r.test, pk, pk, ← intervalIntegral_add (nf 0) (nf 1)]
  refine intervalIntegral_congr fun t ht => ?_
  simp only [f, g.echo _ j hx (sub ht)]
  rw [← add_contract, g.density_sum j ⟨span_wide (sub ht), hx⟩]

end Loaded

/-! ## Low beat cancellation -/

private def pairingForm : AsymptoticMatrix3 →ₗ[𝓡] AsymptoticMatrix3 →ₗ[𝓡] 𝓡 :=
  (LinearMap.mk₂ 𝓡 contract add_contract smul_contract contract_add
    (fun _ _ _ => contract_smul ..)).flip

variable {l : Loop}

namespace Active

variable {r : Radio} {I} (a : Active r I) (w : Wake r.c l)
include a w

omit [Separated p] in
lemma wake_hush : l.span ⊆ a.stage.hush.span := Icc_subset_Icc w.left.1 w.right.le

/-- Make the low test density soft even if the Loop expects a
larger domain of definition. -/
private lemma test_density : ∃ f, l.Soft f ∧ EqOn f r.echo l.span := by
  have h := a.stage
  have hl : r.c.launch < l.a :=
    (lt_add_of_pos_right _ margin_pos).trans_le w.left.1
  have hu : l.b < finish := w.right.trans_lt (hand_lt_finish (by simp))
  obtain ⟨σ, s, m, e⟩ := exists_smooth_clamp hl l.order hu
  have steps : l.step = h.hush.step := by unfold Loop.step; rw [w.width]; rfl
  obtain ⟨reg, A, j⟩ := a.soft
  refine ⟨fun t => r.echo (σ t), ⟨?_, A, ?_⟩, fun _ ht => congrArg r.echo (e _ ht).self_of_nhds⟩
  · exact reg.comp (s.mono (subset_univ _)) (fun _ _ => h.tape_mem (m _))
  · rw [steps]
    exact fun _ ht => (j _ (a.wake_hush w ht)).congr ((e _ ht).fun_comp r.echo)

end Active

theorem Active.kill {r : Radio} {I} (a : Active r I) (w : Wake r.c l)
    {m m₀} (hm : Probe r.c l.a m) (tail : ∀ t ∈ Icc l.b finish, m t = 0)
    (beat : l.Beat m₀) (eq : EqOn m m₀ l.span) :
    r.pick m = 0 := by
  have mem := (a.wake_hush w).trans a.span_tape
  have left := mem (left_mem_Icc.mpr l.order)
  have right := mem (right_mem_Icc.mpr l.order)
  have short := (ni_contract a.ni_echo hm.ni).intervalIntegral_extend ordConnected_Icc
    left right a.stage.finish_tape (by
      rw [uIcc_of_le right.2]
      exact fun t ht => by rw [tail t ht, contract_zero])
  rw [a.pairing hm left, ← short]
  obtain ⟨f, soft, e⟩ := a.test_density w
  have b : l.Beat (fun t => contract (f t) (m₀ t)) := beat.bilinear soft pairingForm
  refine (intervalIntegral_congr ?_).trans b.mean
  rw [uIcc_of_le l.order]
  intro t ht
  simp only [e ht, eq ht]

/-! ## Send a track -/

theorem Loaded.ok [Index J] {r : Track J} {I L} (g : Loaded r I L) :
    r.send.OK r.c r.s r.focus r.target where
  bill := g.send_bill
  support _ _ _ _ hx _ := g.send_support hx
  density _ := g.side
  exact j _ hx _ := g.pick_test j hx
  kill _ _ w j _ hx _ _ hm tail beat eq := by
    have mute (k) := (g.active k j hx).kill w hm tail beat eq
    rw [r.test, mute, mute, zero_add]

/-! ### Prepare both sides -/

public theorem produce {c : Chart} {J σ : Type} [Index J] [Index σ]
    {f : J → 𝓡} {S : Source J σ} (patch : c.Patch) (motion : c.Motion)
    (timing : Timing f) (ok : S.OK c f) :
    (∃ W : Wave J, W.OK c false f (S.microphone c)) ∧
    (∃ W : Wave J, W.OK c true f (fun j => c.extend start (S.actor j))) := by
  obtain ⟨I, h⟩ := stage patch motion
  let sensor : Track J := ⟨c, false, f, S.sensor⟩
  let actor : Track J := ⟨c, true, f, S.actor⟩
  obtain ⟨_, s⟩ := prepare (r := sensor) h timing ok.sensor fun j z hz n =>
    have l := ok.left j z hz n
    ⟨l.not_ge, l.trans_le (late_guard (timing.mem j))⟩
  obtain ⟨_, a⟩ := prepare (r := actor) h timing ok.actor fun j z hz n =>
    have p := ok.right j z hz n
    ⟨p.1.not_ge, p.2⟩
  exact ⟨⟨_, s.ok⟩, ⟨_, a.ok⟩⟩

end Lift
end PressureFeedback.KernelSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
