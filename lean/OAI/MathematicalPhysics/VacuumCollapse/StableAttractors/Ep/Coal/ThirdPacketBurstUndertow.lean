module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.ThirdPacketBurstStrikeData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.ThirdPacketBurstKeel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelModes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Secure
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.FifthLineSoftProp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelLift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Stitch.Put

/-!
# Propagation in the comoving frame; constructing the reply

At packet acceleration order, after extracting longitudinal primitives
and dividing by the leading homogeneity, propagation is the shifted
E system of [V] F3. Here we set up the flow and Duhamel integral,
with the TT lift identified as outgoing messages (this is the leading
profile of a cusp).

Main theorem `reply`: given comoving CP forcing, produce a reply whose
flash in the fixed geometry matches that forcing up to power improvement
on values (except right at the final cutoff). See EResolver.3, EBirth; `Keel` for the leading operator and
`Strike` for using this as a step of regeneration.

The key is having both

* a message for the outgoing component — with a slot-weight estimate as
  needed also for playing in the outer solver;
* damped displacement to account for the rest — allowed to extend much
  later than the ramp, living in an envelope with **damping**, as can the
  forcing itself.

The main steps are:

* Exact flow and Forward estimates: work at the level of propagation
  matrices.
* Outgoing decomposition: the estimate `recede` for solutions of the
  forced ODE.
* Spatial forcing profiles: the splitting, with profile estimates.
* Longitudinal equation: exact cancellation in the leading formula.
* Reply: use the splitting for this CP profile input:

  ```
  (n+1)-fold longitudinal primitive of the normalized forcing;
  n = cfg.moments
  ```

  and use `Cold.recoil_law` (error bound on leading formula).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal

set_option autoImplicit false

noncomputable section
open scoped Dominance EvRW

open Packet ER Packet.Pour Stitch Function Filter Topology Set Gauge
open scoped Accelerate FastAdditive FastComplex

variable [Epoch]

@[expose] public section

/-- Exponent on depth for acceleration. -/
abbrev height := Source.m rates - 1

/-- Value improvement needed on a pulse to quench the residual. -/
def Modest (γ : ℋ ℝ) (i : ℋ BID) (f : ℋ CLight) : Prop :=
  ∀ x : ℋ (X 4), Ev (x 0 ∈ chunk (birth i)) →
    Ev (x 0 < (birth i).freeze - 1) →
    Ev (X.tail x ∈ (birth i).parcel.box) →
    K.g.Dom (f x) (slotAmp (birth i) height γ (2 * toll) (x 0))

/-- Reply matching pulse forcing up to modest residual. -/
structure Absorbs (γ : ℋ ℝ) (v : ℋ (BID → CLight)) (r : ℋ Reply) : Prop
    extends Sends γ r where
  absorbs {i : ℋ BID} : Born i →
    Modest γ i (recoil i (r.letter i) (r.extra i) - v i)

/-- Input acceleration class per pulse. -/
abbrev Rcv (γ : ℋ ℝ) (i : ℋ BID) (f : ℋ CLight) :=
  CPAt (birth i) height (slotWeight γ toll) f

end

namespace Undertow
open scoped Price
open Source.Radio (rotate rotate_eq rotate_add dom_rotate)

/-! ## Exact flow

All at the nominal hearth.

* `drum`: evolution generator, `slide`: propagator, on complex tensors.
* `sendC`, `catchC`: TT encoding and reading at each time. Propagation
  carries the encoding exactly. `gap` is projection to the complementary
  subspace at a time.
* `Score`: global-in-time facts needed for exact identities.
-/

section
variable [Cur]

abbrev TT := Fin 2 → ℂ
abbrev heart := hearth.conductor
abbrev shifted := heart.shiftedE
abbrev slope := rates.κ * Source.m rates

def drum (t : ℝ) := chord (shifted t)
def slide (s t : ℝ) := chord (Ode.prop shifted s t)

def phase (s t : ℝ) := 2 * rates.ω * (t - s)

def send (c t : ℝ) := Hour.node hearth c t (Source.root cfg)

def proj (p : Source.Frame cfg × Ten ℝ) : Ten ℝ →L[ℝ] X 2 :=
  ((Source.Frame.project_linear p.1 p.2).mk' _).toContinuousLinearMap

def readOut (t : ℝ) := proj (heart.frame t, heart.metric t)

def catchAt (c t : ℝ) := (rotate (phase t c)).comp (readOut t)

/-- Leading asymptotic TT encoding. -/
def sendC (i : BID) (t : ℝ) := chord (send (birth i).center t)

/-- Bounded left inverse. -/
def catchC (i : BID) (t : ℝ) := chord (catchAt (birth i).center t)

def gap (i : BID) (t : ℝ) : Ten ℂ →L[ℂ] Ten ℂ := .id ℂ _ - (sendC i t).comp (catchC i t)

structure Score : Prop where
  plays : ∀ t, heart.Plays t
  shift : ∀ t, shifted t = axial t - slope • ContinuousLinearMap.id ℝ _
  reg : ∀ t, CAt 0 shifted t

end

open Source (rot)
open Source.Conductor

section

theorem phase_comp (a b c : ℝ) (x : X 2) :
    rot (phase b c) (rot (phase a b) x) = rot (phase a c) x := by
  rw [← rotate_eq, ← rotate_eq, ← rotate_eq, rotate_add]
  rw [show phase b c + phase a b = phase a c by unfold phase; ring]

theorem phase_self (a : ℝ) (x : X 2) : rot (phase a a) x = x := by
  simp [phase, rot_init]

variable [Cur]

theorem send_eq (c t : ℝ) (x : X 2) :
    send c t x = heart.liftTT t (rot (phase c t) x) := by
  rw [send, Hour.node_eq, show hearth.amp t = 1 from rfl, one_smul]
  rfl

theorem catch_eq (c t : ℝ) (y : Ten ℝ) :
    catchAt c t y = rot (phase t c) (heart.project t y) :=
  rotate_eq _ _

theorem caught (c t : ℝ) (y : Ten ℝ) :
    send c t (catchAt c t y) = heart.liftTT t (heart.project t y) := by
  rw [send_eq, catch_eq, phase_comp, phase_self]

theorem send_leading (i : BID) (t : ℝ) (x : TT) :
    sendC i t x = hearth.tipC (birth i).center t x := by
  apply Pour.split
  · rw [sendC, re_chord, send, ← Hour.tip_eq]
    rfl
  · rw [sendC, im_chord, send, ← Hour.tip_eq]
    rfl

theorem gap_eq (i : BID) (t : ℝ) (y : Ten ℂ) :
    gap i t y = y - sendC i t (catchC i t y) := rfl

theorem slide_self (s : ℝ) (x : Ten ℂ) : slide s s x = x := by
  apply Pour.split <;> simp [slide, re_chord, im_chord]

namespace Score

variable (h : Score)
include h

theorem catch_send (c t : ℝ) (x : X 2) :
    catchAt c t (send c t x) = x := by
  have he : heart.project t (heart.liftTT t (rot (phase c t) x)) = rot (phase c t) x :=
    Source.project_liftColumn (h.plays t).usable.valid (h.plays t).usable.temporal _
  rw [catch_eq, send_eq, he, phase_comp, phase_self]

theorem prop_send (c s t : ℝ) (x : X 2) :
    Ode.prop shifted s t (send c s x) = send c t x := by
  rw [send_eq, liftTT_prop (fun _ _ => .of_forall h.plays), send_eq]
  exact congrArg _ (phase_comp c s t x)

theorem unhook (i : BID) (t : ℝ) (x : TT) :
    catchC i t (sendC i t x) = x := by
  apply Pour.split <;> simp only [sendC, catchC, re_chord, im_chord, h.catch_send]

theorem carry (i : BID) (s t : ℝ) (x : TT) :
    slide s t (sendC i s x) = sendC i t x := by
  apply Pour.split <;> simp only [slide, sendC, re_chord, im_chord, h.prop_send]

theorem coeff (s t : ℝ) : Ode.Coeff shifted s t := fun u _ => h.reg u

theorem slide_trans (a b c : ℝ) (y : Ten ℂ) :
    slide b c (slide a b y) = slide a c y := by
  have e (x : Ten ℝ) : Ode.prop shifted b c (Ode.prop shifted a b x) =
      Ode.prop shifted a c x :=
    DFunLike.congr_fun ((h.coeff a b).prop_trans (h.coeff b c)) x
  apply Pour.split <;> simp only [slide, re_chord, im_chord, e]

theorem slide_cont (t : ℝ) : Continuous (fun r => slide r t) :=
  chord.continuous.comp <| continuous_iff_continuousAt.mpr fun s =>
    (h.coeff s t).hasDerivAt_left.continuousAt

theorem slide_deriv (s : ℝ) {t : ℝ} {f : ℝ → Ten ℂ} {df : Ten ℂ}
    (d : HasDerivAt f df t) :
    HasDerivAt (fun u => slide s u (f u))
      (drum t (slide s t (f t)) + slide s t df) t := by
  let D := shifted t
  let F := Ode.prop shifted s t
  have e : drum t (slide s t (f t)) = chord (D.comp F) (f t) := by
    apply Pour.split <;> simp only [drum, slide, re_chord, im_chord] <;> rfl
  rw [e]
  let L := (ContinuousLinearMap.restrictScalarsL ℂ (Ten ℂ) (Ten ℂ) ℝ ℝ).comp chord
  exact (L.hasFDerivAt.comp_hasDerivAt t (h.coeff s t).hasDerivAt).clm_apply d

theorem send_deriv (i : BID) (t : ℝ) (x : TT) :
    HasDerivAt (fun u => sendC i u x) (drum t (sendC i t x)) t := by
  simpa only [h.carry, map_zero, add_zero] using
    h.slide_deriv t (hasDerivAt_const t (sendC i t x))

end Score

/-! ## Duhamel integral -/

def duhamel (s t : ℝ) (g : ℝ → Ten ℂ) : Ten ℂ :=
  ∫ r in s..t, slide r t (g r)

open intervalIntegral

namespace Score

variable (h : Score) {g : ℝ → Ten ℂ} (hg : Continuous g)
include h hg

theorem continuous (t : ℝ) : Continuous (fun r => slide r t (g r)) :=
  (h.slide_cont t).clm_apply hg

theorem push (s t u : ℝ) :
    slide t u (duhamel s t g) = ∫ r in s..t, slide r u (g r) := by
  have ig := (h.continuous hg t).intervalIntegrable (μ := MeasureTheory.volume) s t
  rw [duhamel, ← ContinuousLinearMap.intervalIntegral_comp_comm _ ig]
  simp only [h.slide_trans]

theorem rebase (s t u : ℝ) :
    duhamel s u g = slide t u (duhamel s t g) + duhamel t u g := by
  have ig := (h.continuous hg u).intervalIntegrable (μ := MeasureTheory.volume)
  rw [h.push hg]
  exact (integral_add_adjacent_intervals (ig s t) (ig t u)).symm

theorem evolve (s t : ℝ) :
    HasDerivAt (fun u => duhamel s u g) (drum t (duhamel s t g) + g t) t := by
  have e (u : ℝ) :
      slide t u (∫ r in s..u, slide r t (g r)) = duhamel s u g := by
    rw [← h.push hg, h.slide_trans, slide_self]
  have d : HasDerivAt (fun v => ∫ r in s..v, slide r t (g r)) (slide t t (g t)) t :=
    integral_hasDerivAt_right ((h.continuous hg t).intervalIntegrable ..)
      (h.continuous hg t).stronglyMeasurable.stronglyMeasurableAtFilter
      (h.continuous hg t).continuousAt
  simpa only [e, slide_self] using h.slide_deriv t d

theorem gap_integral (s t : ℝ) (i : BID) :
    gap i t (duhamel s t g) = ∫ r in s..t, gap i t (slide r t (g r)) := by
  rw [duhamel, ← ContinuousLinearMap.intervalIntegral_comp_comm _
    ((h.continuous hg t).intervalIntegrable ..)]

end Score

end

/-! ## Forward estimates -/

variable {s t : ℋ ℝ}

variable [Ladder] [Loom]

def normPair : ℋ (X 4 → Norms) := Loom.secure.2.choose

theorem secure (hle : Ev (s ≤ t)) :
    Secure ordinary heart normPair s t :=
  Loom.secure.2.choose_spec _ _ hle

theorem safety (t : ℋ ℝ) : Safety ordinary heart normPair t :=
  (secure (.all le_rfl)).safe t (.all ⟨le_rfl, le_rfl⟩)

theorem flow_bound (hle : Ev (s ≤ t)) : K.g.Dom (Ode.prop shifted s t) 1 :=
  (secure hle).dom_shiftedE.of_ordinary

theorem read_bound (t : ℋ ℝ) : K.g.Dom (readOut t) 1 := by
  have a := safety t
  refine ((a.frame.prod a.metric).dom_of_continuousOn (f := proj) ?_).of_ordinary
  rw [continuousOn_clm_apply]
  intro y p hp
  have f := (Source.Frame.smooth_project hp.1 hp.2 y).continuousAt
  apply ContinuousAt.continuousWithinAt
  exact f.comp (x := p) (f := fun p => (p.1, p.2, y)) (by fun_prop)

theorem catch_bound (i : ℋ BID) (t : ℋ ℝ) : K.g.Dom (catchC i t) 1 := by
  have h := (dom_rotate (phase t (birth i).center)).clm_comp (read_bound t)
  simp only [one_mul] at h
  exact h.clm chord

theorem shift_eq :
    Ev (∀ t, shifted t = axial t - slope • ContinuousLinearMap.id ℝ _) := by
  evt [Loom.secure.1] with hz
  intro t
  simp only [shifted, shiftedE, Source.Conductor.shift, heart, hz, add_zero]
  rfl

theorem shifted_sym (t : ℋ ℝ) :
    K.g.Sym ⊤ shifted t (fun _ => fastT) 1 := by
  have h := (Cold.axial_sym t).cost (c' := fun _ => fastT)
    (fun _ => by unfold fastT; dominance only)
  evrw [shift_eq.mono (fun e => funext e)]
  exact h.sub (.const (.const _))

theorem scored : Ev Score := by
  have plays : Ev (∀ t, heart.Plays t) := Ev.forall_iff.mpr fun t =>
    (Loom.kiln.hot (hearth_light t)).plays.mono fun h => h.self_of_nhds
  have reg : Ev (∀ t, CAt 0 shifted t) :=
    Ev.forall_iff.mpr (fun t => (shifted_sym t).uc 0 le_top)
  evt [plays, shift_eq, reg] with h e r; exact ⟨h, e, r⟩

theorem caught_damped (hle : Ev (s ≤ t)) (c : ℋ ℝ) (x : ℋ (Ten ℝ)) :
    let y : ℋ (Ten ℝ) := Ode.prop shifted s t x
    K.g.Dom (y - send c t (catchAt c t y)) (Real.exp (-40 * (t - s)) * ‖x‖) := by
  simp only [caught]
  exact ((secure hle).damp_quotient
    (scored.mono fun h _ _ => .of_forall h.plays)
    (fun t _ => (Loom.kiln.hot (hearth_light t)).safe.dom) x).of_ordinary

/-- Propagation is damped in the quotient by outgoing profiles. -/
theorem gap_damped (hle : Ev (s ≤ t)) (i : ℋ BID) (x : ℋ (Ten ℂ)) :
    K.g.Dom (gap i t (slide s t x)) (Real.exp (-40 * (t - s)) * ‖x‖) := by
  have d : K.g.Dom x ‖x‖ := by dominance only
  apply Cold.split_dom
  · simp only [gap_eq, map_sub, sendC, catchC, slide, re_chord]
    exact (caught_damped hle _ _).trans ((d.clm reCLM).norm.mul_left _)
  · simp only [gap_eq, map_sub, sendC, catchC, slide, im_chord]
    exact (caught_damped hle _ _).trans ((d.clm imCLM).norm.mul_left _)

/-- Time regularity of propagator. -/
theorem slide_sym (hle : Ev (s ≤ t)) :
    K.g.Sym ⊤ (uncurry slide) (s, t) (fun _ => fastT) 1 := by
  suffices h : K.Sym (3 * Ep.z) 0 (uncurry (Ode.prop shifted)) (s, t) by
    simp only [Scale.Sym, Real.rpow_zero] at h
    exact h.clm chord
  refine Ode.sym_prop_of_bd (fun r _ => (shifted_sym r).mono Cold.fast_lo) fun r hr u hu =>
    Scale.Bd.zero_iff.mpr (flow_bound ?_)
  evt [hle, hr, hu]
  rw [uIcc_of_le hle] at hr
  exact ((uIcc_of_le hr.1) ▸ hu : u ∈ Icc s r).2

/-! ## Envelope calculus: estimates on the birth span

Between `start` and `stop` we have subpower lengths. Our envelope
`fare` has exponent γ − 1 after including damping; thus the distinction
low/high (γ ≤ 1 / γ > 1).
-/

def start [Cur] (i : BID) := (birth i).slot - 5
def stop [Cur] (i : BID) := (birth i).freeze + 5

abbrev Within (i : ℋ BID) (t : ℋ ℝ) := Ev (t ∈ Icc (start i) (stop i))

/-- CP amplitude after removing the power of depth. -/
@[expose] public def fare (γ : ℋ ℝ) (a : ℝ) (i : ℋ BID) : ℋ (ℝ → ℝ) :=
  (birth i).damp (slotWeight γ a)

variable {i : ℋ BID} {γ : ℋ ℝ}

theorem send_sym (hi : Born i) (ht : Within i t) :
    K.g.Sym ⊤ (sendC i) t (fun _ => fastT) 1 := by
  have d := Hour.of_span (nominal_fuel hi) ht
  have h := d.node_sym (birth i).center (Source.root cfg)
  exact (h.comp (x := t) (f := fun t => (0, t)) ((Fits.const 0).prodMk Fits.id)).cost
    fun _ => (meter ri_ok).2.trans spokes_fast

theorem first (hi : Born i) : Within i (start i) := by
  evt [long hi]; exact ⟨le_rfl, by unfold start stop; linarith⟩

theorem last (hi : Born i) : Within i (stop i) :=
  (first hi).mono fun h => ⟨h.2, le_rfl⟩

def lagMax := 2 * (1.1 * Ep.s * p)

theorem short (hi : Born i) (hs : Within i s) (ht : Within i t) :
    Ev (|t - s| ≤ lagMax * Real.log K.val) := by
  have d := Loom.roster.timed hi
  evt [hs, ht, d.time, d.localize] with hs ht h l
  unfold lagMax
  price only [l (h.2.2 hs), l (h.2.2 ht)]

theorem short_dom (hi : Born i) (hs : Within i s) (ht : Within i t) : K.g.Dom (t - s) 1 := by
  dominance only [short hi hs ht, K.log_mag]

section
omit [Ladder] [Loom]

variable (i) (a : ℝ)

theorem fare_exp (γ : ℋ ℝ) :
    Ev (fare γ a i = fun t => Real.exp ((birth i).slot + (γ - 1) * t + a * Real.log K.val)) := by
  evt []
  funext t
  rw [fare, Birth.damp, slotWeight, Real.rpow_def_of_pos K.pos, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem faded (hg : Weight γ) (h : Ev (s ≤ t)) :
    K.g.Dom (Real.exp (-40 * (t - s)) * fare γ a i s) (fare γ a i t) := by
  evrw [fare_exp i a γ]
  simp only [← Real.exp_add]
  exact exp_dom_offset (C := 0) (by evt [hg.nonneg, h] with g h; nlinarith only [g, h])

theorem fall (hg : Ev (γ ≤ 1)) (h : Ev (s ≤ t)) :
    K.g.Dom (fare γ a i t) (fare γ a i s) := by
  evrw [fare_exp i a γ]
  exact exp_dom_offset (C := 0) (by evt [hg, h]; nlinarith only [hg, h])

theorem rise (hg : Ev (1 < γ)) (h : Ev (s ≤ t)) :
    K.g.Dom (fare γ a i s) (fare γ a i t) := by
  evrw [fare_exp i a γ]
  exact exp_dom_offset (C := 0) (by evt [hg, h]; nlinarith only [hg, h])

theorem move (hg : Weight γ) {C : ℝ} (h : Ev (|s - t| ≤ C)) :
    K.g.Dom (fare γ a i s) (fare γ a i t) := by
  simpa [slotAmp, fare] using slotAmp_move hg (birth i) 0 a h

/-- During ramp time we can charge slot price to the damped envelope. -/
public theorem slot_fare (hg : Weight γ) (ht : Ev (t ∈ launch i)) :
    K.g.Dom (slotWeight γ a (birth i).slot) (fare γ a i t) := by
  simpa only [fare, Birth.damp, sub_self, Real.exp_zero, one_mul] using
    move (s := (birth i).slot) (t := t) i a hg (C := 1)
      (by evt [ht]; price only [ht.1, ht.2])

end

theorem crude (hi : Born i) (hg : Weight γ) (a : ℝ) (ht : Within i t) :
    K.g.Dom (fare γ a i (start i)) (fare γ (a + lagMax) i t) := by
  evrw [fare_exp i a γ, fare_exp i (a + lagMax) γ]
  apply exp_dom_offset (C := 0)
  evt [hg.nonneg, ht, short hi (first hi) ht] with h ht q
  nlinarith only [h, ht.1, (abs_le.mp q).2]

theorem over (hi : Born i) (hs : Within i s) (ht : Within i t) (hle : Ev (s ≤ t))
    {f : ℋ (ℝ → Ten ℂ)} {B : ℋ ℝ}
    (h : ∀ r : ℋ ℝ, Ev (s ≤ r) → Ev (r ≤ t) → K.g.Dom (f r) B) :
    K.g.Dom (∫ r in s..t, f r) B := by
  refine (Ode.Mass.one (short_dom hi hs ht)).dom_integral fun r hr => ?_
  have q : Ev (r ∈ Icc s t) := by evt [hle, hr]; rwa [uIcc_of_le hle] at hr
  simp only [one_mul]
  exact h r (q.mono fun a => a.1) (q.mono fun a => a.2)

omit [Epoch] [Ladder] [Loom] in
theorem hit {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {L : ℋ (E →L[ℂ] F)} {v : ℋ E} {A : ℋ ℝ}
    (d : K.g.Dom L 1) (e : K.g.Dom v A) : K.g.Dom (L v) A := by
  simpa using d.clm_apply e

/-! ## Outgoing decomposition

Besides `swell` (the Duhamel integral) consider its TT reading, `buoy`.

* Propagation in the quotient damps so `swell` minus the field of the buoy
  satisfies the same envelope as the forcing.
* In the low regime the envelope is nonincreasing. Propagate the decomposition
  from s to later t: integrated forcing in-between and propagated gap are
  priced at s, so the buoy moves by at most that much.
* Thus we can use just its final value.
-/

section
variable [Cur]

def swell (i : BID) (g : ℝ → Ten ℂ) (t : ℝ) :=
  duhamel (start i) t g

def buoy (i : BID) (g : ℝ → Ten ℂ) (t : ℝ) :=
  catchC i t (swell i g t)

end

section

variable {a : ℝ} {g : ℋ (ℝ → Ten ℂ)}
  (hi : Born i) (hg : Weight γ) (hc : Ev (Continuous g))
  (hd : ∀ r : ℋ ℝ, K.g.Dom (g r) (fare γ a i r))

include hi hg hc hd

theorem swell_gap (ht : Within i t) :
    K.g.Dom (gap i t (swell i g t)) (fare γ a i t) := by
  unfold swell
  evrw [Ev.mp hc (scored.mono fun h => fun hc => h.gap_integral hc (start i) t i)]
  refine over hi (first hi) ht (ht.mono fun h => h.1) fun r _ le => ?_
  exact (gap_damped le i _).trans (((hd r).norm.mul_left _).trans (faded i a hg le))

theorem buoy_still (low : Ev (γ ≤ 1)) (hs : Within i s)
    (ht : Within i t) (le : Ev (s ≤ t)) :
    K.g.Dom (buoy i g t - buoy i g s) (fare γ a i s) := by
  have tail : K.g.Dom (duhamel s t g) (fare γ a i s) := by
    refine over hi hs ht le fun r hr₁ hr₂ => ?_
    exact hit (slide_sym hr₂).val ((hd r).trans (fall i a low hr₁))
  have z := swell_gap hi hg hc hd hs
  refine (hit (catch_bound i t) ((hit (slide_sym le).val z).add tail)).congr ?_
  evt [scored, hc] with h hc
  rw [gap_eq, map_sub, uncurry_apply_pair, h.carry, sub_add_eq_add_sub, swell, ← h.rebase hc,
    map_sub, h.unhook]
  rfl

/-- Propagated forcing minus its outgoing part satisfies the same
damped envelope as the forcing. -/
theorem recede (low : Ev (γ ≤ 1)) (ht : Within i t) :
    K.g.Dom (swell i g t - sendC i t (buoy i g (stop i))) (fare γ a i t) := by
  have q := buoy_still hi hg hc hd low ht (last hi) (ht.mono fun h => h.2)
  have p := swell_gap hi hg hc hd ht
  refine (p.sub (hit (send_sym hi ht).val q)).congr (.all ?_)
  intro
  rw [gap_eq, map_sub]
  unfold buoy
  abel

end

/-! ## Spatial forcing profiles

We solve the Duhamel problem on profiles of weight fare, preserving
the packet calculus. If γ is small, convert the TT component at
the final time into a stationary outgoing message (via catchC).
If γ is large, the whole field fits in the envelope directly.
After splitting off the outgoing part, the remaining profile is
held as the damped displacement; we cut it off at the end.

We first get a profile estimate on the wake priced at the *largest*
fare through time t. (`water_roll`: Duhamel respects the profile class,
and `put_skim` controls the outgoing message.) For high γ that's
already the desired price; for low γ it's the initial fare. In that
case we use value improvement and renewal for the profile improvement.
-/

section

def along (u : CLight) (x : X 3) (t : ℝ) := u (X.cons t x)

variable [Cur]

/-- Smooth end cutoff. -/
def blackout (i : BID) (t : ℝ) :=
  1 - stepRamp ((birth i).freeze - 1) t

/-- Duhamel water level. -/
def water (i : BID) (g : CLight) (x : X 4) :=
  swell i (along g (X.tail x)) (x 0)

/-- Outgoing message. -/
def skim (γ : ℝ) (i : BID) (g : CLight) (x : X 3) :=
  if γ ≤ 1 then buoy i (along g x) (stop i) else 0

/-- What remains, subtracting the TT output with ramp and then cutting off. -/
def wake (γ : ℝ) (i : BID) (g : CLight) (x : X 4) :=
  blackout i (x 0) •
    (water i g x - (birth i).ramp (x 0) • sendC i (x 0) (skim γ i g (X.tail x)))

end

/-! ### Cutoff and support -/

section

omit [Ladder] [Loom]

theorem blackout_sym (i : ℋ BID) (t : ℋ ℝ) : K.g.Sym ⊤ (blackout i) t 1 1 :=
  .sub (.const .refl) (stepRamp_sym ..)

variable [Cur] {i : BID} {t : ℝ} {g : CLight} {γ : ℝ}

theorem blackout_zero (h : (birth i).freeze ≤ t) : blackout i t = 0 := by
  rw [blackout, stepRamp_one (by linarith), sub_self]

theorem blackout_one (h : t ≤ (birth i).freeze - 1) : blackout i t = 1 := by
  rw [blackout, stepRamp_zero h, sub_zero]

theorem water_cons (i : BID) (g : CLight) (t : ℝ) (x : X 3) :
    water i g (X.cons t x) = swell i (along g x) t := by
  rw [water, X.tail_cons]
  rfl

theorem skim_low (low : γ ≤ 1) (i : BID) (g : CLight) :
    skim γ i g = fun x => catchC i (stop i) (water i g (X.cons (stop i) x)) := by
  funext x
  rw [skim, ite_eq_left low, water_cons]
  rfl

theorem skim_high (high : 1 < γ) (i : BID) (g : CLight) :
    skim γ i g = 0 := by
  funext x
  rw [skim, ite_eq_right high.not_ge]
  rfl

theorem water_zero {x : X 4} (h : ∀ r ∈ uIcc (start i) (x 0), along g (X.tail x) r = 0) :
    water i g x = 0 := by
  unfold water swell duhamel
  exact (intervalIntegral.integral_congr (g := fun _ => 0)
    (fun r hr => by rw [h r hr, map_zero])).trans intervalIntegral.integral_zero

variable (h : ∀ x, g x ≠ 0 → x ∈ cpBody (birth i))
include h

theorem water_supp (x : X 4) (hx : water i g x ≠ 0) :
    X.tail x ∈ (birth i).parcel.cage ∧ (birth i).slot - 1 ≤ x 0 := by
  by_contra n
  refine hx (water_zero fun r hr => ?_)
  by_contra hr'
  obtain ⟨a, b⟩ := h (X.cons r _) hr'
  rw [X.tail_cons] at a
  have c : (birth i).slot - 1 ≤ r := b.1
  refine n ⟨a, ?_⟩
  rcases mem_uIcc.mp hr with w | w
  · exact c.trans w.2
  · have d := c.trans w.2; unfold start at d; linarith only [d]

theorem skim_caged (γ : ℝ) : support (skim γ i g) ⊆ (birth i).parcel.cage := by
  rcases le_or_gt γ 1 with l | l
  · rw [skim_low l]
    intro x hx
    have e := (water_supp h (X.cons (stop i) x) (fun hn => hx (by simp [hn]))).1
    rwa [X.tail_cons] at e
  · simp [skim_high l]

theorem wake_supp (γ : ℝ) (x : X 4) (hx : wake γ i g x ≠ 0) :
    x ∈ cpBody (birth i) := by
  unfold wake at hx
  have hi : x 0 ≤ (birth i).freeze := le_of_not_ge fun l =>
    hx (by rw [blackout_zero l, zero_smul])
  by_cases e : water i g x = 0
  · rw [e] at hx
    have lo : (birth i).slot ≤ x 0 := le_of_not_ge fun l =>
      hx (by rw [ramp_zero l, zero_smul, sub_zero, smul_zero])
    refine ⟨skim_caged h γ ?_, by linarith only [lo], hi⟩
    intro hn
    apply hx
    rw [hn, map_zero, smul_zero, sub_zero, smul_zero]
  · obtain ⟨c, b⟩ := water_supp h x e
    exact ⟨c, b, hi⟩

end

/-! ### Profile estimates -/

/-- CP data charged just the fare (depth exponent zero). -/
abbrev Freight (γ : ℋ ℝ) (a : ℝ) (i : ℋ BID) (g : ℋ CLight) :=
  CPAt (birth i) 0 (slotWeight γ a) g

section

variable {a : ℝ} {g : ℋ CLight}
  (hi : Born i) (hg : Weight γ) (hf : Freight γ a i g)

theorem along_continuous (hi : Born i) (hf : Freight γ a i g) :
    Ev (∀ x, Continuous (along g x)) := by
  have h : Ev (∀ x, ContinuousAt g x) :=
    Ev.forall_iff.mpr fun x => (hf.sym hi x).uc.continuous
  evt [h]
  exact fun x => (continuous_iff_continuousAt.mpr h).comp
    (X.continuous_cons.comp (continuous_id.prodMk (continuous_const (y := x))))

include hf

omit [Ladder] [Loom] in
theorem freight_roll (t : ℋ ℝ) :
    Roll (birth i).parcel g t fastT (fare γ a i t) := by
  simpa [fare] using hf.roll t

include hi

theorem water_roll (ht : Within i t) {B : ℋ ℝ}
    (hb : ∀ r : ℋ ℝ, Ev (start i ≤ r) → Ev (r ≤ t) → K.g.Dom (fare γ a i r) B) :
    Roll (birth i).parcel (water i g) t fastT B := by
  refine Roll.integral_apply (L := uncurry slide) (f := g)
    (Loom.roster.proper hi).shape (by dominance only [Cold.fast_lo])
    (Scale.Bd.zero_iff.mpr (short_dom hi (first hi) ht)) ?_
  intro r hr
  have q : Ev (r ∈ Icc (start i) t) := by
    evt [hr, ht]; rwa [uIcc_of_le ht.1] at hr
  have le := q.mono (fun p => p.2)
  exact ⟨_, _, freight_roll hf r, slide_sym le, by
    simp only [mul_one]; exact hb r (q.mono fun p => p.1) le⟩

theorem packed_skim :
    Packed (birth i).parcel (skim γ i g) (fare γ a i (start i)) := by
  by_cases l : Ev (γ ≤ 1)
  · have w := water_roll hi hf (last hi) (fun _ h _ => fall i a l h)
    have p := w.slice.clm (catch_bound i (stop i))
    simp only [one_mul] at p
    evrw [l.mono (fun h => skim_low h i g)]
    exact p
  · evrw [(Ev.not_iff.mpr l).mono (fun h => skim_high (lt_of_not_ge h) i g)]
    exact Packed.zero

/-- The outgoing message is controlled at slot price. -/
theorem put_skim (hg : Weight γ) :
    Put (birth i).parcel (skim γ i g) (slotWeight γ a (birth i).slot) := by
  have d := move (s := start i) (t := (birth i).slot) (C := 5)
    i a hg (.all (by intro; unfold start; price only))
  refine ⟨(packed_skim hi hf).mono ?_, hf.supp.mono fun h => skim_caged h γ⟩
  simpa [fare, Birth.damp] using d

theorem wake_roll {B : ℋ ℝ} (ht : Within i t)
    (hb : ∀ r : ℋ ℝ, Ev (start i ≤ r) → Ev (r ≤ t) → K.g.Dom (fare γ a i r) B) :
    Roll (birth i).parcel (wake γ i g) t fastT B := by
  have hw := water_roll hi hf ht hb
  have hp := (packed_skim hi hf).mono (hb _ (.all le_rfl) (ht.mono fun h => h.1))
  have s := (Loom.roster.proper hi).shape
  have r := ((hp.roll s t fastT).clm s (send_sym hi ht)).smul s
    ((ramp_slow (birth i) t).cost fun _ => Cold.fast_lo)
  simp only [one_mul] at r
  have f := (hw.sub r s).smul s ((blackout_sym i t).cost fun _ => Cold.fast_lo)
  simp only [one_mul] at f
  exact f

theorem wake_rough (low : Ev (γ ≤ 1)) (ht : Within i t) :
    Roll (birth i).parcel (wake γ i g) t fastT (fare γ a i (start i)) :=
  wake_roll hi hf ht fun _ h _ => fall i a low h

theorem high (h : Ev (1 < γ)) : Freight γ a i (wake γ i g) := by
  refine CPAt.intro_span hi (hf.supp.mono fun s => wake_supp s γ) fun t ht => ?_
  simp only [Real.rpow_zero, one_mul]
  exact wake_roll hi hf ht fun _ _ e => rise i a h e

include hg

theorem low_crude (low : Ev (γ ≤ 1)) :
    Freight γ (a + lagMax) i (wake γ i g) := by
  refine CPAt.intro_span hi (hf.supp.mono fun s => wake_supp s γ) fun t ht => ?_
  simp only [Real.rpow_zero, one_mul]
  exact (wake_rough hi hf low ht).mono (crude hi hg a ht)

theorem low_damped (low : Ev (γ ≤ 1)) (x : ℋ (X 4)) (ht : Within i (x 0))
    (hx : Ev (X.tail x ∈ (birth i).parcel.box)) :
    K.g.Dom (wake γ i g x) (fare γ a i (x 0)) := by
  by_cases hon : Ev ((birth i).slot + 1 ≤ x 0)
  -- After the ramp, use the ODE estimate for a fixed spatial argument.
  · have d := recede hi hg ((along_continuous hi hf).mono fun h => h (X.tail x))
      (a := a) (fun r => (freight_roll hf r).slice.val hx) low ht
    have b := (blackout_sym i (x 0)).val.smul d
    simp only [one_mul] at b
    exact b.congr (by
      evt [hon, low]
      rw [wake, skim, ite_eq_left low, ramp_one hon, one_smul]
      rfl)
  -- Still near slot; no cancellation needed.
  have v := (wake_rough hi hf low ht).slice.val hx
  simp only [X.cons_tail] at v
  refine v.trans (move i a hg (C := 6) ?_)
  evt [Ev.not_iff.mpr hon, ht] with n h
  have l := h.1
  unfold start at l ⊢
  price only [n, l]

/-- Wake at damped price. -/
theorem wake_freight : Freight γ a i (wake γ i g) := by
  by_cases l : Ev (γ ≤ 1)
  · refine (low_crude hi hg hf l).renew_price (Loom.roster.proper hi).shape hg fun x _ t hx => ?_
    simp only [slotAmp, Real.rpow_zero, one_mul]
    exact low_damped hi hg hf l x (t.mono fun h => chunk_span _ h) hx
  exact high hi hf ((Ev.not_iff.mpr l).mono fun e => lt_of_not_ge e)

end

/-! ## The longitudinal equation

We apply the decomposition at primitive order. Longitudinal coordinate
is z. Think

* `teeth`: n z derivatives, `bites`: n+1, where n = cfg.moments.
* `foam`: damped displacement d^m · ∂z^n wake.
* Away from final cutoff the wake equation is exact:

  ```
  g = (∂t − drum) wake + χ' · sendC(skim).
  ```

  Differentiating this cleanly matches the two terms of
  `Cold.recoil_law`, with foam as extra displacement and skim as
  message.
-/

def teeth : List (Fin 3) := List.replicate cfg.moments 0
def bites := 0 :: teeth

/-- Damped displacement: the wake after longitudinal differentiation,
in physical amplitude units. -/
def foam [Cur] (γ : ℝ) (i : BID) (g : CLight) (x : X 4) :=
  flag i (x 0) • pds (teeth.map Fin.succ) (wake γ i g) x

section

omit [Ladder] [Loom]
variable [Cur]

theorem flag_deriv (i : BID) (t : ℝ) :
    deriv (flag i) t = slope * flag i t := by
  have e : flag i = fun t => Real.exp (slope * (t - (birth i).center)) := by
    funext t
    rw [flag, Birth.d, Wedge.depth_rpow, mul_comm (Source.m rates)]
  rw [e, mul_comm]
  simpa using (((hasDerivAt_id' t).sub_const _).const_mul slope).exp.deriv

theorem Score.drum_eq (h : Score) (t : ℝ) (y : Ten ℂ) :
    drum t y = chord (axial t) y - slope • y := by
  apply Pour.split
  · rw [drum, re_chord, h.shift, map_sub, re_chord, map_smul]; rfl
  · rw [drum, im_chord, h.shift, map_sub, im_chord, map_smul]; rfl

theorem Score.shift_aft (h : Score) (i : BID) {u : CLight} {x : X 4}
    (hu : CAt 2 u x) :
    aft (fun y => flag i (y 0) • u y) x =
      flag i (x 0) • (pd 0 (pd 1 u) x - drum (x 0) (pd 1 u x)) := by
  rw [aft_smul ((flag_uc i _).lower le_top) hu, flag_deriv, h.drum_eq,
    sub_sub_eq_add_sub, add_sub_right_comm, smul_add, mul_comm slope, mul_smul, add_comm]
  rfl

theorem sail_cons (i : BID) (μ : CMsg) (t : ℝ) (x : X 3) :
    sail i μ (X.cons t x) = sendC i t (pds teeth μ x) := by
  rw [sail, Stage.leading, X.tail_cons, send_leading]
  rfl

theorem sail_pd (i : BID) {t : ℝ} {μ : CMsg} {x : X 3}
    (hp : CAt bites.length μ x) :
    pd 0 (Wave.slice (sail i μ) t) x =
      sendC i t (pds bites μ x) := by
  rw [show Wave.slice (sail i μ) t = _ from funext (sail_cons i μ t)]
  have m : CAt 1 (pds teeth μ) x := hp.pds _ (by simp [bites, add_comm])
  exact pd_clm 0 ((sendC i t).restrictScalars ℝ) m.diff1

namespace Score
open scoped EO

variable (h : Score) (i : BID) {g : CLight} {γ t : ℝ}
  (hg : ∀ x, Continuous (along g x))

include h hg

theorem water_deriv (t : ℝ) (x : X 3) :
    HasDerivAt (fun u => water i g (X.cons u x))
      (drum t (water i g (X.cons t x)) + g (X.cons t x)) t := by
  simp only [water_cons]
  exact h.evolve (hg x) _ _

variable (ht : t < (birth i).freeze - 1)
include ht

theorem wake_deriv (x : X 3) :
    HasDerivAt (fun u => wake γ i g (X.cons u x))
      (drum t (wake γ i g (X.cons t x)) + g (X.cons t x) -
        deriv (birth i).ramp t • sendC i t (skim γ i g x)) t := by
  let z := skim γ i g x
  have e : (fun u => wake γ i g (X.cons u x)) =ᶠ[𝓝 t]
      fun u => water i g (X.cons u x) - (birth i).ramp u • sendC i u z := by
    filter_upwards [gt_mem_nhds ht] with u hu
    simp [wake, blackout_one hu.le, z]
  rw [show wake γ i g (X.cons t x) = _ from e.self_of_nhds, map_sub,
    ContinuousLinearMap.map_smul_of_tower, sub_add_eq_add_sub, sub_sub]
  apply HasDerivAt.congr_of_eventuallyEq _ e
  have hr := (ramp_sm (birth i) t).diff le_top
  exact (h.water_deriv i hg t x).sub (hr.hasDerivAt.smul (h.send_deriv i t z))

theorem exact_at (x : X 3)
    (hw : ∀ x, CAt (bites.length + 1) (wake γ i g) (X.cons t x))
    (hp : CAt bites.length (skim γ i g) x) :
    aft (foam γ i g) (X.cons t x) +
      deriv (birth i).ramp t • flag i t • pd 0 (Wave.slice (sail i (skim γ i g)) t) x =
      flag i t • pds bites (Wave.slice g t) x := by
  let D := (drum t).restrictScalars ℝ
  let S := deriv (birth i).ramp t • (sendC i t).restrictScalars ℝ
  let u := wake γ i g
  -- Identity to be differentiated n+1 times in z on the slice.
  have e : Wave.slice g t = fun y =>
      Wave.slice (pd 0 u) t y - D (Wave.slice u t y) + S (skim γ i g y) := by
    funext y
    have eqt : Wave.slice (pd 0 u) t y =
        D (Wave.slice u t y) + Wave.slice g t y - S (skim γ i g y) :=
      (Wave.hasDerivAt_slice ((hw y).diff (by simp))).unique (h.wake_deriv i hg ht y)
    rw [eqt]
    abel
  have reg : CAt 2 (pds (teeth.map Fin.succ) u) (X.cons t x) :=
    (hw x).pds _ (by rw [List.length_map]; simp only [bites, List.length_cons]; enat_omega)
  have uc : CAt bites.length u (X.cons t x) := (hw x).lower (by simp)
  have ut : CAt bites.length (pd 0 u) (X.cons t x) := (hw x).pd 0 le_rfl
  have perm : pds (bites.map Fin.succ) (pd 0 u) (X.cons t x) =
      pd 0 (pds (bites.map Fin.succ) u) (X.cons t x) := by
    simpa only [pds_append, pds_cons, pds_nil] using pds_perm (f := u) (x := X.cons t x)
      (List.perm_append_comm (l₁ := bites.map Fin.succ) (l₂ := [0])) (by simpa using hw x)
  have a := Wave.cAt_slice ut
  have b := Wave.cAt_slice uc
  unfold foam
  rw [h.shift_aft i reg, sail_pd i hp, X.cons_zero,
    smul_comm (deriv ..) (flag i t), ← smul_add, e,
    pds_add _ (a.sub (b.clm D)) (hp.clm S), pds_sub _ a (b.clm D), pds_clm _ _ b, pds_clm _ _ hp,
    Wave.pds_slice _ ut, Wave.pds_slice _ uc, perm]
  rfl

end Score
end

/-- Leading flash formula (before final cutoff), without cross coefficient
or division by depth. -/
theorem foam_equation {a : ℝ} {g : ℋ CLight} (hi : Born i) (hg : Weight γ)
    (hf : Freight γ a i g) {x : ℋ (X 4)}
    (ht : Ev (x 0 < (birth i).freeze - 1))
    (hx : Ev (X.tail x ∈ (birth i).parcel.box)) :
    Ev (aft (foam γ i g) x +
      deriv (birth i).ramp (x 0) • flag i (x 0) •
        pd 0 (Wave.slice (sail i (skim γ i g)) (x 0)) (X.tail x) =
      flag i (x 0) • pds bites (Wave.slice g (x 0)) (X.tail x)) := by
  have w := wake_freight hi hg hf
  have p := put_skim hi hf hg
  have hw : Ev (∀ x, CAt ↑(bites.length + 1) (wake γ i g) x) :=
    Ev.forall_iff.mpr fun x => (w.sym hi x).uc _ le_top
  evt [scored, ht, along_continuous hi hf, hw,
       (p.packed.sym (Loom.roster.proper hi).shape hx).uc bites.length le_top]
      with h ht hc hw hp
  simpa using h.exact_at (γ := γ) i hc ht (X.tail x) (fun _ => by simpa using hw _) hp

omit [Loom] in
theorem twist_roll {P : ℋ Parcel} {u : ℋ CLight} {A : ℋ ℝ}
    (hp : Shape P) (h : Roll P u t fastT A) (l : List (Fin 3)) :
    Roll P (pds (l.map Fin.succ) u) t fastT (A * P.tone ^ l.length) := by
  induction l with
  | nil => simpa using h
  | cons j l ih =>
      simp only [List.length_cons, pow_succ, ← mul_assoc]
      exact ih.spatial hp j

omit [Ladder] [Loom] in
theorem foam_supp [Cur] {γ : ℝ} {i : BID} {g : CLight}
    (h : ∀ x, wake γ i g x ≠ 0 → x ∈ cpBody (birth i)) (x : X 4)
    (hx : foam γ i g x ≠ 0) : x ∈ cpBody (birth i) := by
  by_contra n
  have z : wake γ i g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_cpBody (birth i)).isOpen_compl.mem_nhds n] with y hy
    exact not_not.mp (mt (h y) hy)
  apply hx
  rw [foam, pds_congr _ z]
  rw [pds_zero, smul_zero]

/-- Damped displacement fits CP, paying for the n derivatives. -/
theorem foam_cp {a : ℝ} {g : ℋ CLight} (hi : Born i) (hg : Weight γ)
    (hf : Freight γ a i g)
    (cost : K.g.Dom ((birth i).parcel.tone ^ cfg.moments * K.val ^ a) 1) :
    CPAt (birth i) (Source.m rates) (fun t => Real.exp (γ * t)) (foam γ i g) := by
  have w := wake_freight hi hg hf
  have hp := (Loom.roster.proper hi).shape
  refine ⟨w.supp.mono fun h => foam_supp h, fun t => ?_⟩
  refine ((twist_roll hp (freight_roll w t) _).smul hp
    ((flag_sym i t).cost fun _ => Cold.fast_lo)).mono ?_
  unfold fare Birth.damp slotWeight flag
  simp only [teeth, List.length_replicate]
  dominance only [cost]

end Undertow

/-! ## Reply -/

open Undertow

section
variable [Cur]

/-- Natural output normalization: d^(m-1) times the indicial
cross coefficient. -/
def unit (i : BID) (t : ℝ) :=
  cross t * (birth i).d t ^ height

/-- Normalized input. -/
def ratio (i : BID) (f : CLight) (x : X 4) :=
  (unit i (x 0))⁻¹ • f x

def strokes := cfg.moments + 1

/-- Primitive up to dust in z (n+1 times), used as the Duhamel input. -/
def sounding (i : BID) (f : CLight) :=
  (birth i).parcel.liftZT strokes (ratio i f)

def answer (γ : ℝ) (v : BID → CLight) : Reply where
  letter i := skim γ i (sounding i (v i))
  extra i := foam γ i (sounding i (v i))

end

variable [Ladder] [Loom]

variable {γ : ℋ ℝ} {i : ℋ BID} {f : ℋ CLight}

section
variable (i) (t : ℋ ℝ)

omit [Ladder] [Loom] in
theorem dmeas : Ev (0 < (birth i).d t ^ height) :=
  .all (Real.rpow_pos_of_pos (Wedge.depth_pos ..) _)

theorem unit_pos : Ev (0 < unit i t) :=
  ((Cold.cross_pos t).and (dmeas i t)).mono fun h => mul_pos h.1 h.2

theorem unit_lo : K.g.Dom ((birth i).d t ^ height) ‖unit i t‖ := by
  unfold unit
  dominance only [Cold.cross_lo t]

theorem unit_sym : K.g.Sym ⊤ (unit i) t (fun _ => fastT) ((birth i).d t ^ height) := by
  have m := ((Cold.cross_sym t).cost (c' := fun _ => fastT)
    (fun _ => by unfold fastT; dominance only)).mul
      ((Wedge.sym_depth K.g rates (birth i).center t height).cost (fun _ => Cold.fast_lo))
  simp only [one_mul] at m
  exact m

theorem gross (f : ℋ CLight) (x : ℋ (X 4)) :
    Ev (cross (x 0) • flag i (x 0) • ratio i f x = (birth i).d (x 0) • f x) := by
  have pos : Ev (0 < (birth i).d (x 0)) := .all (Wedge.depth_pos ..)
  evt [unit_pos i (x 0), pos] with u pos
  have e : cross (x 0) * flag i (x 0) = (birth i).d (x 0) * unit i (x 0) := by
    rw [flag, unit, mul_left_comm ((birth i).d _), show Source.m rates = 1 + height by
      unfold height; ring, Real.rpow_add pos, Real.rpow_one]
  rw [ratio, smul_smul, e, mul_smul, smul_inv_smul₀ u.ne']

end

omit [Ladder] [Loom] in
theorem sounding_slice [Cur] (i : BID) (f : CLight) (t : ℝ) :
    Wave.slice (sounding i f) t =
      (birth i).parcel.liftZ strokes (Wave.slice (ratio i f) t) := by
  funext x
  unfold Wave.slice sounding Parcel.liftZT
  rw [X.tail_cons]
  rfl

namespace Rcv

variable (hf : Rcv γ i f) (hi : Born i)
include hf hi

theorem unity : Freight γ toll i (ratio i f) := by
  refine ⟨hf.supp.mono (fun h x hx => h x (fun z => hx (by simp [ratio, z]))), ?_⟩
  intro t
  refine ((hf.roll t).smul (Loom.roster.proper hi).shape ((unit_sym i t).inv
    (unit_lo i t) ((unit_pos i t).mono fun h => h.ne'))).mono ?_
  simp only [Real.rpow_zero, one_mul]
  dominance only [dmeas i t]

theorem freight : Freight γ toll i (sounding i f) := by
  have p := (Loom.roster.proper hi).shape
  refine ⟨?_, fun t => (((hf.unity hi).roll t).liftZT p _).mono ?_⟩
  · evt [(hf.unity hi).supp, p.cut_off] with h hc
    intro x hx
    unfold sounding Parcel.liftZT Parcel.liftZ Parcel.sealAt at hx
    constructor
    · by_contra n
      have z := (hc _ n).self_of_nhds
      simp only [Pi.zero_apply] at z
      exact hx (by simp [z])
    · by_contra n
      have z (y) : ratio i f (X.cons (x 0) y) = 0 :=
        not_not.mp fun e => n (h _ e).2
      exact hx (by simp [Parcel.filterAt, Parcel.hear, Parcel.sealAt, Net.ft, Net.synth, z])
  · dominance only [p.tone_lo]

variable {x : ℋ (X 4)}

theorem primitive (hx : Ev (X.tail x ∈ (birth i).parcel.box)) :
    Dust (pds bites (Wave.slice (sounding i f) (x 0)) (X.tail x) - ratio i f x)
      (fare γ toll i (x 0)) := by
  have p := (Loom.roster.proper hi).shape
  have dust := (freight_roll (hf.unity hi) (x 0)).slice.deriv_liftZ p strokes hx
  simp only [X.cons_tail] at dust
  simp only [sounding_slice]
  exact dust

omit hf in
/-- We didn't even need to record the division gain in taking primitives:
the toll already offsets the cost of all n longitudinal derivatives. -/
theorem cost : K.g.Dom ((birth i).parcel.tone ^ cfg.moments * K.val ^ toll) 1 := by
  unfold toll
  change K.g.Dom ((birth i).parcel.tone ^ (10 * srcDepth) * _) _
  refine (((tone_spokes (Loom.roster.proper hi).shape).pow _).mul .refl).trans ?_
  unfold spokes
  dominance only

variable (hg : Weight γ)
include hg

theorem response :
    CPAt (birth i) (Source.m rates) (fun t => Real.exp (γ * t))
      (foam γ i (sounding i f)) :=
  foam_cp hi hg (hf.freight hi) (cost hi)

theorem cap : Capped (foam γ i (sounding i f)) x
    (flag i (x 0) * fare γ 0 i (x 0)) := by
  simp only [fare, Birth.damp, slotWeight, Real.rpow_zero, mul_one]
  refine ((hf.response hi hg).sym hi x).cost (Fin.cases .refl fun j => ?_)
  simp only [X.cons_succ]
  exact (tone_spokes (Loom.roster.proper hi).shape).trans spokes_fast

theorem send : Put (birth i).parcel (skim γ i (sounding i f))
    (slotWeight γ (toll / 2) (birth i).slot) :=
  (put_skim hi (hf.freight hi) hg).widen (by
    unfold slotWeight toll; dominance only)

theorem modest :
    Modest γ i
      (recoil i (skim γ i (sounding i f)) (foam γ i (sounding i f)) - f) := by
  intro x ht e hx
  have d := cold_chunk hi ht hx
  -- Error in leading formula, charging slot price during ramp.
  have a := d.recoil_law hi (hf.send hi hg) (fun ht =>
    Dom.trans (by unfold slotWeight toll; dominance only) (slot_fare i 0 hg ht)) (hf.cap hi hg)
  evrw [foam_equation hi hg (hf.freight hi) e hx] at a
  -- Dust from taking primitives, restoring the same normalization.
  have b := hf.primitive hi hx (-0.01 * α * p)
  have c := (Cold.cross_sym (x 0)).val.smul ((flag_sym i (x 0)).val.smul b)
  simp only [smul_sub] at c
  evrw [gross i f x] at c
  -- Sum and remove a power of depth.
  have pos : Ev (0 < (birth i).d (x 0)) := .all (Wedge.depth_pos ..)
  have sum := a.add (c.trans (by unfold fare toll Birth.damp slotWeight; dominance only))
  simp only [sub_add_sub_cancel, ← smul_sub] at sum
  unfold flag fare Birth.damp slotWeight at sum
  simp only [Pi.sub_apply]
  unfold slotAmp height toll Birth.damp slotWeight
  dominance! only [pos, sum]

end Rcv

/-- Construct a reply from the CP input. -/
public theorem reply (hg : Weight γ) {v : ℋ (BID → CLight)}
    (hv : ∀ i : ℋ BID, Born i → Rcv γ i (v i)) :
    ∃ r : ℋ Reply, Absorbs γ v r :=
  ⟨answer γ v, ⟨⟨fun hi => (hv _ hi).send hi hg, fun hi => (hv _ hi).response hi hg⟩,
    fun hi => (hv _ hi).modest hi hg⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal
