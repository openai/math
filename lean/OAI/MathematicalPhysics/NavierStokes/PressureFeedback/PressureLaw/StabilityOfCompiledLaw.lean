module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Channel
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Statement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Params
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.StabilityTransfer
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Pulse.Studio.Panel
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Climate
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.KernelVolume
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Filter Set Topology

variable [Scale]

open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

/-!
## The pulse-only iteration

Towards panel stability, start with any candidate. By the panel
interface we have wire sends, pulse sensor returns and a pulse
stress (as well as ordinary sliced deliveries).

Implement a Picard iteration responding to the pulse stress only,
through exactly the transfers, skew feedback and passive responses
of the cleared geometry. We analyze it to arbitrary finite depth.

* It realizes transmissions exactly: for each wire, listening by
  its pulse sensor gives exactly the gate applied to the wire's
  source value (including mask here).
* It is invisible to the ordinary sensors.
* It has a precise height bound and is confined to active slots.
* Its residue tends to zero.

Paper III §N5. These properties will allow subtracting this
solution from the original candidate and applying the sliced
stability to the difference.
-/

section Iteration

open Compile
variable [Params] [HarmonicTransfer.FarApart]

namespace Pulse

namespace Studio

variable (s : Studio) {A M : ℝ} {k : ℕ}

lemma sensor_level (i) : Level s.v 8 (s.sensor i) (peak 1.604) :=
  (Costs.print (s.bill_sensor.tab i) s.venue 8).mono (by tfast)

lemma instrument (i) :
    soft.Level s.v 8 (s.C.instrument s.r.v i) (cost 675) :=
  (Costs.profile ((s.graph.bill_instrument s.day).tab i) 8).mono (by tfast)

-- We write the Store domain explicitly when switching drums, avoiding
-- an expensive DefEq check comparing different exponential rates.
lemma pulse_level {f} (b : Bill (place s.v k) f M) (hk : k ≤ 8) :
    Level s.v k (s.pulseOf f) (peak 1.605 * M) := by
  have a : Bill (full.box s.v k) s.actor (peak 1.604) :=
    ⟨show Store s.b.dom _ from s.bill_actor.store, fun i =>
      ((Costs.print (s.bill_actor.tab i) s.venue 8).drop hk).mono (by tfast)⟩
  have t := ((Bill.static (d := full.rate k) b).smul a).tab_total s.board.isOpen
  refine t.mono ?_
  rw [mul_comm M]
  exact fee2 b.nonneg ((fee1 (Real.exp_pos _).le s.graph.wire_size).trans (by tfast))

/-- Purely spatial lane in slot j. -/
def lane (j : s.Slot) : Lane where
  time := (s.slot j).span
  pace := fun _ => ∅
  interval := ordConnected_Icc
  sub := (s.slot_strip j).trans strip_span
  speed := fun _ => empty_subset _

lemma short (j) : Short (s.lane j) (s.slot j).dawn (peak (-1.05)) where
  horizontal _ := rfl
  here := (s.slot j).dawn_mem
  size _ ht := (norm_mono (sub_nonneg.mpr ht.1) (sub_le_iff_le_add'.mpr ht.2)).trans_eq
    (s.width j)

/-- Primitive gain whenever the output is tucked. -/
lemma gain
    {f z : FieldOn AsymptoticVector3} (hf : Level s.v k f A)
    (hz : EqOn z (s.g.L.passive start f) s.b.dom)
    (q : ∀ t ∈ span, s.Quiet t → EqOn (slice z t) 0 s.b.Ω) :
    Level s.v k z (peak (-1.049) * A) := by
  refine Lane.full_horizontal.of_slice s.venue
    ((s.day.natural_passive.reg hf.reg).congr hz)
    (mul_nonneg (Real.exp_pos _).le hf.nonneg) ?_
  intro t ht
  by_cases e : s.Quiet t
  · exact (Tab.zero.congr s.board.openΩ.isOpen (q t ht e)).mono
      (mul_nonneg (Real.exp_pos _).le hf.nonneg)
  · unfold Quiet at e
    push Not at e
    obtain ⟨j, m⟩ := e
    have l := (s.lane j).sub (s.slot j).dawn_mem
    have b := s.day.passive_reset (s.short j)
      ((s.short j).horizontal.level hf)
      (fun _ hx => (hz.symm ⟨s.venue.span l, hx⟩).trans (q _ l (s.dawn_quiet j) hx))
    exact ((b.at_time s.venue ((s.slot j).sub m)).congr s.board.openΩ.isOpen
      (fun _ hx => hz ⟨s.venue.span ht, hx⟩)).mono (fee1 hf.nonneg (by tfast))

end Studio

/-- A studio with one contest and panel candidate. -/
structure Session extends Studio where
  c : Contest σ
  u : Team
  m : FieldOn AsymptoticVector3
  e : ℝ
  contest : c.OK
  team : c.Clear v u
  candidate : toStudio.panel.Candidate v r c u m e

namespace Session
variable (p : Session)

def Y := p.g.response p.v.b.Ω start p.u.Q p.m
def ret := p.readback p.Y
def send := p.outgoing p.c p.Y
def amp := p.boosted p.c p.Y

def delivery := p.C.sliced p.r p.ret
def pulse := p.pulseOf p.amp

/-- Picard iteration. Seed zero velocity. -/
def sound : ℕ → FieldOn AsymptoticVector3
  | 0 => 0
  | n + 1 => p.g.tr p.b.Ω (p.g.L.passive start (p.g.force (sound n) p.pulse))

def fuel (n) := p.g.force (p.sound n) p.pulse

/-- State at iteration n (n+1 rounds). -/
def state (n) := p.g.L.passive start (p.fuel n)

/-- Displacement for that state. -/
def trace (n) := p.g.L.bay start (p.sound (n + 1))

lemma sound_succ (n) : p.sound (n + 1) = p.g.tr p.b.Ω (p.state n) := rfl

/-! ### Preliminary bandwidth

Not necessarily controlled prices here, just a high-order band. -/

lemma nonneg : 0 ≤ p.e := p.candidate.residue.nonneg

variable [Projection]

lemma band_Y : ∃ M, Level p.v 9 p.Y M := by
  obtain ⟨_, b⟩ := p.candidate.band
  have v := p.team.incident.add (p.day.tr p.candidate.support (Level.up b p.venue 9))
  exact ⟨_, p.day.bay v⟩

lemma band_ret : ∃ M, Bill (place p.v 8) p.ret M := by
  obtain ⟨_, z⟩ := p.band_Y
  exact ⟨_, p.store_readback z.reg, fun i => p.day.listen (p.sensor_level i) z⟩

lemma band_send : ∃ M, Bill (place p.v 8) p.send M := by
  obtain ⟨_, z⟩ := p.band_Y
  obtain ⟨_, r⟩ := p.band_ret
  have ex := p.graph.bill_external p.venue p.contest
  have mix : Bill (place p.v 8) (Function.uncurry p.C.mix) _ :=
    ⟨show Store p.b.Ω _ from p.graph.bill_mix.store, fun i => Costs.design (p.graph.bill_mix.tab i) 8⟩
  have q := (mix.mul (r.pull Change.id.snd)).total p.board.openΩ.isOpen
  exact ⟨_, p.graph.store_source p.venue p.day.vie
      (p.graph.bill_instrument p.day).store p.contest z.reg r.store,
    fun i => ((p.day.listen ((p.instrument i).lane full) z).add
      (Costs.design (ex.tab i) 8)).add (q.tab i)⟩

lemma band_amp : ∃ M, Bill (place p.v 8) p.amp M := by
  obtain ⟨_, z⟩ := p.band_send
  exact ⟨_, p.graph.mask_level p.day z⟩

lemma band_pulse : ∃ M, Level p.v 8 p.pulse M := by
  obtain ⟨_, z⟩ := p.band_amp
  exact ⟨_, p.pulse_level z le_rfl⟩

lemma band_delivery : ∃ M, soft.Level p.v 8 p.delivery M := by
  obtain ⟨_, r⟩ := p.band_ret
  have z := p.graph.bill_end p.day
  have d : Bill (soft.box p.v 8) (p.C.endDelivery p.r) _ :=
    ⟨show Store p.b.dom _ from z.store, fun i => Costs.profile (z.tab i) 8⟩
  exact ⟨_, ((Bill.static (d := soft.rate 8) (r.pull p.graph.taps_var)).smul d).tab_total
    p.board.isOpen⟩

lemma stress :
    EqOn (p.panel.stress p.v p.r p.c p.u p.m)
      (p.delivery + p.pulse) p.b.dom :=
  p.delivery_eq p.band_Y.choose_spec.reg p.contest

omit [Projection] in
lemma state_support (n) : p.b.Holds p.v.W (p.state n) :=
  p.day.natural_passive.holds
    (p.day.holds_force ((p.holds_pulse p.amp).mono p.venue.cover))

lemma band_sound (n) : ∃ M, Level p.v 7 (p.sound n) M := by
  induction n with
  | zero => exact ⟨_, Tab.zero⟩
  | succ n ih =>
    obtain ⟨_, v⟩ := ih
    have f := p.day.force v p.band_pulse.choose_spec
    exact ⟨_, p.day.tr (p.state_support n) (p.day.passive f)⟩

lemma band_fuel (n) : ∃ M, Level p.v 7 (p.fuel n) M :=
  ⟨_, p.day.force (p.band_sound n).choose_spec p.band_pulse.choose_spec⟩

lemma band_state (n) : ∃ M, Level p.v 7 (p.state n) M :=
  ⟨_, p.day.passive (p.band_fuel n).choose_spec⟩

lemma payload (n) : p.b.Payload (p.state n) :=
  ⟨(p.band_state n).choose_spec.reg, p.venue.pack (p.state_support n)⟩

lemma trace_reg (n) : RegularOn (p.trace n) p.b.dom :=
  p.day.natural_bay.reg (p.band_sound (n + 1)).choose_spec.reg

lemma coefficient (i) : RegularOn (p.amp i) p.b.Ω :=
  p.band_amp.choose_spec.store.slice i

/-! ### Rendering the iteration -/

open Studio

variable (l : p.Leaf)

/-- Actor-side instantaneous stress. -/
def message (x) := p.amp l.1 x • (p.shot l.1).lead (p.src l.1) (p.pre l) x

def forceLead := -(p.shot l.1).divT (p.message l)
def transferLead := (p.shot l.1).tr p.b.Ω (p.forceLead l)

lemma source : Source p.b.Ω (p.message l) :=
  (p.fresh l).smul_left (p.coefficient l.1)

lemma compact : Source p.b.Ω (p.forceLead l) :=
  ((p.shotOK _).watch_adj p.board.openΩ (p.source l)).src.neg

lemma paints_pulse :
    p.Paints l playLevel p.pulse (fun s x => p.shape.play s • p.message l x) := by
  intro x hx
  have r i := (p.paints_actor i l x hx).smul (Loop.Soft.const (p.amp i x))
  have a := p.band_amp.choose_spec.store.static.smul p.bill_actor.store
  have w := a.comp (.const (RegularOn.id.prod (.const x))) (fun _ _ ht => ⟨ht, hx⟩)
  refine render_total w ((r l.1).lead ?_) ?_
  · intro t _
    simp only [hit, mul_one, message]
    exact smul_comm ..
  · intro i ne
    simpa [miss ne] using r i

/-- The effective lead stress is always the same: even with velocity
feedback, only the actuator input contributes at this order. -/
lemma paints_state (n) :
    p.Paints l stateLevel (p.state n)
      (fun s x => intervalIntegral 0 s p.shape.play • p.forceLead l x) := by
  have step {n L} (h : p.Paints l stateLevel (p.sound n) L) :=
    ((p.paints_pulse l).force h p.band_pulse.choose_spec.reg (p.source l).reg).passive
      p.shape.play_shape.ni
  induction n with
  | zero => exact step (n := 0) (L := 0) (fun _ _ => .zero)
  | succ n ih => exact step (n := n + 1) (ih.tr_scaled (p.payload n) (p.compact l))

lemma paints_trace (n) :
    p.Paints l readLevel (p.trace n)
      (fun s x => intervalIntegral 0 s
        (fun t => intervalIntegral 0 t p.shape.play) • p.transferLead l x) :=
  ((p.paints_state l n).tr_scaled (p.payload n) (p.compact l)).bay
    (p.shape.play_shape.ni.intervalIntegral_right ordConnected_uIcc left_mem_uIcc)

lemma state_quiet (n) (t) (ht : t ∈ span) (q : p.Quiet t) :
    EqOn (slice (p.state n) t) 0 p.b.Ω :=
  fun _ hx => (p.paints_state (Index.decode 0) n _ hx).wave.mute (p.venue.span ht) q

lemma inaudible {W : FieldOn AsymptoticMatrix3} {x} (n) (hx : x ∈ p.b.Ω)
    (w : p.Guide (fun t => W (t, x))) :
    p.g.listen start finish W (p.trace n) x = 0 :=
  (p.paints_trace (Index.decode 0) n).listen_zero (p.trace_reg n) hx (p.slot_soft w)

/-- Exact pulsed gate identity (Paper III N5 transmission and
cancellation; here with no remainder). -/
theorem action (n i) :
    EqOn (p.readback (p.trace n) i) (p.C.gate p.v p.r.v i (p.amp i)) p.b.Ω := by
  intro x hx
  -- Sum over repetitions of each leaf, then keep only leaves on wire i.
  have w := (p.bill_sensor.tab i).reg
  have y := p.trace_reg n
  have rpt l := report_watch (p.paints_sensor i l) (p.paints_trace l n) w y hx
  have a := listen_grouped w y (p.wave_sensor i) hx i (fun l ne =>
    (rpt l).trans (watch_zero _ (by simp [returnLead, miss ne.symm]) _))

  -- Compare with the gate's binomial expansion.
  have g := p.graph.gate_runs p.venue p.vie (fun k => (p.day.tab_dir k).reg) i
  refine a.trans (Eq.trans ?_
    (g.expand (p.coefficient i) (Nat.lt_succ_of_le (p.graph.degree i)) hx).symm)
  rw [total_fintype]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have z := rpt (i, j)
  rw [show p.returnLead i (i, j) = (p.shot i).lead (p.dst i) (p.post (i, j)) from by
    funext y
    rw [returnLead, hit (i, j), one_smul]] at z
  exact z

/-! ### Small residue

The new-state score recurrence contracts by the short primitive
gain on every difference of iterates. -/

variable {A : ℝ}

lemma decay {n} (b : Level p.v 7 (p.state (n + 1) - p.state n) A) :
    Level p.v 7 (p.state (n + 2) - p.state (n + 1)) (peak (-1) * A) := by
  have f : Level p.v 7 (p.fuel (n + 2) - p.fuel (n + 1)) (cost 545 * A) :=
    p.day.force_diff (W := p.pulse) (p.day.tr_diff
      (p.state_support _) (p.state_support _) (p.payload _).reg b)
  refine (p.gain f ?_ ?_).mono (fee2 b.nonneg (by tfast))
  · exact (p.day.natural_passive.sub (p.band_fuel _).choose_spec.reg
      (p.band_fuel _).choose_spec.reg).symm
  · intro t ht q x hx
    exact (congrArg₂ (· - ·) (p.state_quiet _ _ ht q hx) (p.state_quiet _ _ ht q hx)).trans
      (sub_self _)

/-- The residual can be made arbitrarily small. -/
lemma residual_small {ε : ℝ} (pos : 0 < ε) :
    ∃ n, Level p.v 7 (p.state (n + 1) - p.state n) ε := by
  let P D := ∃ n, Level p.v 7 (p.state (n + 1) - p.state n) D
  have init : ∃ D, P D := ⟨_, 0, (p.band_state 1).choose_spec.sub (p.band_state 0).choose_spec⟩
  obtain ⟨D, e, n, b⟩ := tighten (r := peak (-1)) pos (Real.exp_pos _).le (by tfast) init
    (fun _ _ ⟨n, b⟩ => ⟨n + 1, (p.decay b).mono le_sup_left⟩)
  exact ⟨n, b.mono e⟩

/-- Uniform slot-height bound in terms of the wire sends. -/
lemma height (b : Bill (place p.v 1) p.send A) (n) :
    Level p.v 0 (p.state n) (peak 0.56 * A) := by
  have a : Bill (place p.v 1) p.amp (cost 545 * A) :=
    p.graph.mask_level p.day b
  have z : Level p.v 1 p.pulse (peak 1.605 * (cost 545 * A)) :=
    p.pulse_level a (by decide)
  have step n (x : Level p.v 0 (p.sound n) (peak 0.56 * A)) :
      Level p.v 0 (p.state n) (peak 0.56 * A) :=
    have m : Level p.v 0 (p.fuel n) (peak 1.606 * A) :=
      (p.day.force x z).mono
        (max_le (fee2 b.nonneg (by tfast)) (fee3 b.nonneg (by tfast)))
    (p.gain m (fun _ _ => rfl) (p.state_quiet n)).mono (fee2 b.nonneg (by tfast))
  induction n with
  | zero => exact step _ (Tab.zero.mono (mul_nonneg (Real.exp_pos _).le b.nonneg))
  | succ n ih => exact step _ (p.day.tr (p.state_support n) ih)

end Session

end Pulse

end Iteration

/-!
## Pulse residuals and rejection; closing panel stability

Paper III §N5. Subtract the pulse iteration from the panel
candidate to obtain a background state. Its residue in the momentum
equation, with only sliced deliveries remaining, is controlled by
the panel residue and a little slack.

* Outgoing messages: by invisibility, same as they would have
  been on this background (still using the given wire returns).
* Difference of given returns from gates applied to these
  messages (with masks): by exact pulse action, exactly the pulse
  sensors on the background.

Show these sensor readings are small: the background has a local
model on each slot, soft enough to be rejected by the sensors,
and with controlled error. Thus the background, returns, messages
qualify to enter the stability for the sliced channel; this bounds
also the messages, hence the height of the pulse part. The final
test uses that the pulses stay in the active slots.
-/

lemma Tab.limit
    {X : Type} {X₀ : ℕ → Type} [Model X X₀]
      [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
      [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {b : Box X} {f : X → Y} {A : ℝ} {ι : Type*} {l : Filter ι} [l.NeBot] {m : ι → ℝ}
    (w : Tendsto m l (𝓝 A)) (e : ∀ᶠ i in l, Tab b f (m i)) : Tab b f A := by
  obtain ⟨_, b₀⟩ := e.exists
  refine ⟨b₀.reg, ge_of_tendsto w (e.mono (fun _ => Tab.nonneg)), fun _ hx ht =>
    MixedJet.of_bound (b₀.pass _ hx ht).reg (fun _ _ hu hv len => ?_)⟩
  exact ge_of_tendsto w (e.mono fun _ b => (b.pass _ hx ht).bound _ _ hu hv len)

open Compile
namespace ClearDay

variable [Params] {v : Venue} {r : Cut} {d : Lane}
variable {m Q : FieldOn AsymptoticVector3} {W : FieldOn AsymptoticMatrix3}
variable [HarmonicTransfer.FarApart] [Projection]

/-- The background has soft forcing programs but arbitrary incident,
and small momentum residual. Model its displacement on a short lane by
soft fields. The error includes an integration length gain.

This only requires the stress W to be soft; no other property of the
programs or of the pulses is used here. -/
lemma model (h : ClearDay v r)
    {A B C D : ℝ} {a} (s : Short d a (peak (-1.05)))
    (hw : v.b.Holds v.W m) (sw : v.b.Holds v.W W)
    (hm : Level v 7 m A) (hQ : Level v 7 Q B)
    (hW : soft.Level v 8 W C)
    (pos : 0 < D)
    (residual : Level v 7 (r.v.g.residue v.b.Ω start Q m W) D)
    (localQ : d.Level v 7 Q (cost 548 * D)) :
    ∃ z M, soft.Level v 7 z M ∧
      d.Level v 7 (r.v.g.response v.b.Ω start Q m - z) (peak (-1.049) * D) := by
  let actual := r.v.g.vo v.b.Ω Q m
  let approx := r.v.g.tr v.b.Ω
  have v0 := hQ.add (h.tr hw hm)
  have f0 := h.force v0 (hW.lane full)
  have ha := d.sub s.here

  have vel {m' R} (w : v.b.Holds v.W m') (err : d.Level v 7 (m - m') R) (ge : D ≤ R) :
      d.Level v 7 (actual - approx m') (cost 548 * R) := by
    unfold actual Vie.vo
    rw [add_sub_assoc]
    exact (localQ.add (h.tr_diff hw w hm.reg err)).mono
      (max_le (mul_le_mul_of_nonneg_left ge (Real.exp_pos _).le)
        (le_mul_of_one_le_left err.nonneg (one_le_cost _)))

  -- Improve a soft model m' up to error floor D. Insert it into
  -- the transfer force and restart, discarding any new incident.
  -- Only model differences need quantitative estimates.
  let P R := ∃ m' M, v.b.Holds v.W m' ∧ soft.Level v 7 m' M ∧ d.Level v 7 (m - m') R
  have init : ∃ R, P R :=
    ⟨A, 0, 0, .zero, .zero, by rw [sub_zero]; exact s.horizontal.level hm⟩
  have step : ∀ R, D < R → P R → P (peak (-1) * R ⊔ D) := by
    rintro R ge ⟨m', M, w, u, err⟩
    obtain ⟨_, good⟩ := h.passive_patch ha f0 (h.force (h.tr w u) hW)
    refine ⟨_, _, ?_, good, ?_⟩
    · exact (h.natural_passive.holds (h.holds_force sw)).sub
        ((h.natural_passive_at ha).holds ((h.holds_force sw).sub (h.holds_force sw)))
    · rw [← sub_add]
      have short := h.passive_short s (h.force_diff (W := W) (vel w err ge.le))
      exact ((s.horizontal.level residual).add short).mono
        (max_le le_sup_right ((fee3 err.nonneg (by tfast)).trans le_sup_left))

  obtain ⟨R, l, m', M, w, u, e⟩ := tighten pos (Real.exp_pos _).le (by tfast) init step
  obtain ⟨_, z⟩ := h.bay_patch ha v0 (h.tr w u)
  refine ⟨_, _, z, ?_⟩
  change d.Level v 7 (r.v.g.L.bay start actual - (r.v.g.L.bay start actual - _)) _
  rw [sub_sub_cancel]
  exact (h.bay_short s (vel w (e.mono l) le_rfl)).mono (fee2 pos.le (by tfast))

end ClearDay

variable [Params] [HarmonicTransfer.FarApart]

namespace Pulse

/-! ### Background rejection -/

namespace Studio
variable (s : Studio)
variable {y : FieldOn AsymptoticVector3}

lemma per_slot (j i) {z : FieldOn AsymptoticVector3} {A D : ℝ}
    (model : soft.Level s.v 7 z A)
    (err : (s.lane j).Level s.v 7 (y - z) D) :
    LevelX s.v 6
      (s.g.listen (s.slot j).dawn (s.slot j).dusk (s.sensor i) y)
      (peak (-1.05) * (cost 550 * peak 1.604 * D)) := by
  have t := s.short j
  have w := t.horizontal.level ((s.sensor_level i).drop (j := 6) (by decide))
  have l := s.day.watch w err
  have at_right := (t.integrate s.venue l).at_time s.venue (s.slot j).dusk_mem
  refine at_right.congr s.board.openΩ.isOpen (fun x hx => ?_)
  have a := (s.lane j).ok (k := 0) s.venue
  have d := (natural_integrate s.board (a.subset t.here)).duct.comp (s.vie.duct_watch s.board w.reg)
  have hp : ((s.slot j).dusk, x) ∈ s.b.dom := ⟨a.subset (s.slot j).dusk_mem, hx⟩
  conv_lhs => rw [← sub_add_cancel y z]
  refine (d.add err.reg model.reg hp).trans (add_eq_left.mpr ?_)
  apply blind_slot hx (s.wave_sensor i x hx)
  intro k hk
  have c : soft.Level s.v 6 (partialSpace (asymptoticUnitVec k) z) (cost 549 * A) :=
    (model.charge s.board.isOpen (soft.bid.box hk)).congr s.board.isOpen
      (fun _ p => partialSpace_eq_dirDerivWithin (model.reg.regAt (s.board.isOpen.mem_nhds p)) _)
  exact c.soft Subset.rfl (s.lane j).sub
    (fun _ ht => s.pace (s.slot_strip j ht)) hx

/-- Background rejection by the wire pulse sensors. -/
lemma reject {D : ℝ} (nn : 0 ≤ D) (hy : RegularOn y s.b.dom)
    (model : ∀ j, ∃ z M, soft.Level s.v 7 z M ∧
      (s.lane j).Level s.v 7 (y - z) (peak (-1.049) * D)) (i) :
    LevelX s.v 6 (s.readback y i) (peak (-0.4) * D) := by
  have p := listen_slots (s.sensor_level i).reg hy
    (s.wave_sensor i)
  have slot j := s.per_slot j i (model j).choose_spec.choose_spec.1
    (model j).choose_spec.choose_spec.2
  refine ((Tab.total s.board.openΩ.isOpen p.1 slot).congr s.board.openΩ.isOpen p.2).mono ?_
  refine (fee1 ?_ s.size_slot).trans ?_
  · positivity
  · simp only [← mul_assoc]
    exact fee1 nn (by tfast)

end Studio

/-! ### Splitting -/

namespace Session
variable (p : Session)

/-- Background after subtracting the pulse-only state. -/
def rest (n) := p.m - p.state n

def velocity (n) := p.g.vo p.b.Ω p.u.Q (p.rest n)
def displacement (n) := p.g.L.bay start (p.velocity n)
def residue (n) := p.g.residue p.b.Ω start p.u.Q (p.rest n) p.delivery

variable [Projection]

lemma band_rest (n) : ∃ M, Level p.v 7 (p.rest n) M := by
  obtain ⟨_, m⟩ := p.candidate.band
  obtain ⟨_, s⟩ := p.band_state n
  exact ⟨_, (Level.up m p.venue 7).sub s⟩

omit [Projection] in
lemma support (n) : p.b.Holds p.v.W (p.rest n) :=
  p.candidate.support.sub (p.state_support n)

lemma budget (n) : ∃ M, p.C.Budget p.v (p.rest n) p.ret p.send M := by
  obtain ⟨a, m⟩ := p.band_rest n
  obtain ⟨b, r⟩ := p.band_ret
  obtain ⟨c, z⟩ := p.band_send
  refine ⟨a ⊔ (b ⊔ c), (m.drop (by decide)).mono le_sup_left, fun i => ?_, fun i => ?_⟩
  · exact (LevelX.drop (r.tab i) ((p.graph.upper i).2.trans (by decide))).mono
      (le_sup_left.trans le_sup_right)
  · exact (LevelX.drop (z.tab i) ((p.graph.lower i).2.trans (by decide))).mono
      (le_sup_right.trans le_sup_right)

lemma band_velocity (n) : ∃ M, Level p.v 7 (p.velocity n) M :=
  ⟨_, p.team.incident.add (p.day.tr (p.support n) (p.band_rest n).choose_spec)⟩

lemma split_velocity (n) :
    EqOn (p.g.vo p.b.Ω p.u.Q p.m)
      (p.velocity n + p.sound (n + 1)) p.b.dom := by
  have e := p.day.moving.add
    ⟨(p.band_rest n).choose_spec.reg, p.venue.pack (p.support n)⟩ (p.payload n)
  rw [show p.rest n + p.state n = p.m from sub_add_cancel ..] at e
  unfold Session.velocity Vie.vo
  rw [add_assoc, p.sound_succ]
  exact fun _ hp => congrArg₂ (· + ·) (show p.u.Q _ = _ from rfl) (e hp)

lemma split_momentum (n) :
    EqOn (p.g.force (p.g.vo p.b.Ω p.u.Q p.m)
        (p.panel.stress p.v p.r p.c p.u p.m))
      (p.g.force (p.velocity n) p.delivery + p.fuel (n + 1)) p.b.dom := by
  have d := (p.day.duct.congr p.stress).trans
    (p.day.duct.add p.band_delivery.choose_spec.reg p.band_pulse.choose_spec.reg)
  intro x hx
  rw [show p.fuel (n + 1) = p.g.force (p.sound (n + 1)) p.pulse from rfl]
  rw [Pi.add_apply, Vie.force, Vie.force, Vie.force, p.split_velocity n hx, Pi.add_apply,
    Matrix.mulVec_add, d hx, Pi.add_apply, add_sub_add_comm]

lemma residue_bound {n ε} (tail : Level p.v 7 (p.state (n + 1) - p.state n) ε) :
    Level p.v 7 (p.residue n) (p.e ⊔ ε) := by
  have b := p.day.force (p.band_velocity n).choose_spec (p.band_delivery.choose_spec.lane full)
  have d := p.day.natural_passive
  have e := (d.congr (p.split_momentum n)).trans (d.add b.reg (p.band_fuel (n + 1)).choose_spec.reg)
  rw [← state] at e
  refine (p.candidate.residue.add tail).congr p.board.isOpen (fun x hx => ?_)
  change p.m x - p.state n x - p.g.L.passive start (p.g.force (p.velocity n) p.delivery) x =
    _ - p.g.L.passive start _ x + (_ - _)
  rw [e hx, Pi.add_apply, ← sub_sub, ← add_sub_assoc, sub_add_cancel, sub_right_comm]

lemma displacement_reg (n) : RegularOn (p.displacement n) p.b.dom :=
  p.day.natural_bay.reg (p.band_velocity n).choose_spec.reg

lemma split_displacement (n) :
    EqOn p.Y (p.displacement n + p.trace n) p.b.dom := by
  have d := p.day.natural_bay
  exact (d.congr (p.split_velocity n)).trans
    (d.add (p.band_velocity n).choose_spec.reg (p.day.moving.reg (p.payload n)))

lemma split_listen (n) {W} (hw : RegularOn W p.b.dom) :
    EqOn (p.g.listen start finish W p.Y)
      (p.g.listen start finish W (p.displacement n) +
        p.g.listen start finish W (p.trace n)) p.b.Ω :=
  p.day.vie.listen_split p.venue hw (p.displacement_reg n) (p.trace_reg n)
    (p.split_displacement n)

/-- Ordinary readings do not hear the pulse part, hence the outgoing
messages still serve for the background send relation. -/
lemma same_send (n i) :
    EqOn (p.send i) (p.C.send p.v p.r.v p.c p.u (p.rest n) p.ret i)
      p.b.Ω := by
  intro x hx
  let w := p.C.instrument p.r.v i
  have m := p.graph.bill_instrument p.day
  have a := p.guide hx (m.tab i)
  have e : p.g.listen start finish w p.Y x =
      p.g.listen start finish w (p.displacement n) x :=
    (p.split_listen n (m.tab i).reg hx).trans
      (add_eq_left.mpr (p.inaudible n hx a))
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) e (Eq.refl (p.C.external p.c i x)))
    (Eq.refl (total fun j => p.C.mix i j x * p.ret j x))

/-- Exact pulse action: wire fault in the sliced channel equals listening
to just the background with the wire's pulse sensor. -/
lemma pulse_action (n i) :
    EqOn (p.ret i - p.C.gate p.v p.r.v i (p.amp i))
      (p.readback (p.displacement n) i) p.b.Ω := by
  intro x hx
  have a := p.split_listen n (p.sensor_level i).reg hx
  exact sub_eq_iff_eq_add.mpr (a.trans (congrArg₂ (· + ·)
    (Eq.refl (p.readback (p.displacement n) i x)) (p.action n i hx)))

lemma background {E : ℝ} (pos : 0 < E) (ge : p.e ≤ E) :
    ∃ n, p.C.Background p.v p.r p.c p.u (p.rest n) p.ret p.send
      (E ⊔ peak (-0.4) * (p.c.size ⊔ E)) := by
  obtain ⟨n, t⟩ := p.residual_small pos
  have r : Level p.v 7 (p.residue n) E := (p.residue_bound t).mono (max_le ge le_rfl)
  refine ⟨n, pos.trans_le le_sup_left, p.budget n, p.support n,
    p.band_ret.choose_spec.store, p.band_send.choose_spec.store, p.same_send n,
    (r.drop (by decide)).mono le_sup_left, ?_⟩
  let D := p.c.size ⊔ E
  have dp : 0 < D := pos.trans_le le_sup_right
  intro i
  suffices l : LevelX p.v 6 (p.readback (p.displacement n) i) (peak (-0.4) * D) by
    exact ((l.drop (p.graph.upper i).2).congr p.board.openΩ.isOpen
      (p.pulse_action n i)).mono le_sup_right
  refine p.reject dp.le (p.displacement_reg n) (fun j => ?_) i
  have s := p.short j
  refine p.day.model s (p.support n)
    ((p.graph.holds_sliced p.day).mono (p.venue.core.trans p.venue.cover))
    (p.band_rest n).choose_spec p.team.incident p.band_delivery.choose_spec dp
    (r.mono le_sup_right) ?_
  exact s.horizontal.of_slice p.venue (p.team.incident (k := 7)).reg
    (mul_nonneg (Real.exp_pos _).le dp.le)
    (fun _ ht => (p.team.tag ((p.lane j).sub ht)
      (p.active ht)).mono
      (mul_le_mul_of_nonneg_left le_sup_left (Real.exp_pos _).le))

/-! ### Finishing -/

lemma score_tail (n) (inactive : ¬ Active p.c.instant) :
    p.c.score p.v p.u (p.state n) = 0 := by
  have q : p.Quiet p.c.instant := fun j m =>
    inactive (p.active ((p.slot j).sub m))
  exact (labelIntegral_congr (fun x hx => show
    p.u.probe x ⬝ᵥ p.state n (p.c.instant, x) = 0 from by
      rw [show p.state n (p.c.instant, x) = 0 from p.state_quiet n _ p.contest.instant q hx,
        dotProduct_zero])).trans labelIntegral_zero

variable (stable : p.C.Sliced p.v p.r p.c p.u)
include stable

lemma with_slack (E : ℝ) (e : p.e < E) :
    Level p.v 0 p.m (cost 697 * (p.c.size ⊔ E)) ∧
    p.c.Win p.v p.u p.m (cost 697 * E) := by
  have pos := p.nonneg.trans_lt e
  have nn := p.contest.nonneg
  obtain ⟨n, bg⟩ := p.background pos e.le
  obtain ⟨b, win⟩ := stable _ _ _ _ bg
  have d := pos.le.trans (le_sup_right (a := p.c.size))
  rw [← sup_assoc, sup_eq_left.mpr
    (mul_le_of_le_one_left d (by tfast : peak (-0.4) ≤ 1))] at b

  have height : Level p.v 0 (p.state n) (peak 0.57 * (p.c.size ⊔ E)) := by
    have u := p.height ⟨bg.z_store, fun i => (b.sends i).drop
      (le_trans (by decide) (p.graph.lower i).1)⟩ n
    exact u.mono (fee2 d (by tfast))

  rw [show p.m = p.rest n + p.state n from (sub_add_cancel ..).symm]
  refine ⟨((b.state.drop (by decide)).add height).mono
    (max_le (fee1 d (by tfast)) (fee1 d (by tfast))), win.of_gap ?_ ?_⟩

  -- Score of the pulse is supported on active slots. Finally the
  -- cost of the background faults is absorbed even by ordinary tolerance.
  · rw [p.venue.score_add p.contest.instant p.team.probe.reg
      ⟨b.state.reg, p.venue.pack bg.support⟩ (p.payload n), add_sub_cancel_left]
    by_cases active : Active p.c.instant
    · refine (p.venue.norm_score p.contest.instant p.team.probe height
        (p.payload n).packed).trans ((fee3 d
        (by tfast : _ ≤ peak 0.60)).trans ?_)
      rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
      exact max_le_max (p.contest.active active) (fee1 pos.le (by tfast))
    · rw [p.score_tail n active, norm_zero]
      exact (mul_nonneg (Real.exp_pos _).le pos.le).trans le_sup_right
  · rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le, ← mul_assoc,
      mul_max_of_nonneg _ _ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    exact max_le ((fee1 pos.le (by tfast)).trans le_sup_right)
      (max_le_max ((fee1 nn (by tfast)).trans p.contest.tol) (fee1 pos.le (by tfast)))

lemma result :
    Level p.v 0 p.m (cost 697 * (p.c.size ⊔ p.e)) ∧
    p.c.Win p.v p.u p.m (cost 697 * p.e) := by
  have l : Tendsto id (𝓝[>] p.e) (𝓝 p.e) := tendsto_id.mono_left nhdsWithin_le_nhds
  have w := (eventually_mem_nhdsWithin : ∀ᶠ E in 𝓝[>] p.e, p.e < E).mono (p.with_slack stable)
  exact ⟨.limit ((tendsto_const_nhds.max l).const_mul _) (w.mono (fun _ => And.left)),
    ge_of_tendsto (tendsto_const_nhds.max (l.const_mul _)) (w.mono (fun _ => And.right))⟩

end Session

theorem Studio.stable [Projection] (s : Studio)
    {c : Contest s.σ} {u : Team} (ok : c.OK) (data : c.Clear s.v u)
    (hs : s.C.Sliced s.v s.r c u) :
    s.panel.Stable s.v s.r c u := by
  intro m e y
  let p : Session := ⟨s, c, u, m, e, ok, data, y⟩
  exact p.result hs

end Pulse
end PressureFeedback.PressureLaw

end

/-! ## Wiring of the compiler -/

public section

namespace PressureFeedback.PressureLaw
open Analysis.AsymptoticField

theorem step_compile [Projection] :
    WStep (HarmonicTransfer.FarApart GateTheory) (: CompilerLaw) := by
  filter_upwards
  intros
  constructor
  intro v g c matchup ι κ σ _ _ _ C ok
  obtain ⟨sh⟩ := (inferInstance : Nonempty Pulse.Shapes)
  let p : Pulse.Studio :=
    { ι, κ, σ, C, v, r := c, graph := ok, day := matchup.clear, shape := sh }
  refine ⟨p.panel, p.panel_ok, ?_⟩
  intro t s u ht teams stable
  exact p.stable ht (teams.clear ht) (Slice.transfer matchup ok ht teams stable)

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
