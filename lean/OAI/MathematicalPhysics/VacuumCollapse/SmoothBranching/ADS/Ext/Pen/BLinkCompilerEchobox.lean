module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BLinkCompilerPipes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerPeeled
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisButton
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Echo box

The key closure step of the pen compiler for ADS exterior expansions
(cf. bchirp, also breact).

We work at an address (hard label and lane on a wing, or mask on a
wing). Suppose the oscillator kernel and optics there are implemented
mode by mode by **buttons** and lights. We require their coefficients to
be given on the spot aperture in terms of a fixed (frequency-independent)
**plate**, up to shifts (including restoring the slot phase representative).
The plate is encodable in gilded coefficients. All this only on pertinent
harmonics.

Then, in a glinting wave grammar which meets screening tests,
*spores preserve waves of this address*. In particular the kernel
operations will apply on the grammar.

One issue is **crossing**: calibration can be done in windows with a
local description not necessarily in slot coordinates, and individually
at frequencies (and with distinguished phases). How then can an operation
encode in the wave grammar, even using streams along the rulings?

We exhibit exact equations ("ripples") of the response pulled back along
spots. We can inscribe simultaneously in all settings of the spectator,
clocks etc. Moreover, to compute mode by mode at one fit, we can
keep to **a single ruling**. In particular on the mask wing we can use
a fixed choice of spots, not tracking the change of mask clock: the
mode law at a fit describes the mode itself. All frequencies reassemble
with common stream coefficients.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false

@[expose] public section
noncomputable section

open DSL ZoomCalc Axis
open Score (Cases Gr Board)
variable [Zoom] {t : Tune} {σ β ρ : Type} {s : Staff}

/-! ## Common interface on hard and mask -/

namespace Address

variable (r : Rig t σ β ρ s)

abbrev step (I : Address s) := t.key (I.axis r)

def Foot : Address s → Cases β ρ → Clocks t.key → K4 → Prop
  | .hard e i _, b, θ, x => (r.snap b).hardFoot e i x (θ r.seat.tile 0) (θ r.seat.mask 0)
  | .mask e, b, θ, x => (r.snap b).maskFoot e x (θ r.seat.tile 0)

/-- Pertinent harmonic. -/
def Hear : (I : Address s) → Hornet (I.step r) → Clock (I.step r) → Prop
  | .hard _ _ h, _, κ => κ = h.band
  | .mask _, H, κ => H.plan.Has κ

/-- Siren: phase representative. -/
def siren : Address s → Cases β ρ → Spot → KC
  | .hard e i h, b, q => (r.snap b).rep e i h q
  | .mask _, _, _ => 1

/-- Frequency modulation 1/j at mask. -/
def tilt : (I : Address s) → Clock (I.step r) → KC
  | .hard .., _ => 1
  | .mask _, κ => (κ (0 : Fin 1) : KC)⁻¹

/-- Single application of this multiplier. -/
def turn : Address s → Sheet β t.key ρ → Sheet β t.key ρ
  | .hard .., y => y
  | .mask _, y => r.turn y

/-- A waveform at this axis. -/
abbrev sound (I : Address s) (y : Sheet β t.key ρ) (b : Cases β ρ) (θ : Clocks t.key) :
    Clock (I.step r) × K4 → KC :=
  Clocks.focus (I.axis r) (y.slice b) θ

theorem siren_ne (I : Address s) (b q) :
    I.siren r b q ≠ 0 := by
  cases I
  · exact KC.phase_ne_zero _
  · exact one_ne_zero

theorem sound_here (I : Address s) (y b θ x) :
    I.sound r y b θ (θ (I.axis r), x) = y.slice b (θ, x) := by
  unfold sound Clocks.focus
  rw [Function.update_eq_self]

theorem pull_eq (I : Address s) (y b θ q) :
    I.pull r y b θ q =
      I.sound r y b θ (θ (I.axis r), (r.snap b).hit I.wing q) / I.siren r b q := by
  rw [sound_here]
  cases I
  · rfl
  · exact (div_one _).symm

theorem lit_iff (I : Address s) (y) :
    I.Lit r y ↔ ∀ b θ x, y.slice b (θ, x) ≠ 0 → I.Foot r b θ x := by
  cases I <;> exact Iff.rfl

variable {r} {I : Address s} {b : Cases β ρ} {θ : Clocks t.key}
  {q : Spot} {g : Stave.Gear}

theorem Lit.mode {y} (hl : I.Lit r y) {κ x} (hx : Clock.mode (I.sound r y b θ) κ x ≠ 0) :
    I.Foot r b θ x := by
  cases I
  · exact hl.hard_mode hx
  · exact hl.mask_mode hx

theorem lifts_siren [SpotTheory] (hb : (r.snap b).Built r.key g) :
    Lifts (I.siren r b) := by
  cases I
  · exact hb.spotAPI.lifts.rep _ _ _
  · exact .const _

theorem Fit.aperture (hf : I.Fit r b θ q) : (r.snap b).face I.wing q := by
  cases I
  · exact hf.face.1
  · exact hf.face

variable [Stave.Theory] [Stave.ShadeTheory]

theorem Fit.slide (hf : I.Fit r b θ q) (hb : (r.snap b).Built r.key g) {u}
    (hs : ((r.snap b).wing I.wing).Pass q.l q.r u) :
    I.Fit r b θ (q.slide u) := by
  refine ⟨hf.tile, hf.mask, ?_⟩
  cases I
  · exact hb.live_slide hf.face hs
  · exact hb.face_slide hf.face hs

theorem Fit.channel (hf : I.Fit r b θ q) (hb : (r.snap b).Built r.key g) :
    ((r.snap b).wing I.wing).Channel q.l :=
  (hb.pen _).channel hf.aperture.toOpen.shine_pos

end Address

/-! ## Plate and buttons -/

/-- Coefficients at a spot, for a particular address.
No frequency parameter, even for mask. -/
structure Plate where
  pulse : Pulse KC
  lamp : Bool → KC

/-- Ideal at an address. This says we can stock the coefficients in a
gilding. Also the nonvertex hard operation will use no ringing. -/
structure Lacquer (r : Rig t σ β ρ s) (I : Address s) (P : Cases β ρ × Spot → Plate) : Prop where
  linear (x) : (P x).pulse.Linear
  silent : I.Virtual → ∀ x, (P x).pulse.emit = 0 ∧ (P x).pulse.send = 0
  emboss (G : Gilt r.snap I.wing I.lane) : G.Emboss (fun x => (P x).pulse)
  lamp (G : Gilt r.snap I.wing I.lane) (e) : G.Gold (fun x => (P x).lamp e)

section
variable (r : Rig t σ β ρ s) (I : Address s) (P : Cases β ρ × Spot → Plate)
  (b : Cases β ρ) (θ : Clocks t.key) (H : Hornet (I.step r)) (κ : Clock (I.step r))

abbrev Keys := Bool → K → Coord K → Pulse KC

def ButtonAt (d : Keys) : Button where
  stave := (r.snap b).stave
  clk := θ r.seat.tile 0
  pulse := d

/-- This harmonic matches the plate. -/
structure Strikes (d : Keys) (cut : Stave.Cut) : Prop where
  op (o) : H.op o κ = (ButtonAt r b θ d).op o
  law : (ButtonAt r b θ d).Law
  on_ : (ButtonAt r b θ d).On cut
  allows {q} : I.Fit r b θ q →
    (r.snap b).stave.Allows (θ r.seat.tile 0) cut I.wing q.z q.a
  box (x) : x ∈ (r.snap b).stave.box (θ r.seat.tile 0) cut ↔ I.Foot r b θ x
  pulse {q} : I.Fit r b θ q →
    d I.wing q.z q.a =
      ((P (b,q)).pulse.shift (I.tilt r κ)).tone (I.siren r b q) (I.siren r b q)⁻¹
  lamp {q} : I.Fit r b θ q → ∀ e, H.μ e κ ((r.snap b).hit I.wing q) =
    (P (b,q)).lamp e * I.tilt r κ

structure Ringing : Prop where
  unit : ∃ k, I.Hear r H k ∧ I.tilt r k = 1
  strike {k} : I.Hear r H k → ∃ d cut, Strikes r I P b θ H k d cut

end

namespace Spore

def use : Spore → Use
  | .op o .. => o
  | .μ _ => .C

def headPow : Spore → ℕ
  | .op o .. => Bell.headPow o
  | .μ _ => 1

def sendPow : Spore → ℕ
  | .op o .. => Bell.sendPow o
  | .μ _ => 0

variable (r : Rig t σ β ρ s) (I : Address s) (P : Cases β ρ × Spot → Plate)

/-- The actual bell we'll use at this spore (frequency independent). -/
def bell : Spore → Cases β ρ × Spot → Bell
  | .op o a b c d, x =>
    Bell.make o a b c d (((r.snap x.1).wing I.wing).fringe x.2.a) (P x).pulse
  | .μ e, x => Bell.plain ((P x).lamp e)

end Spore

section
variable {r : Rig t σ β ρ s} {I : Address s} {P : Cases β ρ × Spot → Plate}
  {b : Cases β ρ} {θ : Clocks t.key}
  {H : Hornet (I.step r)} {κ : Clock (I.step r)} {d : Keys} {cut : Stave.Cut}
  {g : Stave.Gear} {q : Spot}

theorem Lacquer.hears (h : Lacquer r I P) (G : Gilt r.snap I.wing I.lane) (S : Spore) :
    G.Hears (S.bell r I P) := by
  cases S
  · exact (h.emboss G).hears _ _ _ _ _ G.fringe
  · exact .plain (h.lamp G _)

theorem Lacquer.plain (h : Lacquer r I P) (S : Spore) (hv : I.Virtual) (x) :
    (S.bell r I P x).echo = 0 ∧ (S.bell r I P x).send = 0 := by
  cases S
  · obtain ⟨he, hs⟩ := h.silent hv x
    simp only [Spore.bell, Bell.make, he, hs, Pi.zero_apply, Matrix.zero_apply, mul_zero]
    exact ⟨rfl, trivial⟩
  · exact ⟨rfl, rfl⟩

/-- Evaluate and peel a spacetime scalar at a spot. -/
def pluck (r : Rig t σ β ρ s) (I : Address s) (b : Cases β ρ) (f : K4 → KC) (q : Spot) :=
  f ((r.snap b).hit I.wing q) / I.siren r b q

namespace Strikes

variable (h : Strikes r I P b θ H κ d cut)
include h

theorem support (S : Spore) {f : K4 → KC}
    (hs : ∀ x, f x ≠ 0 → I.Foot r b θ x) {x} (hx : S.kernel H κ f x ≠ 0) :
    I.Foot r b θ x := by
  cases S with
  | μ => exact hs x (right_ne_zero_of_mul hx)
  | op o a b' c d' =>
    by_contra hout
    rw [Spore.kernel, h.op, h.law.support h.on_.saturated _ o x (mt (h.box x).mp hout)] at hx
    · exact hx rfl
    intro y hy
    have hz : f y = 0 := not_ne_iff.mp (mt (hs y) (mt (h.box y).mpr hy))
    exact show Matrix.single c d' (f y) = 0 by rw [hz, Matrix.single_zero]

variable [Stave.Theory] [Stave.ShadeTheory]

theorem equation [RingTheory] (hc : Lacquer r I P)
    (hb : (r.snap b).Built r.key g) (hq : I.Fit r b θ q)
    (S : Spore) {f : K4 → KC} (lf : Lifts f) :
    pluck r I b (S.kernel H κ f) q =
      chime ((r.snap b).wing I.wing) q.l S.use q.r
        (fun u => S.bell r I P (b, q.slide u))
        (I.tilt r κ ^ S.headPow * pluck r I b f q)
        (fun u => I.tilt r κ ^ S.sendPow * pluck r I b f (q.slide u)) := by
  cases S with
  | μ e =>
    rw [chime_single (by rfl), pluck, Spore.kernel, h.lamp hq]
    change _ = (P (b,q)).lamp e * (I.tilt r κ ^ 1 * pluck r I b f q)
    rw [pow_one, mul_assoc, mul_div_assoc, mul_div_assoc]
    rfl
  | op o a b' c d' =>
    rw [pluck, Spore.kernel, h.op]
    have form := congrArg (fun m : KM => m a b' / I.siren r b q)
      (h.law.formula h.on_ (h.allows hq) (Spore.cell_lifts c d' lf) o)
    exact form.trans (Bell.chime_eval (hq.channel hb) o a b' c d'
      (P := fun u => d I.wing q.z (q.l, u)) (p := fun u => (P (b, q.slide u)).pulse)
      (r := fun u => I.siren r b (q.slide u)) (q := I.tilt r κ) (s := q.r)
      (I.siren_ne r b _) (fun u hu => h.pulse (hq.slide hb hu)) (fun _ => hc.linear _)
      (fun u => f ((r.snap b).hit I.wing (q.slide u))))

end Strikes

private theorem lifts_slide (q : Spot) : Lifts q.slide :=
  .pair (.const _) (.pair (.pair (.const _) .id) (.const _))

theorem Ringing.surrogate [SpotTheory] [Stave.Theory] [Stave.ShadeTheory] (h : Ringing r I P b θ H)
    (hb : (r.snap b).Built r.key g) (hq : I.Fit r b θ q) (S : Spore) (i : Fin 2) :
    ∃ v, Lifts v ∧ ∀ u, ((r.snap b).wing I.wing).Pass q.l q.r u →
      v u = (S.bell r I P (b, q.slide u)).send i := by
  cases S with
  | μ => exact ⟨_, .const 0, fun _ _ => rfl⟩
  | op o a b' c d =>
    obtain ⟨k, hk, hu⟩ := h.unit
    obtain ⟨ds, cut, hs⟩ := h.strike hk
    refine ⟨fun u => I.siren r b (q.slide u) *
      (ds I.wing q.z (q.l, u)).send o (Matrix.single c d 1) i, ?_, ?_⟩
    · exact ((lifts_slide q).post (Address.lifts_siren hb)).mul
        ((hs.law.send I.wing q.z q.l o (.const (Matrix.single c d 1))).apply i)
    · intro u hp
      have e := hs.pulse (hq.slide hb hp)
      rw [hu, Bell.shift_one] at e
      change ds I.wing q.z (q.l, u) = _ at e
      dsimp only
      rw [e]
      exact mul_inv_cancel_left₀ (I.siren_ne r b (q.slide u)) _

/-! ## The mode law and restoring a waveform -/

/-- A waveform with pertinent spectrum; also its tilted versions. -/
structure Melody (r : Rig t σ β ρ s) (I : Address s)
    (b : Cases β ρ) (θ : Clocks t.key) (H : Hornet (I.step r))
    (v : ℕ → Clock (I.step r) × K4 → KC) : Prop where
  fine (n) : H.plan.Fine (v n)
  heard {k} : CartInt k → ¬ I.Hear r H k → Clock.mode (v 0) k = 0
  lit {k x} : Clock.mode (v 0) k x ≠ 0 → I.Foot r b θ x
  tilt {k} : CartInt k → ∀ n x,
    Clock.mode (v (n+1)) k x = I.tilt r k * Clock.mode (v n) k x

def strum (r : Rig t σ β ρ s) (I : Address s) (b : Cases β ρ)
    (f : Clock (I.step r) × K4 → KC) (q : Spot) (u : Clock (I.step r)) : KC :=
  pluck r I b (fun x => f (u,x)) q

theorem trill_strum {f : Clock (I.step r) × K4 → KC} (lf : Lifts f) (pf : Clock.Periodic f) :
    Trill (strum r I b f q) (fun k => pluck r I b (Clock.mode f k) q) := by
  unfold strum
  simp only [pluck, div_eq_inv_mul]
  exact (Trill.at_mode lf pf _).mul _

theorem lifts_strum [SpotTheory] {f : Clock (I.step r) × K4 → KC}
    (hb : (r.snap b).Built r.key g) (lf : Lifts f) (q : Spot) :
    Lifts (fun z : Clock (I.step r) × K => strum r I b f (q.slide z.2) z.1) := by
  have ls : Lifts (fun z : Clock (I.step r) × K => q.slide z.2) :=
    .post (.snd .id) (lifts_slide q)
  exact (LiftsOn.post (.pair (.fst .id) (ls.post (hb.spotAPI.lifts.hit _))) lf).div
    (ls.post (Address.lifts_siren hb)) (fun _ _ => I.siren_ne r b _)

theorem pluck_zero :
    pluck r I b 0 q = 0 :=
  zero_div _

namespace Melody

variable {v : ℕ → Clock (I.step r) × K4 → KC} (m : Melody r I b θ H v)
include m

theorem mode_tilt (hk : CartInt κ) (n) :
    pluck r I b (Clock.mode (v n) κ) q =
      I.tilt r κ ^ n * pluck r I b (Clock.mode (v 0) κ) q := by
  unfold pluck
  induction n with
  | zero => rw [pow_zero, one_mul]
  | succ n ih => rw [pow_succ', m.tilt hk, mul_div_assoc, ih, mul_assoc]

variable [ClockTheory] (A : H.Armed) (h : Ringing r I P b θ H) (S : Spore)
include A

theorem mode_out (hk : CartInt κ) (hn : ¬ I.Hear r H κ) :
    Clock.mode (S.play H (v 0)) κ = 0 := by
  rw [A.mode_play _ (m.fine 0) hk, m.heard hk hn]
  exact (A.kernel_linear S hk).map_zero

include h

theorem play_lit {u x} (hx : S.play H (v 0) (u,x) ≠ 0) :
    I.Foot r b θ x := by
  by_contra hout
  have band := A.play_band S (m.fine 0)
  refine hx (Clock.vanish_here band.lifts band.periodic (fun k hk => ?_) u)
  by_cases he : I.Hear r H k
  · rw [A.mode_play _ (m.fine 0) hk]
    obtain ⟨_, _, hs⟩ := h.strike he
    exact not_ne_iff.mp (mt (hs.support S (fun _ => m.lit)) hout)
  · exact congrFun (m.mode_out A S hk he) x

variable [RingTheory] [Stave.Theory] [Stave.ShadeTheory]
    (hc : Lacquer r I P) (hb : (r.snap b).Built r.key g) (hq : I.Fit r b θ q)
include hc hb hq

theorem mode_chime (hk : CartInt κ) :
    pluck r I b (Clock.mode (S.play H (v 0)) κ) q =
      chime ((r.snap b).wing I.wing) q.l S.use q.r
        (fun u => S.bell r I P (b, q.slide u))
        (pluck r I b (Clock.mode (v S.headPow) κ) q)
        (fun u => pluck r I b (Clock.mode (v S.sendPow) κ) (q.slide u)) := by
  simp only [m.mode_tilt hk S.headPow, m.mode_tilt hk S.sendPow]
  by_cases he : I.Hear r H κ
  · obtain ⟨_, _, hs⟩ := h.strike he
    rw [A.mode_play _ (m.fine 0) hk]
    exact hs.equation hc hb hq S (ClockTheory.lifts_mode (m.fine 0).band.lifts κ)
  · simp only [m.mode_out A S hk he, m.heard hk he, pluck_zero, mul_zero, chime_zero]

/-- Recover the equation after Fourier synthesis. -/
theorem play_chime [SpotTheory] [IntegrationTheory] [GenericTheory] (u) :
    strum r I b (S.play H (v 0)) q u =
      chime ((r.snap b).wing I.wing) q.l S.use q.r
        (fun z => S.bell r I P (b, q.slide z))
        (strum r I b (v S.headPow) q u)
        (fun z => strum r I b (v S.sendPow) (q.slide z) u) := by
  have band := A.play_band S (m.fine 0)
  have bx := (m.fine S.headPow).band
  have by' := (m.fine S.sendPow).band
  have lhs := trill_strum (q := q) (b := b) band.lifts band.periodic
  have rhs := Trill.chime_modes (o := S.use)
    (y := fun u z => strum r I b (v S.sendPow) (q.slide z) u)
    (z := fun k z => pluck r I b (Clock.mode (v S.sendPow) k) (q.slide z))
    (hq.channel hb) (h.surrogate hb hq S)
    (trill_strum (q := q) (b := b) bx.lifts bx.periodic)
    (fun _ => trill_strum by'.lifts by'.periodic)
    (lifts_strum hb by'.lifts q)
  exact lhs.uniq rhs (fun _ hk => m.mode_chime A h S hc hb hq hk) u

end Melody

end

/-! ## Crossing theorem -/

def Address.Echo (r : Rig t σ β ρ s) (I : Address s) (f : Hornet.Family (I.axis r) β ρ) : Prop :=
  ∃ P, Lacquer r I P ∧ ∀ b θ, Ringing r I P b θ (f b θ)

/-- Ready to prove openness: calibration, lifts and screening. -/
structure Hornet.Screen (a : t.Note) (f : Hornet.Family a β ρ)
    (D : Set (MI σ)) (G : Gr t σ β ρ) : Prop extends Hornet.Awake a f where
  μ_lifts (b) (e) : Clock.LiftsSeq
    (fun κ (z : Site t.key ρ) => (f (b,z.2.1) z.1).μ e κ z.2.2)
  fine {d} {y} : d ∈ D → G d y → (∀ b, Clocks.Only a (y b)) →
    ∀ b θ, (f b θ).plan.Fine (Clocks.focus a (y.slice b) θ)

variable {r : Rig t σ β ρ s} {o : Setup t σ β ρ s}
    {D : Set (MI σ)} {G : Gr t σ β ρ} {d : MI σ}
    {W : Address s → Sheet β t.key ρ → Prop} {I : Address s}
    {y : Sheet β t.key ρ}

namespace Rig.Glints

variable (hg : r.Glints o D G d W)
include hg

theorem turn (hy : W I y) : W I (I.turn r y) := by
  cases I
  · exact hy
  · exact hg.pan hy

theorem turns (hy : W I y) (n : ℕ) : W I ((I.turn r)^[n] y) := by
  induction n with
  | zero => exact hy
  | succ n ih => rw [Function.iterate_succ_apply']; exact hg.turn ih

variable {f : Hornet.Family (I.axis r) β ρ} (hd : d ∈ D)
  (A : Hornet.Screen (I.axis r) f D G)
include hd A

theorem fine (hy : W I y) (b θ) :
    (f b θ).plan.Fine (I.sound r y b θ) :=
  A.fine hd (hg.grammar hy) (hg.only hy) b θ

variable [FourierTheory] [IntegrationTheory] [ChirpPair.CloudTheory]

theorem melody (hy : W I y) (b θ) :
    Melody r I b θ (f b θ) (fun n => I.sound r ((I.turn r)^[n] y) b θ) where
  fine n := hg.fine hd A (hg.turns hy n) b θ
  heard {k} hk hn := by
    cases I
    · exact (hg.note hy).mode_out hk hn
    · exact (hg.fine hd A hy b θ).band.spectrum _ hk fun hm => hn ⟨hk,hm⟩
  lit := (hg.lit hy).mode
  tilt {k} hk n x := by
    rw [Function.iterate_succ_apply']
    have band := (hg.fine hd A (hg.turns hy n) b θ).band
    cases I with
    | hard => rw [Address.tilt, one_mul]; rfl
    | mask e =>
      let v := ((Address.mask e).turn r)^[n] y
      change Clock.mode (Clocks.focus r.seat.mask ((r.turn v).slice b) θ) k x = _
      rw [r.focus_turn]
      exact (Clock.mode_pan (0 : Fin 1) (f := r.ms v b θ)
        band.lifts band.periodic hk x).trans (div_eq_inv_mul ..)

variable [ClockTheory] [RingTheory] [Stave.Theory] [Stave.ShadeTheory]
  [GenericTheory] [SpotTheory]

theorem wave_cast (hb : ∀ b, (r.snap b).Built r.key o.gear)
    (he : I.Echo r f) (S : Spore) (hy : W I y) :
    W I (S.cast (I.axis r) f y) := by
  obtain ⟨P, hc, hr⟩ := he
  obtain ⟨F, ripple⟩ := hg.ripple (hg.eligible hy)
  refine ripple (hg.turns hy S.headPow) (hg.turns hy S.sendPow)
    S.use (S.bell r I P) (hc.hears F S) (hc.plain S) _ ?_
    (A.cast_only S (hg.only hy) (hg.fine hd A hy)) ?_
  · rw [Address.lit_iff]
    intro b θ x hx
    rw [Spore.cast_apply] at hx
    exact (hg.melody hd A hy b θ).play_lit (A.armed b θ) (hr b θ) S hx
  · intro b θ q hq
    simp only [Address.pull_eq]
    unfold Address.sound
    rw [A.focus_cast]
    exact (hg.melody hd A hy b θ).play_chime (A.armed b θ) (hr b θ)
      S hc (hb b) hq (θ (I.axis r))

end Rig.Glints

namespace Rig.Glint

variable [FourierTheory] [IntegrationTheory] [ChirpPair.CloudTheory]
  [ClockTheory] [RingTheory] [Stave.Theory] [Stave.ShadeTheory]
  [GenericTheory] [SpotTheory]
  (hg : r.Glint o D G)
  (hb : ∀ b, (r.snap b).Built r.key o.gear)
  (hs : ∀ d ∈ D, Hull.Stable (G d))
include hg hb hs

theorem hard_open {f : Hornet.Family r.seat.hard β ρ}
    (A : Hornet.Screen r.seat.hard f D G)
    (he : ∀ e i h, (Address.hard e i h).Eligible o.mill.tests → (Address.hard e i h).Echo r f) :
    Hornet.Open r.seat.hard f D G where
  μ_lifts := A.μ_lifts
  fine := A.fine
  spore {d} {y} hd hy ho S := by
    obtain ⟨W, hw⟩ := hg d hd
    refine hw.hard_induction (P := fun z => G d (S.cast r.seat.hard f z)) hy ho ?_ ?_ ?_
    · rw [(A.cast_linear S).map_zero]; exact (hs d hd).zero
    · intro _ _ h k; rw [(A.cast_linear S).map_add]; exact (hs d hd).add h k
    · intro e i h z hz
      exact hw.grammar (hw.wave_cast (I := .hard e i h) hd A hb (he e i h (hw.eligible hz)) S hz)

theorem mask_open {f : Hornet.Family r.seat.mask β ρ}
    (A : Hornet.Screen r.seat.mask f D G)
    (he : ∀ e, (Address.mask e).Echo r f) :
    Hornet.Open r.seat.mask f D G where
  μ_lifts := A.μ_lifts
  fine := A.fine
  spore {d} {y} hd hy ho S := by
    obtain ⟨W, hw⟩ := hg d hd
    refine hw.mask_induction (P := fun z => G d (S.cast r.seat.mask f z)) hy ho ?_ ?_ ?_
    · rw [(A.cast_linear S).map_zero]; exact (hs d hd).zero
    · intro _ _ h k; rw [(A.cast_linear S).map_add]; exact (hs d hd).add h k
    · intro e z hz
      exact hw.grammar (hw.wave_cast (I := .mask e) hd A hb (he e) S hz)

end Rig.Glint

/-! ## Hard seeds -/
namespace Rig

variable [Chief]

section
variable (r : Rig t σ β ρ s)

/-- A hard seed entry at a nib. -/
def nibEntry (p : Pigment t β ρ) (n : Nib s) (j : Bool → ℕ) (i k : Fin 4) :
    Sheet β t.key ρ :=
  Sheet.gather fun b z =>
    let θ := z.1
    (r.device b).write (θ r.seat.tile 0) (θ r.seat.mask 0) (r.veil b θ) r.drum (p b θ)
      n j (θ r.seat.hard, z.2) i k

/-- Can seed by gilding, and pass the slicing requirement. -/
structure Starter (o : Setup t σ β ρ s) (D : Set (MI σ))
    (f : Hornet.Family r.seat.hard β ρ) (p : Pigment t β ρ) : Prop where
  permitted : r.Permitted o D p
  lit {n : Nib s} {j} : n.Takes j → n.degree r.stamp j ∈ D → ∀ i k,
    n.address.Lit r (r.nibEntry p n j i k)
  start {n : Nib s} {j} : n.Takes j → n.degree r.stamp j ∈ D → ∀ i k,
    ∀ F : Gilt r.snap n.wing (some n.lane), ∃ ribbon,
      F.Gold ribbon ∧ r.Start n j p ribbon (r.nibEntry p n j i k)
  sliced {d : MI σ} : d ∈ D → ∀ b θ,
    (f b θ).plan.Sliced (Clocks.focus r.seat.hard (r.emit p b d) θ)

open Classical in
theorem emit_entry (p : Pigment t β ρ) (d : MI σ) (i k) :
    Hornet.portion (fun b => r.emit p b d) i k =
      ∑ n : Nib s, if n.On r.stamp d then r.nibEntry p n (n.counts r.stamp d) i k else 0 := by
  funext b z
  let c := (b,z.2.1)
  change (r.device c).emit _ _ _ _ _ _ _ _ _ _ = _
  rw [Device.emit_eq]
  simp only [Finset.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  split <;> rfl

end

variable {f : Hornet.Family r.seat.hard β ρ} {p : Pigment t β ρ}
  (hp : r.Starter o D f p)
include hp

theorem Glints.nib (hg : r.Glints o D G d W) (hd : d ∈ D)
    {n : Nib s} (hn : n.On r.stamp d) (i k) :
    W n.address (r.nibEntry p n (n.counts r.stamp d) i k) := by
  have inD : n.degree r.stamp (n.counts r.stamp d) ∈ D := by rwa [hn.1]
  obtain ⟨F,hF⟩ := hg.seed hn.2 hn.1
  obtain ⟨ribbon, hr, hs⟩ := hp.start hn.2 inD i k F
  exact hF _ hp.permitted _ hr _ (hp.lit hn.2 inD i k) hs

theorem Glint.stock (hg : r.Glint o D G) (hs : ∀ d ∈ D, Hull.Stable (G d)) :
    Hornet.Stock r.seat.hard f D G (r.emit p) where
  zero := r.emit_zero p
  sliced := hp.sliced
  ok {d} hd i k := by
    obtain ⟨_, hw⟩ := hg d hd
    change G d (Hornet.portion (fun b => r.emit p b d) i k)
    rw [emit_entry]
    refine (hs d hd).sum (fun n _ => ?_)
    split
    · exact hw.grammar (hw.nib hp hd ‹_› i k)
    · exact (hs d hd).zero
  only {d} hd := by
    obtain ⟨_, hw⟩ := hg d hd
    refine Hornet.portion_only.mp (fun i k b => ?_)
    rw [emit_entry, Finset.sum_apply]
    refine Clocks.Only.sum fun n _ => ?_
    split
    · exact hw.only (hw.nib hp hd ‹_› i k) b
    · exact .zero

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
