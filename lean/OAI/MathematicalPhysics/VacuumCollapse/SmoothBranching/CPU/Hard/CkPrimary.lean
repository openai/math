module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Hard.CkDanger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkPlay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.ReplayAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoBeamAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# The primary balls are strictly improved

We solve an inner problem given a candidate signal state.
Writing D for `hot`, and N for `source`, thus N = R + f + D, we
want to set (up to tiny corrections)

* P := GA (N − hail(sample P) + hail(state))
* J := GR N

where GA may amplify, GR may have a large frequency drop. The pin
field P thus *anticipates* what we'll need at the solution of the
signal equation; the subtraction of feedback is essential for
solvability here.

In these equations the dangerous source D already has a very good
price except for specific quartics at the current sampled state. This
lets us show strict gains in the respective balls.

Playing back the pin field gives our live signal equation. For the
price and identity needed later at the actual high-solver level, we
also work out consequences of solving the live equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Hard

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped CArith FilterAll Ultra.ShowStd Ultra.UPar

section
open Ultra Param Test Code Touch
open scoped FastInstances

variable [Cal.Device] [Drum]
  {n f : Hy Fld} {e d r : Hy ℝ} {j : Hy Beam}

lemma Ball.congr {l : Test} {reward : [Scale] → Hy Beam → Hy ℝ → Prop}
    {g : Hy Fld} (h : Ball l reward e f) (eq : Ev (f = g)) :
    Ball l reward e g :=
  ⟨h.1.congr eq, Scaled.mk fun _ _ p =>
    h.2.now _ _ (p.congr (eq.mono fun e => congrArg toCFld e.symm))⟩

/-! ## Paying red -/

variable [Ribbons] [Built] [Badges] [GreenOps] [GreenAPI] [DemuxAPI]

/-- Price test on an input to red. The implication asks only for
the prices at high frequencies that could be read by this operator,
and hence could be transported along a horizon. -/
structure RedPing [Scale] (f : Hy Fld) (r a : Hy ℝ) : Prop where
  band : Ev (b / 4 ≤ r ∧ r ≤ 1)
  flat : ∃ j : Hy Beam, Ping plane (toCFld f) j a ∧ Freq j.k r
  edge : Ev (0.46 < r) →
    ∃ j : Hy Beam, Ping bent (toCFld f) j a ∧ Freq j.k r ∧ NearCone j ∧ Horizon j

lemma red_from [Scale] (vn : ValidN n) (hf : Legal f)
    (p : Ping plane (toCFld (restrictG (greenR n) f)) j d)
    (fr : Freq j.k r) :
    Ev (b / 4 ≤ r) ∧ ∃ u a : Hy ℝ,
      RedPing f u a ∧ Ev (a ≤ d + (u - r) * S + packetFee) := by
  obtain ⟨u, a, h⟩ := greenR_found vn hf.cfld.win p.hx p.std fr (p.back greenR_law).wf
  refine ⟨h.high, u, a, ⟨by upar [h.high, h.range], ?_, ?_⟩, h.pay⟩
  · obtain ⟨x, k, hx, _, fr, wf, _⟩ := h.found
    exact ⟨⟨x, k⟩, ⟨hx, h.std, wf⟩, fr⟩
  · intro hi
    obtain ⟨j, hx, _, fr, box, _, m, _⟩ := h.narrow (by upar [hi])
    exact ⟨j, ⟨hx, h.std, box⟩, fr, (m trivial hi).2⟩

variable [ClockOK] [BoxChartAPI] [FocusTheory]

lemma red_test (vn : ValidN n) (hf : Legal f) (se : Std YY e)
    (pay : ∀ [Scale] {r a : Hy ℝ}, RedPing f r a → Ev (r * S - 0.9 * gap + e ≤ a)) :
    jBall e (restrictG (greenR n) f) := by
  refine (hf.back greenR_law vn).cfld.red_ball se fun p fr => ?_
  obtain ⟨hi, _, _, h, b⟩ := red_from vn hf p fr
  upar [hi, pay h, b]

lemma red_cost (vn : ValidN n) (hf : Ch 1 d f)
    (sd : Std YY d) (se : Std YY e)
    (cost : Ev ((S : ℝ) - 0.9 * gap + e ≤ d)) :
    jBall e (restrictG (greenR n) f) := by
  refine red_test vn (hf.legal sd) se fun h => ?_
  obtain ⟨_, p, _⟩ := h.flat
  upar [p.price hf.cfld sd, h.band, cost]

lemma red_forcing (vn : ValidN n) (h : Force A f) :
    jBall (0 + 1) (restrictG (greenR n) f) := by
  refine red_test vn ((h.1.mono_p (by upar)).legal (by upar)) (.const _) ?_
  intro _ r _ y
  obtain ⟨_, p, fr⟩ := y.flat
  have shift : Ev (((S + 1000 : ℕ) : ℝ) * r = ((S : ℝ) + 1000) * r) :=
    .of_forall (by intro; push_cast; rfl)
  upar [p.disk fr h.2 (by upar) (by upar), y.band, shift]

variable [EventKit] [EventKitOK] [Quartic] [Signals] [Touch] [TouchAPI]

lemma red_less {P V D : Hy Fld} (vn : ValidN n) (h : Forecast .write n P V D)
    (hf : Legal (D - writing n (sample .write P))) :
    jBall (50 * gap) (restrictG (greenR n) (D - writing n (sample .write P))) := by
  refine red_test vn hf (by upar) ?_
  intro _ r _ x
  obtain ⟨u, fu⟩ := exists_freq0 _ _ x.band
  rcases lt_or_ge u 488 with lo | hi
  · obtain ⟨_, p, fr⟩ := x.flat
    have c : cutoff ≤ u := by unfold cutoff; carith [fu, x.band]
    upar [h.red_plane p fr fu c lo]
  · obtain ⟨_, p, fr, cone, hor⟩ := x.edge (by carith [fu, hi])
    upar [h.red_bent p fr fu (by carith [fu, x.band]) hi cone hor]

lemma red_hail [RootOK] [NarrowAPI] {w : Hy Terms} (vn : ValidN n) (h : SignalBall 0 w) :
    Dust (restrictG (greenR n) (hail n w)) := by
  have hf := (hail_cost vn (.const _) h).legal (by upar)
  have leg := (hf.back greenR_law vn).cfld
  intro _ s
  refine (leg.test plane s ?_).rfld
  intro _ _ _ p
  obtain ⟨_, fr, _⟩ := p.freq leg
  obtain ⟨_, _, _, x, _⟩ := red_from vn hf p fr
  obtain ⟨_, q, f⟩ := x.flat
  obtain ⟨_, q, f, _, hor⟩ := x.edge (by upar [hail_plane vn (.const _) h q f])
  exact ((hail_bent vn (.const _) h q f).2 hor).elim

end

section
open Ultra Param Test Code Touch
open scoped FastInstances

/-! ## Paying amplification -/

variable [Cal.Device] [Drum] [Ribbons] [Built] [Badges]
  {n f : Hy Fld} {e d r : Hy ℝ} {j : Hy Beam}

/-- Amplification could demand the price v, plus at most a unit of gap
for a frequency drop (only on a horizon). -/
structure AmpPing [Scale] (f : Hy Fld) (j : Hy Beam) (v delta d : Hy ℝ) : Prop where
  ping : Ping bent (toCFld f) j d
  high : ∃ r : Hy ℝ, Freq j.k r ∧ Ev (1 - Param.eta ≤ r ∧ r ≤ 1)
  cone : NearCone j
  lic : Catch 0.001 v j
  top : Ev (delta ≤ gap)
  drop : Ev (0 < delta) → Horizon j

variable [GreenOps] [DemuxAPI]

lemma Ping.licensed [Scale] {y : Hy CFld}
    (p : Ping bent (greenA n y) j d) (vn : ValidN n) (h : Legal y) :
    ∃ (k : Hy Beam) (r r' v v' a : Hy ℝ), LicensedStep y k j r r' v v' a d :=
  greenA_narrow vn h.win p.hx p.std p.box

lemma Ping.amp_band [Scale] {y : Hy CFld}
    (p : Ping bent (greenA n y) j d) (vn : ValidN n) (h : Legal y) (fr : Freq j.k r) :
    Ev (1 - Param.eta ≤ r) := by
  obtain ⟨_, _, _, _, _, _, s⟩ := p.licensed vn h
  upar [fr.unique p.ok s.freq', s.high]

variable [GreenAPI] [ClockOK] [BoxChartAPI] [FocusTheory]

lemma Ping.amp_high [NarrowAPI] [Scale] {y : Hy CFld}
    (p : Ping plane (greenA n y) j d) (vn : ValidN n) (h : Legal y) (fr : Freq j.k r) :
    Ev (1 - Param.eta ≤ r) := by
  obtain ⟨_, fr, q⟩ := p.bend_of (h.green vn greenA_law) fr fun _ _ q fr =>
    .inr (by upar [q.amp_band vn h fr])
  exact q.amp_band vn h fr

variable [BuiltOK]

lemma amp_test (vn : ValidN n) (hf : Legal f) (se : Std YY e)
    (pay : ∀ [Scale] {j : Hy Beam} {v delta a : Hy ℝ},
      AmpPing f j v delta a → Ev (v + delta - 0.9 * cushion + e ≤ a)) :
    pBall e (restrictG (greenA n) f) := by
  refine (hf.back greenA_law vn).cfld.pin_ball se fun p => ?_
  obtain ⟨k, r, r', v, v', a, s⟩ := (p.back greenA_law).licensed vn hf.cfld
  refine ⟨v', ⟨s.fire_lic.of_le p.ok (by upar), s.cone',
    ⟨_, s.freq', by upar [s.high]⟩, s.fire_lic.price⟩, ?_⟩
  have x : AmpPing f k v ((r - r') * S) a :=
    ⟨⟨s.chamber, s.std, s.narrow⟩, ⟨_, s.freq, by upar [s.high, s.range]⟩, s.cone,
      s.catch_lic.of_le p.ok (by upar), by upar [s.high, s.range],
      fun pos => s.drop (by upar [pos])⟩
  upar [pay x, s.pay]

lemma amp_forcing (vn : ValidN n) (h : Force A f) :
    pBall (50 * gap) (restrictG (greenA n) f) := by
  refine amp_test vn ((h.1.mono_p (by upar)).legal (by upar)) (by upar) fun x => ?_
  obtain ⟨_, fr, hi⟩ := x.high
  upar [hi, x.ping.low_box fr h.1.cfld (by upar)
    (by unfold b; norm_num) (by unfold b; norm_num)]

lemma amp_impulse (vn : ValidN n) (h : Ch 1 (10 * S) f) :
    pBall (50 * gap) (restrictG (greenA n) f) := by
  refine amp_test vn (h.legal (by upar)) (by upar) fun x => ?_
  upar [x.top, x.lic.price.2, x.ping.price h.cfld (by upar)]

variable [EventKit] [EventKitOK] [Quartic] [Signals] [Touch] [TouchAPI]

lemma amp_hail [RootOK] {w : Hy Terms} (vn : ValidN n) (h : SignalBall 0 w) :
    pBall (0 + 1) (restrictG (greenA n) (hail n w)) := by
  have cost := hail_cost vn (.const _) h
  refine amp_test vn (cost.legal (by upar)) (.const _) fun x => ?_
  obtain ⟨_, fr, _⟩ := x.high
  have no := mt x.drop (hail_bent vn (.const _) h x.ping fr).2
  upar [x.lic.price.2, x.ping.price cost.cfld (by upar), ev_not.mpr no]

lemma amp_less {P V D : Hy Fld} (vn : ValidN n) (h : Forecast .logic n P V D)
    (hf : Legal (D - hail n (sample .logic P))) :
    pBall (50 * gap) (restrictG (greenA n) (D - hail n (sample .logic P))) := by
  refine amp_test vn hf (by upar) fun x => ?_
  obtain ⟨_, fr, band⟩ := x.high
  have := h.amplified x.ping ⟨x.ping.hx, ⟨_, fr, by carith [band]⟩, le_rfl⟩ x.cone
    x.lic.price.1 x.lic.price.2 x.lic
  upar [this, x.top]

end

section
open Ultra Param Test Code Touch
open scoped FastInstances

variable [Cal.Device] [Drum] [Ribbons] [Built] [Badges] [Servo] [GreenOps]
  [Touch] [Quartic] [Signals]

/-! ## Gains and paths, at any stable state -/

def reading : Hy (Run → Terms) :=
  fun z => sample .logic z.P

def actual : Hy (Run → Fld) :=
  fun z => hail (bg z) (reading z)

def test : Hy (Run → Fld) :=
  fun z => hail (bg z) z.w

def copy : Hy (Run → Fld) :=
  fun z => writing (bg z) (sample .write z.P)

def pinNext : Hy (Run → Fld) :=
  fun z => restrictG (greenA (bg z)) (source z - actual z + test z)

def redNext : Hy (Run → Fld) :=
  fun z => restrictG (greenR (bg z)) (source z)

variable [TouchAPI]

omit [Servo] in
lemma Stream.path_reading [Scale] {c : Hy ℝ} {z : Hy (ℝ → Run)} (h : Stream c z) :
    SignalPath c (fun t => reading (z t)) :=
  TouchAPI.sample_path _ h.alive (by upar) (fun t ht => (h.small t ht).pin.1) h.path_P

variable [Soft] [RootOK]

lemma Small.ch_test {z : Hy Run} (h : Small z) : Ch 1 (0.96 * S) (test z) :=
  (hail_cost h.valid (.const _) h.signal).mono_cost (by upar)

variable [EventKit] [EventKitOK] [ClockOK] [BoxChartAPI] [FocusTheory]

lemma Small.ch_actual {z : Hy Run} (h : Small z) : Ch 1 (0.96 * S) (actual z) :=
  (hail_cost h.valid (by upar) (sampled_zero _ h.pin)).mono_cost (by upar)

lemma Small.ch_copy {z : Hy Run} (h : Small z) : Ch 1 ((S : ℝ) - 0.5 * gap) (copy z) :=
  (write_cost h.valid (by upar) (sampled_zero _ h.pin)).mono_cost (by upar)

variable [DrumOK] [CbLow] [GreenAPI]

lemma Stream.path_next [Scale] {c : Hy ℝ} {z : Hy (ℝ → Run)} (h : Stream c z) :
    ChPath c (fun t => pinNext (z t)) ∧ ChPath c (fun t => redNext (z t)) := by
  have valid (t : Hy ℝ) ht := (h.small t ht).valid
  have pa := hail_path h.alive (by upar) h.path_bg h.path_reading valid
    (fun t ht => sampled_zero .logic (h.small t ht).pin)
  have pt := hail_path h.alive (.const _) h.path_bg h.path_w valid
    (fun t ht => (h.small t ht).signal)
  refine ⟨path_back greenA_law h.alive (d := A) (by upar) ?_ h.path_bg
      ((h.path_source.sub pa).add pt),
    path_back greenR_law h.alive (by upar)
      (fun t ht => ⟨valid t ht, (h.small t ht).ch_source⟩) h.path_bg h.path_source⟩
  intro t ht
  have s := h.small t ht
  exact ⟨s.valid, (s.ch_source.sub (s.ch_actual.mono_cost (by upar))).add
    (s.ch_test.mono_cost (by upar))⟩

variable [NarrowAPI] [DemuxAPI] [StampOK] [RecipeSpec]

namespace Stable
variable {z : Hy Run} (h : Stable z)
include h

/-- The reserve we'll need for replay. -/
lemma red_reserve :
    jBall (50 * gap) (restrictG (greenR (bg z)) (source z - (z.R + copy z))) := by
  have vn := h.toSmall.valid
  have rem : Legal (hot z - copy z) :=
    (h.toSmall.ch_hot.legal (by upar)).minus (h.toSmall.ch_copy.legal (by upar))
  have eq : Ev (source z - (z.R + copy z) = z.f + (hot z - copy z)) :=
    .of_forall (by intro; unfold source; abel)
  refine ((red_cost vn h.impulse (by upar) (by upar) (by upar)).add
    (red_less vn (h.forecast .write) rem)).congr ?_
  exact eq.mono fun e => by rw [e, map_add]; rfl

lemma red_gain : jBall (0 + 1) (redNext z) := by
  have vn := h.toSmall.valid
  refine ((h.red_reserve.mono (by upar)).add ((red_forcing vn h.force).add
    (red_cost vn h.toSmall.ch_copy (by upar) (.const _) (by upar)))).congr (.of_forall ?_)
  intro
  rw [← map_add, ← map_add, sub_add_cancel]
  rfl

variable [BuiltOK]

lemma pin_reserve :
    pBall (50 * gap) (restrictG (greenA (bg z)) (source z - actual z)) := by
  have vn := h.toSmall.valid
  have rem : Legal (hot z - actual z) :=
    (h.toSmall.ch_hot.legal (by upar)).minus (h.toSmall.ch_actual.legal (by upar))
  simp only [source, add_sub_assoc, map_add]
  exact ((amp_forcing vn h.force).add (amp_impulse vn h.impulse)).add
    (amp_less vn (h.forecast .logic) rem)

lemma pin_gain : pBall (0 + 1) (pinNext z) := by
  simp only [pinNext, map_add]
  exact (h.pin_reserve.mono (by upar)).add (amp_hail h.toSmall.valid h.signal)

end Stable

/-! ## Solving -/

structure Active (z : Hy Run) : Prop extends Stable z where
  fix_pin (d : Hy ℝ) : Std YY d → pBall d (z.P - pinNext z)
  fix_red (d : Hy ℝ) : Std YY d → jBall d (z.J - redNext z)

abbrev Config := Primary × Fld

def start (s : Seed → Config) (z : Seed) : Run :=
  ⟨inject z (s z).1, (s z).2⟩

structure Engine (s : Hy (Seed → Config)) : Prop where
  active {z : Hy Seed} : Allowed z → Active (start s z)
  path [Scale] {c : Hy ℝ} {z : Hy (ℝ → Seed)} :
    SeedPath c z → (∀ t : Hy ℝ, Lim t → Allowed (z t)) →
    Stream c (fun t => start s (z t))

lemma exists_engine [BuiltOK] : ∃ s, Engine s := by
  obtain ⟨H, b⟩ := exists_builder
  let run : Hy (Seed → Primary → Run) :=
    fun z pj => ⟨inject z pj, H (inject z pj)⟩
  let step : Hy (Seed → Primary → Primary) :=
    fun z pj => (pinNext (run z pj), redNext (run z pj))
  obtain ⟨sol, mem, path⟩ := strict
    ((ball_sound local_pBall).prod (ball_sound local_jBall))
    (.const 0) Allowed SeedPath step Allowed.path
    (fun {z pj} hz hw =>
      have st := b.stable (z := inject z pj) ⟨hz, hw.1, hw.2⟩
      ⟨st.pin_gain, st.red_gain⟩)
    (by
      intro _ c z pj p q ok
      have r : LiftPath c (fun t => inject (z t) (pj t)) := ⟨p, q.1, q.2⟩
      have ready (t : Hy ℝ) (ht : Lim t) : Ready (inject (z t) (pj t)) :=
        ⟨(ok t ht).1, (ok t ht).2.1, (ok t ht).2.2⟩
      have str : Stream c (fun t => run (z t) (pj t)) :=
        ⟨r, b.path r ready, fun t ht => (b.stable (ready t ht)).toSmall⟩
      exact str.path_next)

  have ready {z : Hy Seed} (hz : Allowed z) : Ready (inject z (sol z)) :=
    ⟨hz, (mem hz).1.1, (mem hz).1.2⟩
  refine ⟨(fun z => (sol z, H (inject z (sol z)))), ?_, ?_⟩
  · exact fun hz => ⟨b.stable (ready hz),
      (fun d sd => ((mem hz).2 d sd).1), (fun d sd => ((mem hz).2 d sd).2)⟩
  · intro _ c z p ok
    have q := path p.alive p ok
    have r : LiftPath c (fun t => inject (z t) (sol (z t))) := ⟨p, q.1, q.2⟩
    exact ⟨r, b.path r (fun t ht => ready (ok t ht)),
      fun t ht => (b.stable (ready (ok t ht))).toSmall⟩

/-! ## Defining the live map -/

@[instance_reducible] def gate (s : Hy (Seed → Config)) : LiveGate :=
  ⟨fun R f w => reading (start s ⟨R, f, w⟩)⟩

class Access [L : LiveGate] : Prop where
  load : ∃ s : Hy (Seed → Config), Engine s ∧ L = gate s

-- The `Engine` predicate doesn't mention [Signals], etc.
-- Unnecessary arguments deliberately dropped at this seam.

@[instance_reducible] def makeGate [BuiltOK] : LiveGate :=
  gate (@Classical.choose _ _ exists_engine)

lemma makeAccess [BuiltOK] : @Access _ _ _ _ _ _ _ _ _ makeGate :=
  letI := makeGate
  ⟨_, Classical.choose_spec exists_engine, rfl⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Hard.makeGate SmoothBranching.CPU.Hard.makeAccess

section
open Ultra Param Code Touch
open scoped FastInstances

lemma split_back [Clock] [Drum] [GreenOps] [GreenAPI] {n f : Hy Fld} :
    Ev (restrictG (green n) f =
      restrictG (greenA n) f + restrictG (greenR n) f + restrictG (green0 n) f) :=
  green_split.mono fun e => by
    simp only [e, restrictG_apply, LinearMap.add_apply, map_add]

variable [Clock]

lemma sig_mono {d e : Hy ℝ} {x : Hy Terms} (h : SignalBall d x) (le : Ev (e ≤ d)) :
    SignalBall e x := fun j => (h j).mono_cost le

lemma sig_sub {d : Hy ℝ} {x y : Hy Terms} (h : SignalBall d x) (k : SignalBall d y) :
    SignalBall d (x - y) := fun j => (h j).sub (k j)

lemma sig_congr {d : Hy ℝ} {x y : Hy Terms} (h : SignalBall d x) (e : Ev (x = y)) :
    SignalBall d y := fun j => (h j).congr (e.mono fun e => congrFun e j)

end

section
open Ultra Param Test Code Touch
open scoped FastInstances

variable [Cal.Device] [Drum] [Ribbons] [Built] [Badges] [Servo] [GreenOps]
  [Touch] [Quartic] [Signals]
variable [TouchAPI] [Soft] [RootOK] [EventKit] [EventKitOK] [ClockOK] [BoxChartAPI]
  [FocusTheory] [DrumOK] [CbLow] [GreenAPI] [NarrowAPI] [DemuxAPI] [StampOK] [RecipeSpec]
  [BuiltOK]

/-! ## The state really reads the quartic, with a big safety margin -/

lemma Active.compare {z : Hy Run} (h : Active z) (s : Shelf) :
    SignalBall (40 * gap) (sample s z.P - qOut (bg z) s z.w) := by
  have vn := h.toSmall.valid
  have pin : pBall (50 * gap) (z.P - restrictG (greenA (bg z)) (test z)) := by
    refine ((h.fix_pin _ (by upar)).add h.toStable.pin_reserve).congr (.of_forall ?_)
    intro
    rw [pinNext, map_add]
    abel
  have rest : Ch 1 (0.95 * S)
      (restrictG (greenR (bg z)) (test z) + restrictG (green0 (bg z)) (test z)) :=
    (red_hail vn h.signal _ (by upar)).add
      ((green0_law.ch vn (by upar) h.toSmall.ch_test.cfld).rfld.mono_cost (by upar))

  refine sig_congr (sig_sub (sig_mono (sampled s (by upar) pin) (by upar))
    (sig_mono (TouchAPI.sample_cost s (by upar) rest) (by upar [shelf_bound (s := s)]))) ?_
  filter_upwards [split_back (n := bg z) (f := test z), TouchAPI.sample_linear, TouchAPI.out]
    with i e lin out
  rw [← (lin s).map_sub, out]
  unfold test at e ⊢
  rw [e, ← (lin s).map_sub]
  congr 1
  abel

lemma makeLiveOK [L : LiveGate] [Access] : LiveOK := by
  obtain ⟨s, run, eq⟩ := Access.load
  subst L
  let := gate s
  constructor
  · intro R f w r i b
    have allowed : Allowed ⟨R, f, w⟩ := ⟨r, i, b⟩
    exact sig_mono ((run.active allowed).compare .logic) (by upar)
  · intro _ c R f w ac g p q v
    have path : SeedPath c (fun t => ⟨R t, f t, w t⟩) := ⟨ac, p, q, v⟩
    exact (run.path path (fun t ht => ⟨(g t ht).1, (g t ht).2.1, (g t ht).2.2⟩)).path_reading

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Hard.makeLiveOK

section
open Ultra Param Test WJ
open scoped Topology ContDiff FastInstances

/-! ## Finishing the high equation -/

private lemma complex_resid {I : Type} [Fintype I]
    (l : LC I ℝ) (r : Jet2 (I → ℝ)) (z : Jet2 (I → ℂ))
    (h : ∀ i, Cc.coords z i = Cc.coords r i) :
    complexify (l.resid r) = l.toComplex.resid z := by
  have h0 i : z.1.1 i = r.1.1 i := h (.val, i)
  have h1 j i : z.1.2 j i = r.1.2 j i := h (.d j, i)
  have h2 j k i : z.2 j k i = r.2 j k i := h (.dd j k, i)
  funext i
  simp [complexify_apply, LC.resid, LC.lower, boxJet, LC.toComplex, LC.a, LC.b, LC.c,
    Matrix.mulVec, dotProduct, Finset.sum_apply, h0, h1, h2, Complex.real_smul]

variable [Clock] [Drum]
  {n f g : Hy Fld} {j : Hy Beam} {d r : Hy ℝ}

lemma wave_complex (cd : Ev (ContDiff ℝ ∞ f)) :
    Ev (toCFld (lWave n f) = linWave n (toCFld f)) :=
  cd.mono fun cd => funext fun x => complex_resid _ _ _ fun i => by
    have h := cd.contDiffAt (x := x) |>.of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)
    have c := (complexify (I := EAlg.SymIx)).contDiff.comp_contDiffAt _ h
    exact (congrFun (diffJet_eq c).symm i).trans (diffJet_complexify h i)

lemma wave_sub (cf : Ev (ContDiff ℝ ∞ f)) (cg : Ev (ContDiff ℝ ∞ g)) :
    Ev (lWave n (f - g) = lWave n f - lWave n g) :=
  (jet_sub cf cg).mono fun e => funext fun x => by
    change (lc n x).resid (j2 (f - g) x) = (lc n x).resid (j2 f x) - (lc n x).resid (j2 g x)
    rw [e, Pi.sub_apply]
    rw [eq_sub_iff_add_eq, ← LC.resid_add, sub_add_cancel]

omit [Drum] in
lemma Legal.smooth (h : Legal f) : Ev (ContDiff ℝ ∞ f) := by
  obtain ⟨_, _, t⟩ := h
  exact t.1

section
variable [ClockOK] [DrumOK] [CbLow]

lemma Legal.wave (h : Legal f) (vn : ValidN n) : Legal (lWave n f) := by
  obtain ⟨_, s, t⟩ := h
  exact (Hard.wave vn t (by upar)).legal (by show_std [s])

lemma Dust.wave (h : Dust f) (vn : ValidN n) : Dust (lWave n f) :=
  fun d s => (Hard.wave vn (h (d + 2) (by show_std [s])) (by upar)).mono_cost (by upar)

end

variable [Scale]

lemma Ping.change {l : Test} (p : Ping l (toCFld f) j d) (eq : Ev (f = g)) :
    Ping l (toCFld g) j d :=
  p.congr (eq.mono (congrArg toCFld))

lemma Ping.found (p : Ping plane (toCFld f) j d) :
    FoundR 0 f j.x j.k d :=
  (ping_plane p.hx p.std).mp p

variable [GreenOps] [GreenAPI]

lemma Ping.LG (p : Ping plane (toCFld (lWave n (restrictG (green n) f) - f)) j d)
    (vn : ValidN n) (hf : Legal f) (fr : Freq j.k r) (hi : Ev (b / 4 < r)) :
    False := by
  have eq : Ev (toCFld (lWave n (restrictG (green n) f) - f) =
      linWave n (green n (toCFld f)) - toCFld f) := by
    have w := wave_complex (n := @n) (hf.back green_law vn).smooth
    have e := back_eq (n := @n) (f := @f) green_law
    exact filter_all _ => by rw [map_sub, ¡w, ¡e]
  exact linWave_green vn hf.cfld.win p.hx fr hi p.std (p.congr eq).wf

lemma Ping.GL (p : Ping plane (toCFld (restrictG (green n) (lWave n f) - f)) j d)
    (vn : ValidN n) (hf : Legal f) (fr : Freq j.k r) (hi : Ev (b / 4 < r)) :
    False := by
  have eq : Ev (toCFld (restrictG (green n) (lWave n f) - f) =
      green n (linWave n (toCFld f)) - toCFld f) := by
    have w := wave_complex (n := @n) hf.smooth
    have e := back_eq (n := @n) (f := lWave n f) green_law
    exact filter_all _ => by rw [map_sub, ¡e, ¡w]
  exact green_linWave vn hf.cfld.win p.hx fr hi p.std (p.congr eq).wf

end

section
open Ultra Param Test Code Touch
open scoped FastInstances

variable [Cal.Device] [Drum] [Ribbons] [Built] [Badges] [Servo] [GreenOps]
  [Touch] [Quartic] [Signals]

/-- The live equation is connected and solved. -/
structure Wired (z : Hy Run) : Prop extends Active z where
  linked : ∀ d : Hy ℝ, Std YY d → SignalBall d (reading z - z.w)

def response : Hy (Run → Fld) :=
  fun z => restrictG (green (bg z)) (source z)

namespace Wired
variable {z : Hy Run} (h : Wired z)
include h

variable [TouchAPI] [Soft] [RootOK]
  [EventKit] [EventKitOK] [ClockOK] [BoxChartAPI] [FocusTheory]

lemma feedback : Dust (actual z - test z) := by
  intro d sd
  have signal : SignalBall (-2 * cushion) z.w := sig_mono h.signal (by upar)
  exact (hail_diff h.toSmall.valid (by upar) sd
    (sampled_zero _ h.pin) signal (h.linked _ sd)).mono_cost (by upar)

variable [GreenAPI]

lemma correction : Dust (z.H - response z) := by
  have dust := h.feedback.back greenA_law h.toSmall.valid
  have pin : Dust (z.P - pinNext z) :=
    fun d s => (h.fix_pin d s).1.mono_cost (by upar)
  have red : Dust (z.J - redNext z) :=
    fun d s => (h.fix_red d s).1.mono_cost (by upar)
  refine ((h.steady.add (pin.add red)).sub dust).congr ?_
  exact (split_back (n := bg z) (f := source z)).mono fun e => by
    simp only [pinNext, redNext, rebuild, response, e, map_add, map_sub]
    abel

variable [DrumOK] [CbLow]

lemma solved [Scale] {j : Hy Beam} {d r : Hy ℝ} (hx : InCh j.x)
    (fr : Freq j.k r) (hi : Ev (b < r)) (sd : Std YY d)
    (p : FoundR 0 (accel (whole z) - z.R - z.f) j.x j.k d) :
    False := by
  let n : Hy Fld := bg z
  let rem : Hy Fld :=
    lWave n (high z - z.H) + resid (plus n (whole z))
  have s := h.toSmall
  have cost : Ch b 0 rem :=
    ((wave s.valid s.slow (by upar)).mono_cost (by upar)).add
      (s.mild.extra.mono_p (by upar))
  have high_wave := wave_sub (n := @n) s.ch_high.1 s.ch_H.1
  have smooth : Legal (response z) := s.legal.back green_law s.valid
  have sol_wave := wave_sub (n := @n) s.ch_H.1 smooth.smooth

  have q : Ping plane (toCFld
      (rem + lWave n (z.H - response z) + (lWave n (response z) - source z))) j d := by
    refine (ping_plane hx sd).mpr (p.congr fun y m => ?_)
    have e := s.mild.correct (hx.mic m)
    exact filter_all _ => by
      have eq : source z = z.R + z.f + (lWave n (high z) - resid (state (whole z)) +
          resid (plus n (whole z))) := rfl
      simp only [rem, eq, ¡high_wave, ¡sol_wave, Pi.add_apply, Pi.sub_apply, (¡e).eq_of_nhds]
      abel

  rcases q.of_radd with q | q
  · rcases q.of_radd with q | q
    · exact ev_const.mp (by upar [hi, q.low fr cost.cfld (.const _) (by unfold b; norm_num)])
    · exact q.dust (h.correction.wave s.valid)
  · exact q.LG s.valid s.legal fr (by upar [hi])

variable [NarrowAPI] [DemuxAPI] [StampOK] [RecipeSpec]

omit [RootOK] in
lemma upper [Scale] {j : Hy Beam} {d r : Hy ℝ}
    (p : Ping plane (toCFld z.H) j d) (fr : Freq j.k r) (hi : Ev (1.1 * b < r)) :
    Ev (1.05 * b * S ≤ d) := by
  have q : Ping plane (toCFld (high z - (high z - z.H))) j d :=
    p.change (.of_forall (sub_sub_cancel ..).symm)
  have cap := p.cap (h.ch_H.cfld.legal (by upar)) fr
  obtain ⟨_, fu⟩ := exists_freq0 _ _ (hi.and cap |>.mono fun x => ⟨x.1.le, x.2⟩)
  rcases q.of_rsub with q | q
  · exact (h.toStable.forecast .write).field_high q ⟨_, fr, cap, fu⟩ (by carith [hi, fu])
  · upar [q.low fr h.toSmall.slow.cfld (by upar) (by unfold b; norm_num), hi]

end Wired

end

section
open Ultra Param Test Code Touch
open scoped FastInstances

variable [Cal.Device] [Drum] [Ribbons] [Built] [Badges] [Servo] [GreenOps]
  [Touch] [Quartic] [Signals]
variable [TouchAPI] [Soft] [RootOK] [EventKit] [EventKitOK] [ClockOK] [BoxChartAPI]
  [FocusTheory] [DrumOK] [CbLow] [GreenAPI] [NarrowAPI] [DemuxAPI] [StampOK] [RecipeSpec]
  [BuiltOK]

/-! ## Replay: take out the predicted writing source (the tide) -/

def tide : Hy (Run → Fld) :=
  fun z => writing (bg z) (qOut (bg z) .write z.w)

namespace Active
variable {z : Hy Run} (h : Active z)
include h

lemma copy_shift : Ch 1 ((S : ℝ) + 30 * gap) (copy z - tide z) := by
  have b := sampled_zero .write h.pin
  have d := h.compare .write
  have y : SignalBall (-2 * cushion) (qOut (bg z) .write z.w) :=
    sig_congr (sig_sub b (sig_mono d (by upar))) (.of_forall (sub_sub_cancel ..))
  exact (write_diff h.toSmall.valid (by upar) (by upar) b y d).mono_cost (by upar)

lemma legal_tide : Legal (tide z) := by
  have := (h.toSmall.ch_copy.legal (by upar)).minus (h.copy_shift.legal (by upar))
  simpa only [sub_sub_cancel] using this

lemma reserve :
    jBall (20 * gap) (restrictG (greenR (bg z)) (source z - (z.R + tide z))) := by
  refine ((h.toStable.red_reserve.mono (by upar)).add
    (red_cost h.toSmall.valid h.copy_shift (by upar) (by upar) (by upar))).congr (.of_forall ?_)
  intro
  rw [← map_add]
  congr 1
  abel

end Active

lemma Wired.tide_replay [Scale] {z : Hy Run} {j : Hy Beam} {d r : Hy ℝ}
    (h : Wired z)
    (p : Ping plane (toCFld (z.H - restrictG (green (bg z)) (z.R + tide z))) j d)
    (fr : Freq j.k r) (lo : Ev (r ≤ 1.1 * b)) :
    Ev (r * S + 10 * gap ≤ d) := by
  let y : Hy Fld := source z - (z.R + tide z)
  have legal : Legal (toCFld y) :=
    (h.toSmall.legal.minus (((h.force.1.mono_p (by upar)).legal (by upar)).plus
      h.toActive.legal_tide)).cfld
  have q : Ping plane (toCFld (restrictG (green (bg z)) y)) j d :=
    p.shift (h.correction.congr (.of_forall (by
      intro
      simp only [response, y, map_sub]
      abel)))
  rcases (q.change split_back).of_radd with q | q
  · rcases q.of_radd with q | q
    · upar [lo, (q.back greenA_law).amp_high h.toSmall.valid legal fr]
    · upar [h.toActive.reserve.2.j_price q fr]
  · upar [lo, (q.back green0_law).g0_high h.toSmall.valid legal fr]

end

section
open Ultra Param Test Bridge Low
open scoped FastInstances

variable [Cal.Device] [Drum] [Scale]

/-! ## Replay: the overlap price test

In checking playback we combine the seen-ray guarantee with the
comparison-field guarantee. We need **both** prices at the same
input to a low-output Green step.
-/

structure Stitch (c : Hy ℝ) (X E : Hy Fld) : Prop where
  legal : Legal X
  small {x : Hy (V 4)} : InCh x →
    Ev (ContinuousAt E x) ∧ ‖E x‖ ≲[sub] hh ^ (0.9985 * (S : ℝ))
  seen {j : Hy Beam} {r a : Hy ℝ} :
    InCh j.x → Seen j → Freq j.k r → Ev (0.998 ≤ r ∧ r ≤ 1) →
    Std YY a → NarrowR E j a → Ev (r * S + 1.80 * A ≤ a)
  back {x k : Hy (V 4)} {r : Hy ℝ} :
    InCh x → NearTime c (x 0) → Freq k r → Ev (b ≤ r) →
    (Ev (r < 2 * b) ∨ Freq (sp k) r) → Pays (E - X) x k (r * S + 1.80 * A)

namespace Stitch
variable [ClockOK] {X E : Hy Fld} {j : Hy Beam} {x : Hy (V 4)} {c d r : Hy ℝ}
  (h : Stitch c X E)
include h

lemma moderate (hx : InCh x) :
    MicMod 0 (E - X) x := by
  have m := (h.legal.mic hx (p := 0)).mod hx.ok
  refine ⟨fun y my => ((h.small (hx.mic my)).1.and (m.1 y my)).mono
    (fun a => a.1.sub a.2), fun y my => ?_⟩
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_sub_le (E y) (X y)))).trans
    ((((h.small (hx.mic my)).2.mono sub_le_powb).trans
      (hx.ok.powb_rpow (by upar)).1).add (m.2 y my))

lemma low (p : Ping plane (toCFld X) j d)
    (t : NearTime c j.time) (fr : Freq j.k r) (band : Ev (b ≤ r ∧ r ≤ 0.998))
    (spat : Ev (r < 2 * b) ∨ Freq (sp j.k) r) :
    Ev (r * S + 1.80 * A ≤ d) := by
  rcases (p.change (.of_forall (sub_sub_cancel E _).symm)).of_rsub with q | q
  · have price := q.found.price q.ok (.const _) q.std (by upar)
      (fun _ m => (h.small (q.hx.mic m)).1) (fun _ m => (h.small (q.hx.mic m)).2)
    upar [band, price]
  · exact h.back q.hx t fr (band.mono And.left) spat _ q.std q.found

variable [FocusTheory] [NarrowAPI]

lemma upper (p : Ping bent (toCFld X) j d)
    (t : NearTime c j.time) (fr : Freq j.k r) (band : Ev (0.998 ≤ r ∧ r ≤ 1))
    (spat : Freq (sp j.k) r) (seen : Seen j) :
    Ev (r * S + 1.79 * A ≤ d) := by
  rcases (p.change (.of_forall (sub_sub_cancel E _).symm)).of_rsub with q | q
  · upar [h.seen q.hx seen fr band q.std ((narrow_toCFld_iff q.ok).mp q.box)]
  · obtain ⟨k, e, g⟩ := ((narrow_toCFld_iff q.ok).mp q.box).found q.hx q.std fr
      (by upar [band]) (.const _) (by upar) (h.moderate q.hx)
    have space : ‖sp k - sp j.k‖ ≲[sub] ‖k - j.k‖ :=
      Budget.Bound.of_le (.of_forall (norm_nonneg _))
        (.of_forall ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
          norm_le_pi_norm (k - j.k) i.succ))
    have hi : Ev (1 / 3 < r) := by upar [band]
    have price := h.back q.hx t (fr.box_perturb q.ok hi e) (by upar [band])
      (.inr (spat.box_perturb q.ok hi (space.trans e))) _ (by show_std [q.std]) g
    upar [price]

lemma replay [GreenOps] [GreenAPI] [Ribbons] [Built] [Badges] [DemuxAPI]
    {n : Hy Fld} (vn : ValidN n)
    (p : Ping plane (toCFld (restrictG (green n) X)) j d)
    (t : NearTime c j.time) (fr : Freq j.k r) (band : Ev (b ≤ r ∧ r ≤ 1.1 * b)) :
    Ev (r * S + 1.5 * A ≤ d) := by
  obtain ⟨u, a, s⟩ := green_low vn h.legal.cfld.win p.hx p.std fr (by upar [band])
    (p.back green_law).wf
  suffices Ev (u * S + 1.79 * A ≤ a) by upar [this, s.pay]
  by_cases hi : Ev (0.998 < u)
  · obtain ⟨_, hx, near, fu, q, space, _, see⟩ := s.narrow (by upar [hi])
    exact h.upper ⟨hx, s.std, q⟩ (t.trans near) fu (by upar [hi, s.range])
      (space (by upar [hi, band])) (see (by upar [hi, band]))
  · obtain ⟨x, k, hx, near, fu, q, space⟩ := s.found
    have either : Ev (u < 2 * b) ∨ Freq (sp k) u := by
      by_cases lt : Ev (r < u)
      · exact .inr (space lt)
      · exact .inl (by upar [ev_not.mpr lt, band])
    have price := h.low (j := ⟨x, k⟩) ⟨hx, s.std, q⟩ (t.trans near) fu
      (by upar [ev_not.mpr hi, band, s.range]) either
    upar [price]

end Stitch
end

section
open Ultra Param Test Code Touch
open scoped FastInstances

variable [Cal.Device] [Drum] [Ribbons] [Built] [Badges] [Servo] [GreenOps]
  [Touch] [Quartic] [Signals]
variable [TouchAPI] [Soft] [RootOK] [EventKit] [EventKitOK] [ClockOK] [BoxChartAPI]
  [FocusTheory] [DrumOK] [CbLow] [GreenAPI] [NarrowAPI] [DemuxAPI] [StampOK] [RecipeSpec]
  [BuiltOK]

open Bridge Low
variable [Playback] [RedRead] [Low.Program] [Pulse] [Replayed]

lemma Wired.finish_replay [Scale] {z : Hy Run} {W : Hy Fld} {j : Hy Beam} {d r : Hy ℝ}
    (h : Wired z) (play : PlaybackLaw z.R z.w W)
    (p : Ping plane (toCFld (z.H - Bsoft z.R)) j d)
    (fr : Freq j.k r) (band : Ev (b ≤ r ∧ r ≤ 1.1 * b)) :
    Ev (r * S + 1.5 * A ≤ d) := by
  obtain ⟨B, bridge⟩ := Replayed.replay h.force p.hx.alive
  let n : Hy Fld := bg z
  let G : Hy (Fld →ₗ[ℝ] Fld) := restrictG (green n)
  let src : Hy Fld := z.R + tide z
  let X : Hy Fld := src - lWave n W - lWave n B
  have vn : ValidN n := h.toSmall.valid
  have src_leg : Legal src :=
    ((h.force.1.mono_p (by upar)).legal (by upar)).plus h.toActive.legal_tide
  have b_leg := bridge.regular.legal (.const _)
  have w_leg := play.regular.legal (by upar)

  have stitch : Stitch j.time X (playError z.R z.w W) := by
    refine ⟨(src_leg.minus (w_leg.wave vn)).minus (b_leg.wave vn), play.small, play.seen, ?_⟩
    intro x k u hx t fu hi spc
    have eq : (playError z.R z.w W - X : Hy Fld) =
        (lWave n B - z.R - launch n : Hy Fld) := by
      funext i
      simp only [X, src, tide, n, bg, playError]
      abel
    rw [eq]
    exact bridge.residual hx t fu hi spc

  have hi : Ev (b / 4 < r) := by upar [band]
  have eq : Ev (z.H - Bsoft z.R =
      ((z.H - G src) + G X) +
      ((G (lWave n W) - W) + (G (lWave n B) - B)) +
      (W + (B - Bsoft z.R))) := .of_forall (by
    intro
    simp only [X, map_sub]
    abel)

  rcases (p.change eq).of_radd with p | p
  · rcases p.of_radd with p | p
    · rcases p.of_radd with p | p
      · upar [h.tide_replay p fr (band.mono And.right)]
      · exact stitch.replay vn p (.refl _) fr band
    · rcases p.of_radd with p | p
      · exact (p.GL vn w_leg fr hi).elim
      · exact (p.GL vn b_leg fr hi).elim
  · rcases p.of_radd with p | p
    · upar [p.price play.regular.cfld (by upar), band]
    · upar [bridge.overlap p.hx (.refl _) fr band _ p.std p.found]

lemma Wired.hard {z : Hy Run} {W : Hy Fld}
    (h : Wired z) (play : PlaybackLaw z.R z.w W) :
    HardLaw z.R z.f z.H := by
  refine ⟨h.ch_H.mono_cost (by upar), ?_, ?_, ?_⟩
  · intro _ x k _ hx fr hi _ sd p
    exact h.upper (j := ⟨x, k⟩) ((ping_plane (j := ⟨x, k⟩) hx sd).mpr p) fr hi
  · intro _ x k _ hx fr band _ sd p
    exact h.finish_replay play (j := ⟨x, k⟩) ((ping_plane (j := ⟨x, k⟩) hx sd).mpr p) fr band
  · intro _ x k _ _ hx
    exact h.solved (j := ⟨x, k⟩) hx

/-! ## The high solution -/

lemma makeHard [L : LiveGate] [Access] [PlayAPI] : Hard := by
  obtain ⟨s, engine, eq⟩ := Access.load
  subst L
  let := gate s
  obtain ⟨w, settle⟩ := PlayAPI.solution
  let run : Hy (Fld → Fld → Run) :=
    fun R f => start s ⟨R, f, w R f⟩
  have entry {R f : Hy Fld} (hr : Force A R) (hf : Ch 1 (10 * S) f) :
      Allowed ⟨R, f, w R f⟩ :=
    ⟨hr, hf, settle.ball hr hf⟩

  refine ⟨(fun R f => (run R f).H), ?_, ?_⟩
  · intro R f hr hf
    have wired : Wired (run R f) :=
      ⟨engine.active (entry hr hf), settle.fixed hr hf⟩
    obtain ⟨_, play⟩ := settle.playback hr hf
    exact wired.hard play
  · intro _ c R f ac hr pr hf pf
    have path : SeedPath c (fun t => ⟨R t, f t, w (R t) (f t)⟩) :=
      ⟨ac, pr, pf, settle.path ac (fun t ht => ⟨hr t ht, hf t ht⟩) pr pf⟩
    exact (engine.path path (fun t ht => entry (hr t ht) (hf t ht))).path_H

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Hard.makeHard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Hard
