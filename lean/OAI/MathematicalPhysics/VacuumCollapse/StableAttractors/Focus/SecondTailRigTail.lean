module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Route
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailFlare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailShowcase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBoundary
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools

-- end internal

/-!
# Estimates for incoming exterior transport

[V] K. See the end of the file (`Track.Fits`) for the combined-lid results:

* estimates and time behavior for the prescribed leads,
  and the match from seeding at entry (via `Flare`);
* the two driver estimates after pencil extraction.
  Here use the trench property and hence, near the axis, plot estimates
  exploiting cusp cancellation and column evolution.

## Drivers in the echoed band

Two bounds at a given tick, in an incoming beam echo:

* `eik_driver`: eikonal residual (real driver `gapF`);
* `amp_driver`: amplitude driver minus the transport of the proposed
  incident term (`gapA` minus `aOp` applied to `lead`).

For the latter, we can temporarily put prescribed incoming lead columns at
the current tick into the amplitude itself. This makes the modified fast
wave residual exactly the defect of interest, by the formal diagonal
calculation on panels (`Ticket.drive_eq`; up to a frequency factor).
Thus even *before* the transport solution, we can access the fast wave
estimates that require having all incident columns.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
noncomputable section

-- begin internal

section
open Band Set Filter Topology Veil ER Job.Venue Gauge
open scoped Accelerate

variable {c : Source.Config} [c.Ready] {j : Job c}
variable {G : Gauge} {I : Set ℝ} {v : j.Venue} {pin : Bool}

/-! ### Where to test -/

/-- Dock in actual coordinates: echo-shifted incoming leg. -/
def dock (v : j.Venue) (i : j.Id) (n : ℤ) : Set Pt :=
  {x | j.echo (-n) x ∈ Skein.leg v i .incoming (4 * j.w)}

variable {i : j.Id}

/-- A point there, tested up to a time lid. -/
structure Dock (v : j.Venue) (I : Set ℝ) (i : j.Id) (n : ℋ ℤ) (x : ℋ Pt) : Prop
    extends Scene v where
  mem : Ev (x ∈ dock v i n)
  time : Ev (x 0 ∈ I)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (Pt → E)}
    {r : ℝ} {n : ℋ ℤ}

/-- Test rig expenses at every point of the dock, via the chart
comparison `rig_iff` on the unshifted leg. -/
lemma Scene.dock_iff (h : Scene v) :
    v.RigBd G I i n (4*j.w) r ((f ∘ j.echo n) ∘ v.fly i) ↔
      ∀ x : ℋ Pt, Dock v I i n x → G.Sym ⊤ f x (j.cost x) (j.ρ x ^ r) := by
  rw [(Skein.play h).rig_iff h.four.2]
  constructor
  · intro hb x hx
    have s := hb (j.echo (-n) x) (by
      evt [hx.mem, hx.time] with m t
      exact ⟨m, by change j.echo n (j.echo (-n) x) 0 ∈ I; rwa [j.echo_echo_neg]⟩)
    have q : G.Sym ⊤ (fun y => f (j.echo n (j.echo (-n) y))) x _ _ :=
      Sym.translate (v := X.cons ((-n : ℤ) * j.root.L) 0) s
    simpa only [Job.echo_echo_neg, Job.echo_cost, Job.echo_ρ] using q
  · intro hb y hy
    have m := hy.mono fun h => h.2
    have s := hb (j.echo n y) ⟨h, hy.mono (fun a => by
      simpa only [dock, mem_ofPred_eq, j.echo_neg_echo] using a.1), m⟩
    simp only [Job.echo_cost, Job.echo_ρ] at s
    exact Sym.translate (v := X.cons (n * j.root.L) 0) s

end

omit [c.Ready] in
lemma Scene.dock_ext {x : Pt} {n : ℤ} (h : Scene v) (hx : x ∈ dock v i n) : x ∈ v.exterior :=
  h.echo_ext.mp hx.1.1

namespace Dock
variable {x : ℋ Pt} {n : ℋ ℤ}

lemma dense (d : Dock v I i n x) : Ev (x ∈ closure (interior (dock v i n))) := by
  evt [d.mem] with hx
  let e := Homeomorph.addRight (X.cons ((-n : ℤ) * j.root.L) (0 : X 3))
  change x ∈ closure (interior (e ⁻¹' Skein.leg v i .incoming (4*j.w)))
  rw [← e.preimage_interior, ← e.preimage_closure]
  exact (Skein.play d.toScene).leg_dense d.four hx

omit [c.Ready]

lemma ext (d : Dock v I i n x) : Ev (x ∈ v.exterior ∧ x 0 ∈ I) :=
  Ev.and_iff.mpr ⟨d.mem.mono (fun m => d.dock_ext m), d.time⟩

lemma point (d : Dock v I i n x) : Stem.Point j x :=
  ⟨d.ground, d.ext.mono fun e => e.1.1⟩

lemma rig {z : Center j G} (d : Dock v I i n z.y) (ha : z.Active) :
    z.OnRig v i n :=
  ⟨d.sound, ha, d.mem.mono fun m => m.1.2⟩

end Dock

/-! ### Eikonal driver -/

namespace World.Show

variable {a : Tone} {w : ℋ (World j)}
  (h : Show v pin a.tick G I w)

include h

lemma optic {n : ℋ ℤ} {z : Center j G} (hz : z.OnRig v i n) (ht : Ev (z.t ∈ I)) :
    z.pulse (w.optic a.tick) :=
  Center.pulse_steps fun _ _ => hz.phase ht (h.inc _)

lemma eik_driver (i : j.Id) (n : ℋ ℤ) :
    v.RigBd G I i n (4*j.w) (bonus c - 1) ((w.gapF a ∘ j.echo n) ∘ v.fly i) := by
  rw [h.scene.dock_iff]
  intro x d
  have sm : Ev (w.gapF a =ᶠ[𝓝 x] fun y => -(w.extPanel.eik a y).re) := by
    evt [h.ticket, d.ext] with t e
    exact t.f_germ e.1 _
  suffices G.Sym ⊤ (w.extPanel.eik a) x (j.cost x) (j.ρ x ^ (bonus c - 1)) from
    (this.clm Complex.reCLM).neg.congr sm
  refine d.point.warm_cold (fun p => (h.tame d.ext p).eik le_rfl) ?_
  rintro z ha rfl
  have s := (h.mast ha d.time).eik (h.optic (d.rig ha) d.time) (w.noise a.tick)
  have t := plot_est s a.tick
  refine (avg_sym a.tick (fun θ => t.clm (star (a.cis θ) • Complex.ofRealCLM))).via_thick
    (UCAt.of_ev ?_) d.dense ?_
  · evt [h.ticket, d.ext] with t e
    exact (t.actual e.1 _).eik le_rfl
  · evt [h.ticket] with t
    exact .of_forall fun y m => (t.optic (t.dock_ext m)).symm

end World.Show

/-! ### Amplitude driver -/

lemma Scene.op_reg (h : Scene v) {x : Pt} (hx : x ∈ v.band i (4*j.w))
    {a : Pt → Ten ℂ} (ha : CAt ⊤ a x) : CAt ⊤ (aOp j i a) x := by
  -- Slot regularity via a dummy panel:
  let P : Panel := ⟨fun _ => j.base.pull, fun _ => j.ink, fun _ => (j.beam i).phase, fun _ => a⟩
  have g := h.ground.deck.pull_smooth _ hx.1.1
  have hp : Panel.Smooth P x 0 :=
    ⟨fun _ _ => g, fun _ _ => h.ground.ink_smooth _ hx.1.1.1,
     fun _ _ => contDiffAt_pi.mp ((Skein.play h).atBand h.four.2 hx).dec_reg _, fun _ _ => ha⟩
  have b (l) : CAt ⊤ (fun y => j.scope i y l) x :=
    UnitSym.single.mp (hp.tame.low l 0 le_rfl)
  have inv := (invTen_cAt (h.ground.temporal hx.1.1).lorentz.det).comp x g
  have det : CAt ⊤ (fun y => Raw.det (j.base.pull y)) x :=
    Raw.det.polyrel (PolyRel.reg ℝ ⊤ x) _ 0 (contDiffAt_pi.mp g)
  let ι := Complex.ofRealHom
  refine (det.pow 3).smul (contDiffAt_pi.mpr ?_)
  refine Pencil.transport.polyrel (PolyRel.reg ℂ ⊤ x) (fun y => Pencil.map ι (j.scope i y)) 0
    (fun l => Complex.ofRealCLM.contDiff.contDiffAt.comp x (b l))
    (fun y => ι ∘ invTen (j.base.pull y)) 0
    (fun l => Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_pi.mp inv l))
    _ 0 (contDiffAt_pi.mp ha) _ 0 (fun l => contDiffAt_pi.mp (ha.pd l le_top))

open Flare

/-- Specification: tone, entry tick, beam. -/
structure Cue (j : Job c) where
  a : Tone
  e : Tick
  i : j.Id

namespace Cue
variable (p : Cue j) (u : Harp j) (w : World j) (n : ℤ)

/-- Proposed lead term in beam coordinates, before echo translation. -/
def note (t : Tone) := j.lead p.e u w.log t p.i n

def lead := leading p.e u w.log p.i n

omit [c.Ready] in
lemma echo_lead (t) : p.lead u w n t ∘ j.echo n = p.note u w n t := by
  funext y
  simp only [lead, leading, note, Function.comp_apply, Job.echo_neg_echo]

/-- Actual panel; replace the top-tick amplitudes. -/
def play : Panel :=
  { w.extPanel with
    a := fun t => if t.tick = p.a.tick then p.lead u w n t else w.scroll.A t }

def crowd := gig p.a.tick p.e u w.log p.i n (p.play u w n).a

/-- Ribbon for this modified panel. Use the `gig` construction in the
amplitude slot, with precisely the required incident wave columns. -/
def flag := w.flag p.a.tick (p.crowd u w n)

/-- Driver-minus-transport defect in actual coordinates. -/
def drive := w.gapA p.a - aOp j p.i (p.note u w n p.a) ∘ j.echo (-n)

end Cue

namespace World.Ticket

variable {p : Cue j} {u : Harp j} {w : World j} {n : ℤ} {x : Pt}
  (h : Ticket v pin p.a.tick w) (hu : Harp.Choir p.i p.e u)
  (hx : x ∈ dock v p.i n)
include h hu hx

lemma play : (p.play u w n).Actual x p.a.tick := by
  have b := h.actual (h.dock_ext hx) p.a.tick
  refine ⟨⟨b.g, b.d, b.φ, fun t ht => ?_⟩, fun t ht hk => ?_⟩
  · simp only [Cue.play]
    split
    · exact h.card.leading_c h.toScene hu hx.1 t
    · exact b.a t ht
  · simp only [Cue.play, Tone.tick_opp]
    split
    · apply Panel.Match.germ
      have dec := ((Skein.play h.toScene).atBand h.four.2 hx.1).near_label
      filter_upwards [(j.echo_reg _ _).continuousAt.eventually dec] with y hy
      exact hu.flip _ _ _ _ hy
    · exact b.real t ht hk

lemma flag {d} (hl : Lit p.a.tick w d) (hs : x ∈ shore d) :
    Band.Fits p.a.tick x (p.play u w n) (p.flag u w n).plot :=
  have f := h.fan (h.dock_ext hx) hl hs
  ⟨h.play hu hx, f.metric, f.phase, f.ink,
    h.card.sample h.toScene hu hx.1 h.sings (h.play hu hx).a⟩

lemma drive_c : CAt ⊤ (p.drive u w n) x :=
  (h.gap_smooth (h.dock_ext hx) p.a).2.sub
    ((h.op_reg hx.1 (h.card.lead_c h.toScene hu _ _ hx.1)).comp x (j.echo_reg _ _))

/-- Defect as scaled residual. -/
lemma drive_eq (hk : p.a.k ≠ 0) (ha : w.scroll.A p.a = 0) :
    p.drive u w n x = (-(Complex.I * p.a.k)⁻¹) • (p.play u w n).wave p.a x := by
  let r := X.cons (n * j.root.L) (0 : X 3)
  let y := j.echo (-n) x
  have e : y + r = x := j.echo_echo_neg ..
  -- The modified and old panels in beam coordinates agree below this tick;
  -- they are over the same base pencil (the scope).
  let P := (p.play u w n).shift r
  have s := h.sight₄ h.toScene n hx.1 p.a.tick
  have hz : p.a.tick ≠ 0 := fun e => hk (congrArg Tone.k (Tone.tick_eq_zero.mp e))
  have sm : P.Smooth y p.a.tick :=
    Panel.Smooth.shift (by rw [e]; exact (h.play hu hx).toSmooth)
  have jnt : Panel.Joint P (w.ep n) (j.scope p.i y) y p.a.tick := by
    refine ⟨s.model _, sm, s.toSmooth, hz, s.scope, ?_⟩
    intro t ht
    refine Panel.jet_congr (fun _ => .refl _ _) (fun _ => rfl) (fun _ => .refl _ _)
      (fun _ => .eq ?_)
    simp only [P, Cue.play, Panel.shift, ite_eq_right ht.ne]
    rfl
  -- The amplitude difference is exactly the lead. Apply the diagonal lemma.
  have amp : P.a p.a - (w.ep n).a p.a = p.note u w n p.a := by
    rw [w.ep_a, ha, Pi.zero_comp, sub_zero, ← p.echo_lead u w n p.a]
    simp only [P, Panel.shift, Cue.play, ↓reduceIte]
    rfl
  have eq := jnt.fast hk
  rw [amp, scope_trans, Panel.wave_shift, e, w.ep_wave,
    show j.echo n y = x from e] at eq
  have nz : (Complex.I * p.a.k) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
  rw [sub_eq_iff_eq_add.mp eq, smul_add, neg_smul, inv_smul_smul₀ nz,
    Cue.drive, Pi.sub_apply, h.gap_a _ (h.dock_ext hx), sub_eq_add_neg, add_comm]
  rfl

end World.Ticket

/-- Current problem at a nonzero frequency of a given tick.
Amplitude not yet inserted at the target tone.
Incoming estimates available through all earlier ticks. -/
structure World.Demand (p : Cue j) (v : j.Venue) (pin : Bool)
    (G : Gauge) (I : Set ℝ) (u : ℋ (Harp j)) (w : ℋ (World j)) : Prop
    extends Show v pin p.a.tick G I w where
  lit : ∃ d, Collar j d ∧ Ev (Lit p.a.tick w d)
  tune : Harp.Tune G p.i p.e u
  fast : p.a.k ≠ 0
  incident (t : Tone) (_ : t.tick < p.a.tick) :
    v.IncAmp G I p.e u w.log t (w.scroll.A t)
  quiet : Ev (w.scroll.A p.a = 0)

namespace World.Demand

variable {p : Cue j} {u : ℋ (Harp j)} {w : ℋ (World j)}
  {n : ℋ ℤ} {x : ℋ Pt} (h : Demand p v pin G I u w)
include h

local notation "R" => (j.m + bonus c - 1)

lemma lead (d : Dock v I p.i n x) (t : Tone) :
    G.Sym ⊤ (p.lead u w n t) x (j.cost x) (j.ρ x ^ j.m) := by
  refine h.scene.dock_iff.mp ?_ x d
  simp only [Cue.echo_lead, Cue.note]
  exact h.sustain.lead_bound d.sound h.tune _

lemma error (d : Dock v I p.i n x) (t : Tone) (ht : t.tick ≤ p.a.tick) :
    G.Sym ⊤ ((p.play u w n).a t - p.lead u w n t) x (j.cost x) (j.ρ x ^ (j.m + bonus c)) := by
  simp only [Cue.play]
  split
  · simp only [sub_self]
    exact Sym.zero
  refine h.scene.dock_iff.mp ?_ x d
  simp only [Pi.sub_comp, Cue.echo_lead]
  exact (h.incident t (ht.lt_of_ne ‹_›)).error _ _

lemma warm (d : Dock v I p.i n x) (hp : Stem.Point.Warm j G x) :
    Panel.Tame G (p.play u w n) x p.a.tick := by
  have t := h.tame d.ext hp
  refine ⟨t.g, t.d, t.φ, fun l hl => ?_⟩
  simp only [Cue.play]
  split
  · exact hp.unit.mp (h.lead d l)
  · exact t.a _ hl

/-- The heart of the amplitude driver estimate.
Incoming lead errors pay for a live plot via `Flare`; `Mast.fast`
uses indicial cancellation; angle-independent terms drop out. -/
lemma cold {z : Center j G} (d : Dock v I p.i n z.y) (ha : z.Active) (θ : ℝ) :
    z.glass.Hit ((p.flag u w n).plot.wave θ - (p.flag u w n).plot.wave 0) (z.d ^ R) := by
  have rig := d.rig ha
  have hl (ℓ : ℕ) (θ : ℝ) : Live z w.log n (p.crowd u w n ℓ θ) :=
    rig.live h.tune (fun t ht => Center.costs ha |>.mp (h.error d t ht)) _ _
  have fast := (h.mast ha d.time).fast rig.pays (h.optic rig d.time) hl
  simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using! (fast θ).sub (fast 0)

lemma wave (d : Dock v I p.i n x) :
    G.Sym ⊤ ((p.play u w n).wave p.a) x (j.cost x) (j.ρ x ^ R) := by
  refine d.point.warm_cold (fun hp => (h.warm d hp).wave le_rfl) ?_
  rintro z ha rfl
  have b := avg_sym p.a.tick (fun θ => (plot_est (h.cold d ha θ) p.a.tick).clm (twirl p.a θ))
  refine b.via_thick (UCAt.of_ev ?_) d.dense ?_
  · evt [h.ticket, h.tune.choir, d.mem] with t u m
    exact (t.play u m).wave le_rfl
  · obtain ⟨_, hp, lit⟩ := h.lit
    evt [h.ticket, h.tune.choir, lit, disk z.near hp.pos] with t u lit mem
    filter_upwards [(shore_open _).mem_nhds mem] with y hy m
    exact ((t.flag u m lit hy).fast_wave h.fast).symm

lemma drive (d : Dock v I p.i n x) :
    G.Sym ⊤ (p.drive u w n) x (j.cost x) (j.ρ x ^ R) := by
  refine ((h.wave d).clm ((-(Complex.I * p.a.k)⁻¹) • .id ℝ _)).via_thick
    (UCAt.of_ev ?_) d.dense ?_
  · evt [h.ticket, h.tune.choir, d.mem] with t u m
    exact t.drive_c u m
  · evt [h.ticket, h.tune.choir, h.quiet] with t u a
    exact .of_forall fun _ m => (t.drive_eq u m h.fast a).symm

lemma amp_driver (n : ℋ ℤ) :
    v.RigBd G I p.i n (4*j.w) R
      ((w.gapA p.a ∘ j.echo n - aOp j p.i (j.lead p.e u w.log p.a p.i n)) ∘ v.fly p.i) := by
  simpa only [Cue.drive, Pi.sub_comp, Function.comp_def, Pi.sub_apply, j.echo_neg_echo] using!
    h.scene.dock_iff.mpr (fun x d => h.drive (n := n) d)

end World.Demand
end

-- end internal

/-! ## Combining the lids -/

public section

namespace Track.Fits
open Job.Venue Set World

variable {c : Source.Config} [c.Ready] {j : Job c} {s : Track j} {w : ℋ (World j)}
variable (hs : Fits s)
include hs

/-! ### The prescribed lead term -/

variable (hw : s.Healthy w)
include hw

theorem lead_bound (a : Tone) (i : j.Id) :
    s.v.RigTest s.K i (4*j.w) j.m (j.lead s.e s.u w.scroll.toLogbook a i) := /-impl-/ by
  have h := hw.score hs.ground
  have hu := hs.harp.tune i s.e
  refine ⟨h.lead_bound hs.sound hu, ?_⟩
  evt [h.card, hu.choir] with hc hu
  exact fun l => (hc.score l).lead_bound hs.sound hu.tune

theorem lead_late (a : Tone) (hz : (s.pin && a.δ) = true) :
    Ev (∀ i n x, j.now n (x 0) ≤ 0 →
      j.lead s.e s.u w.scroll.toLogbook a i n x = 0) := /-impl-/ by
  obtain ⟨hp, ha⟩ := Bool.and_eq_true_iff.mp hz
  evt [(hw.score hs.ground).card, hw.tempo] with hc ht
  rw [hp] at ht
  exact hc.lead_late ht (by simpa [pin] using hp) _ ha

theorem lead_echo (a : Tone) (hz : (s.pin && a.δ) = false) :
    Ev (∀ i n, j.lead s.e s.u w.scroll.toLogbook a i n =
      j.lead s.e s.u w.scroll.toLogbook a i 0) := /-impl-/ by
  evt [(hw.score hs.ground).card, hw.tempo] with hc ht
  exact hc.lead_echo ht s.e _ hz

/-- Starting amplitude. -/
theorem strum_error {a : Tone} (ha : a.tick = s.e) (i : j.Id) :
    s.v.RigTest s.K i (4*j.w) (j.m + bonus c)
      (fun n => s.v.strum s.u i a.k - j.lead s.e s.u w.scroll.toLogbook a i n) := /-impl-/ by
  have h := (hw.score hs.ground).card
  rw [← ha]
  have hu := hs.harp.tune i a.tick
  refine ⟨hs.toScene.strum_error hu h, ?_⟩
  evt [h, hu.choir] with hc hu
  exact fun _ => hs.toScene.strum_error hu.tune (.all hc)

/-! ### Exterior pencil -/

/-- Driver estimate for phase transport. -/
theorem eik_driver (a : Tone) (i : j.Id)
    (hd : ∀ t ≤ a.tick, Dug s.K w t) :
    s.v.RigTest s.K i (4*j.w) (bonus c - 1)
      (fun n => w.gapF a ∘ j.echo n) := /-impl-/ by
  have h := hs.showcase hw hd
  exact ⟨h.now.eik_driver i, h.classic.mono fun t l => (t l).eik_driver i⟩

/-- Driver minus transport of lead, for amplitude transport. -/
theorem amp_driver (a : Tone) (ha : a.k ≠ 0) (i : j.Id)
    (hd : ∀ t ≤ a.tick, Dug s.K w t)
    (hr : ∀ t ≤ a.tick, Ev (Reads s.r w t))
    (hi : ∀ l : Tone, l.tick < a.tick → Incident s.v s.K s.e s.u w l)
    (hz : Ev (w.scroll.A a = 0)) :
    s.v.RigTest s.K i (4*j.w) (j.m + bonus c - 1)
      (fun n => w.gapA a ∘ j.echo n -
        aOp j i (j.lead s.e s.u w.scroll.toLogbook a i n)) := /-impl-/ by
  have h := hs.showcase hw hd
  have lit := hs.lit hw hr
  have tune := hs.harp.tune i s.e
  let p : Cue j := ⟨a, s.e, i⟩
  have now : Demand p s.v s.pin s.K.g univ s.u w :=
    ⟨h.now, lit, tune, ha, fun _ ht => (hi _ ht).now, hz⟩
  refine ⟨now.amp_driver, ?_⟩
  -- Also with ordinary bounds: all the incident conditions
  -- eventually hold simultaneously on every finite time lid.
  have inc : Ev (∀ t : Tone, t.tick < a.tick → let u := s.u; let w := w; ∀ l,
      s.v.IncAmp ordinary (Iio l) s.e u w.log t (w.scroll.A t)) :=
    ev_tones_lt fun _ ht => (hi _ ht).classic
  obtain ⟨d, hd, lit⟩ := lit
  evt [h.classic, lit, tune.choir, inc, hz] with sh lit choir inc hz
  intro l
  let w' := w
  let u' := s.u
  have test : Demand p s.v s.pin ordinary (Iio l) u' w' :=
    ⟨sh l, ⟨d, hd, Ev.all lit⟩, choir.tune, ha, fun _ ht => inc _ ht l, Ev.all hz⟩
  exact test.amp_driver

end Track.Fits

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
