module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentDamping
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Damp.Splice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamGrabAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRowAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamResponseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOKAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpaceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation

-- internal

/-!
# Constraint damping on the last wire

Proves `damping` (at end) by building the nonlinear positive-harmonic test
(`Muffle`, `Splice`) extracting one positive printing signal.
Throughout we work with the *same* low input `e`.

A monochromatic trace is recovered on the last three legs using
linear provenance; we launch it (with appropriate sign) and track
the resulting one-sided solution through cells L, G, M and P.
Here a `Channel` is one active flow: fundamental harmonic known from
the bare beam, higher harmonics meeting a bonus cost, wrong sign
absent. One cell with one active input relays its Channel; G
combines three in the bare trilinear law. These are applications of
`Beam.Positive`.

Put an extra factor of cost `0.004 b` and a parameter `t` on the launches.
Then at P the field has a cubic model as in `Prism`, given by
the user's `lightWave`. This will give the damping estimate.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

section
namespace Damp
open scoped Price

open Scale Fifth

open Cell
open RefTime (here here_has here_agrees)
open scoped Accelerate FastAdditive

variable [Epoch]
section

/-! ## One channel -/

/-- One-sided trace on a slot, with known payload in the fundamental.
Cost `q`; additional cost `d` on higher harmonics. -/
structure Channel (s : ℋ ℤ) (q d : ℝ) (v : ℋ HTrace) (u : ℋ Profile) : Prop where
  sign : Sign s
  safe : Safe capCost q v
  pos : Positive s v
  bonus : Bonus s (q+d) v
  sim : K.Similar (v s) u

variable {q d : ℝ} {e : ℋ LF}

omit [Epoch] in
theorem OneSided.congr {v v' : ℋ HTrace} (h : OneSided v) (e : Ev (v = v')) :
    OneSided v' := by
  obtain ⟨s, hs, p⟩ := h
  exact ⟨s, hs, fun n hn => (p n hn).congr (by evt [e]; rw [e])⟩

omit [Epoch] in
theorem oneSided_dark {v : ℋ HTrace} (h : K.TrVanish v) : OneSided v :=
  ⟨1, .all (.inl rfl), fun n _ => h n⟩

namespace Channel

variable {s : ℋ ℤ} {v : ℋ HTrace} {u : ℋ Profile}

theorem tone (h : Sign s) : Tone s := by
  rcases Ev.or_iff.mp h with p | m
  · exact Tone.one.congr (p.mono Eq.symm)
  · exact Tone.one.neg.congr (m.mono Eq.symm)

theorem adjust {q' : ℝ} {v' : ℋ HTrace} {u' : ℋ Profile}
    (h : Channel s q d v u) (le : q' ≤ q)
    (eq : Ev (v = v')) (sim : K.Similar u u') :
    Channel s q' d v' u' where
  sign := h.sign
  safe := (h.safe.mono le_rfl le).congr eq
  pos n hn := (h.pos n hn).congr (by evt [eq]; rw [eq])
  bonus n hn := ((h.bonus n hn).mono (by price)).congr (by evt [eq]; rw [eq])
  sim := (h.sim.trans sim).congr (by evt [eq]; rw [eq]) (.all rfl)

theorem pulseIn (hs : Sign s) (hu : K.Rapid capCost q u) :
    Channel s q d (pulse s u) u := by
  have off (n : ℋ ℤ) (hne : Ev (n ≠ s)) : K.Vanish (pulse s u n) :=
    Vanish.zero.congr (by evt [hne]; rw [pulse, ite_eq_right hne])
  constructor
  · exact hs
  · exact safe_pulse (tone hs) hu
  · intro n hn
    apply off
    evt [hs, hn]
    intro eq
    rw [eq] at hn
    rcases hs with pos | neg
    · rw [pos] at hn; contradiction
    · rw [neg] at hn; contradiction
  · exact fun n hn => (off n hn).pays _
  · exact .of_eq (.all (ite_eq_left rfl))

end Channel

theorem self (c : ℋ Cell) (e : ℋ LF) : here.Agrees (view c) e e :=
  here_agrees.mpr fun _ _ => by simp only [sub_self]; exact .zero

def signal [Cur] (e : LF) (c : Cell) (i : Addr) (s : ℤ) (u : Profile) : CTenF :=
  fun x => carrier.wave (.harm (c.port i) s) x • c.response e i s u x

/-! ## Through a cell -/

variable [BeamOK] {z : ℋ ℂ}

/-- If there's one active slot, we can compute even the waveform
on this cell, modulo bonus cost. -/
theorem single {c : ℋ Cell} {i : ℋ Addr} {s : ℋ ℤ}
    {u : ℋ Profile} {f : ℋ Feed} {p : ℝ}
    (he : BeamLF slopeCost e) (hc : Ev c.Ok) (hi : Ev (i ∈ c.inputs))
    (hq : runCost + 5 ≤ q) (hd : d ≤ q)
    (hz : K.Modt z) (hu : K.Rapid capCost p u)
    (on : Channel s (q + duration c) d (f i) (z • u))
    (off : Ev (∀ j ∈ c.inputs, j ≠ i → f j = 0)) :
    Fires e c f ∧
    Channel s (q-1000) d (yieldAt e c f i) (z • c.pass e i s u) ∧
    ∀ x : ℋ (X 4), (view c).has x →
      K.Bd (-(q+d-1000)) ((c.raw e f).wave x - z • signal e c i s u x) := by
  have floor : 20 ≤ q := by price [runCost_ge]
  have fed : Fed c.inputs slopeCost (q + duration c) f := by
    intro j hj
    by_cases eq : Ev (j = i)
    · exact on.safe.congr (by evt [eq]; rw [eq])
    · apply Safe.zero.congr
      evt [off, hj, Ev.not_iff.mpr eq] with off hj ne
      exact (off j hj ne).symm
  obtain ⟨low, pos, bonus, sim, side, wave⟩ := positive_one hc he hi on.sign floor hd
    fed on.pos on.bonus (fun j hj ne =>
      TrVanish.zero.congr (by evt [off, hj, ne]; exact (off j hj ne).symm))

  have tone := Channel.tone on.sign
  have actual := on.safe.rapid s
  have target := hu.smul hz.choose_spec
  refine ⟨⟨Trial.mono ⟨fed, low⟩ hq, ?_⟩, ⟨on.sign, ?_, pos, ?_, ?_⟩, ?_⟩
  · intro j hj
    by_cases eq : Ev (j = i)
    · exact OneSided.congr ⟨s, on.sign, pos⟩ (by evt [eq]; rw [eq]; rfl)
    · exact oneSided_dark (side j hj (Ev.not_iff.mpr eq))
  · have slot := hi.mono (fun a => c.inputs_sub a)
    exact ((raw_cost hc he floor fed).ends.finish i slot).mono le_rfl (by price)
  · exact fun n hn => (bonus n hn).mono (by price)
  · have law := passLaw hc hi tone slopeCost
    have link := law.sync he he actual target (here_has _) (self _ _) on.sim
    simp only [here, shift_zero] at link
    exact sim.trans (link.trans ((law.linear he).smul hu hz))
  · intro x hx
    have law := responseLaw hc hi tone slopeCost
    have sync := here_agrees.mp (law.sync he he actual target (self _ _) (fun _ => on.sim)) _ hx
    simp only [here, shift_zero] at sync
    have lin := ((law.smul he hu hz) 0 (-(q+d-1000))).bd _ hx
    simp only [view, one_mul, Pi.sub_apply, Pi.smul_apply] at lin
    have both := (sync _).add (bd_iff_dom.mpr lin)
    simp only [sub_add_sub_cancel] at both

    have error : K.Bd (-(q+d-1000)) (signal e c i s (f i s) x - z • signal e c i s u x) := by
      apply both.mono_left
      evt []
      rw [signal, signal, smul_comm z, ← smul_sub, norm_smul, Carrier.norm_wave, one_mul]
    exact ((wave _ hx).add error).congr (.all (sub_add_sub_cancel ..))

theorem signal_band {c : ℋ Cell} {i : ℋ Addr} {s : ℋ ℤ} {u : ℋ Profile}
    (he : BeamLF slopeCost e) (hc : Ev c.Ok) (hi : Ev (i ∈ c.inputs))
    (hs : Tone s) (hu : K.Rapid capCost q u) :
    (view c).Band 0 2 (5 + duration c - q) (signal e c i s u) := by
  have slot : Ev (board.HasOut (c.port i)) := by
    evt [cellNet, hc, hi]; exact (hc.has (c.inputs_sub hi)).out
  have phase := (view_carrier c).wave_global (hs.mem_harm slot)
  have resp := (responseLaw hc hi hs slopeCost).band he hu
  exact (((resp.widen (by price)).smul_left (phase.widen (by price))).grow (by price))

/-- Three channels collide according to the bare law. -/
theorem collision {g : ℋ Gate} {r : ℋ Far.Row} {u : ℋ (Addr → Profile)} {f : ℋ Feed} {p : ℝ}
    (he : BeamLF slopeCost e) (hg : OnBoard g) (hr : Ev (g.HasRow r))
    (card : Ev (r.inputs.card = 3)) (n : ℋ ℤ)
    (hq : runCost + 5 ≤ q) (hd : d ≤ q)
    (hz : K.Modt z) (hu : Ripe r slopeCost p u)
    (on : ∀ i : ℋ Addr, Ev (i ∈ r.inputs) →
      Channel (r.tone 1 i) q d (f i) (z • u i))
    (off : Ev (∀ i ∈ g.ins, i ∉ r.inputs → f i = 0)) :
    Fires e (gate g n) f ∧
    Channel 1 (3*q-1000) d (yieldAt e (gate g n) f r.out)
      (z^3 • rowOp e g n r 1 u) := by
  have fed : Fed g.ins slopeCost q f := by
    intro i hi
    by_cases active : Ev (i ∈ r.inputs)
    · exact (on i active).safe
    apply Safe.zero.congr
    evt [off, hi, Ev.not_iff.mpr active] with off hi no
    exact (off i hi no).symm
  obtain ⟨low, pos, safe, bonus, sim, side, dark⟩ :=
    positive_row hg n he hr (by price [runCost_ge]) hd fed (fun i hi => (on i hi).pos)
      (fun i hi => (on i hi).bonus)
      (fun i hi no => TrVanish.zero.congr (by evt [off, hi, no]; exact (off i hi no).symm))

  have sign : Sign 1 := .all (.inl rfl)
  refine ⟨⟨Trial.mono ⟨?_, low⟩ hq, ?_⟩, sign, safe, pos, ?_, ?_⟩
  · rw [duration_none (.all rfl), add_zero]
    exact fed.subset (by evt [cellNet, hg]; rw [inputs_gate hg])
  · intro i hi
    by_cases eq : Ev (i = r.out)
    · exact OneSided.congr ⟨_, sign, pos⟩ (by evt [eq]; rw [eq]; rfl)
    by_cases active : Ev (i ∈ r.inputs)
    · exact ⟨_, (on i active).sign, side i active⟩
    exact oneSided_dark (dark i hi (Ev.not_iff.mpr eq) (Ev.not_iff.mpr active))
  · exact fun m hm => (bonus m hm).mono (by price)
  · have actual : Ripe r slopeCost q (r.read 1 f) := fun i hi => (on i hi).safe.rapid _
    obtain ⟨α, ha⟩ := hz
    have target : Ripe r slopeCost (p-α) (fun i => z • u i) :=
      fun i hi => (hu i hi).smul ha
    have law := rowLaw hg n hr Tone.one slopeCost
    have sync := law.sync he he actual target (here_has _) (self _ _) (fun i hi => (on i hi).sim)
    simp only [here, add_zero] at sync
    have scale := law.smul he hu (z := fun _ => z) (fun _ _ => ha.modt)
    refine sim.trans (sync.trans (scale.trans (.of_eq ?_)))
    evt [card]; rw [Finset.prod_const, card]

end

/-! ## Preparing three legs -/

@[price_unfold] def rho : ℝ := -0.012*b + 1 - a - χ/2
@[price_unfold] def threshold : ℝ := 0.0035*b

def factor3 [Cur] (t : ℝ) : ℂ := Complex.ofReal (t^3 * K.val^rho)

/-- Dial up launch suppression for tiny parameters, to resolve cubic
behavior. `d` (the bonus cost) is slightly below the cost of `sigma t`. -/
structure Dial (d : ℝ) (t : ℋ ℝ) : Prop where
  lo : threshold ≤ d
  step : K.Bd (threshold - d) t

section
variable {d : ℝ} {t : ℋ ℝ}

theorem Dial.unit (ht : K.Bd 0 t) : Dial threshold t := ⟨le_rfl, ht.mono (by price)⟩

theorem Dial.small [Ladder] (ht : Dial d t) : K.Bd (-(d+5000)) (sigma t) :=
  (cast_bd (ht.step.mul (K.pow_mag _).bd)).mono (by price)

theorem Dial.amount (ht : Dial d t) : K.Modt (factor3 t) :=
  (cast_bd ((ht.step.pow 3).mul (K.pow_mag _).bd)).modt

/-- Ready to launch: long-leg provenance at the desired harmonic. -/
def Ready (e : ℋ LF) (c : ℋ Cell) (i : ℋ Addr) (s : ℋ ℤ)
    (u v : ℋ Profile) : Prop :=
  2.02*b ≤ duration c ∧ Sign s ∧
  K.Rapid capCost (duration c - 1000) v ∧ K.Similar (c.pass e i s v) u

/-- All the row data and leg provenance we need to build the global test. -/
structure Prepared (w : ℋ Grid) (u : ℋ (Addr → Profile)) (light : ℋ Profile) : Prop where
  good : Ev w.Good
  row : Ev (w.g.HasRow w.r)
  card : Ev (w.r.inputs.card = 3)
  lf : BeamLF slopeCost w.e
  ripe : Ripe w.r slopeCost (-10) u
  lightRapid : K.Rapid capCost (-10) light
  price : Ev (∀ t, sigma t ^ 3 • rowStep w.e w.g w.n w.r 1 u = factor3 t • light)
  launch (j : ℋ Addr) : Ev (j ∈ w.r.inputs) →
    Ready w.e (w.L j) (w.slot j) (w.r.tone 1 j) (u j) (w.v j)

theorem Ready.plots {e : ℋ LF} {c : ℋ Cell} {i : ℋ Addr} {s : ℋ ℤ} {u v : ℋ Profile}
    (h : Ready e c i s u v) : FedPlots c.inputs .arc (shot s v) := by
  intro j _
  have p : K.Plot .arc (fun t => t * K.val^(-0.004*b)) :=
    (K.plot_id _).mul (Plot.const (K.pow_mag _).bd.modt)
  exact ((Plots.const h.2.2.1.pays).smul p).pulse s

omit [Epoch] in
theorem mask {P : ℋ Prop} [∀ [Cur], Decidable P] {v : ℋ (ℝ → HTrace)}
    (h : Ev P → K.TrPlots .arc v) :
    K.TrPlots .arc (fun t => if P then v t else 0) := by
  by_cases hp : Ev P
  · exact (h hp).congr fun _ _ => hp.mono fun p => (ite_eq_left p).symm
  · exact TrPlots.zero.congr fun _ _ => (Ev.not_iff.mpr hp).mono fun p => (ite_eq_right p).symm

namespace Prepared

variable {w : ℋ Grid} {u : ℋ (Addr → Profile)} {light : ℋ Profile}
  (h : Prepared w u light)
include h

theorem layout : OnBoard w.g := h.good.mono (·.layout)

theorem gateOK : Ev w.G.Ok := h.good.mono (·.gateOK)
theorem input : Ev (w.i ∈ w.P.inputs) := h.good.mono (·.input)

variable [BeamOK] {j : ℋ Addr}

theorem edge (hj : Ev (j ∈ w.r.inputs)) : Ev (Edge (w.L j) (w.slot j) w.G j) := by
  evt [cellNet, hj, h.good] with net hj g; exact g.launch hj

theorem final : Ev (Edge w.M w.o w.P w.i) := by
  evt [cellNet, h.good] with net g; exact g.printEdge

theorem legOK (hj : Ev (j ∈ w.r.inputs)) : Ev (w.L j).Ok := (h.edge hj).mono (·.src)
theorem midOK : Ev w.M.Ok := h.final.mono (·.src)

theorem short : duration w.M = 0 := duration_zero (h.final.mono (·.epoch))

theorem atLeg (ht : Dial d t) (hj : Ev (j ∈ w.r.inputs)) :
    Fires w.e (w.L j) (w.launch j t) ∧
    Channel (w.r.tone 1 j) (d+1000) d (w.gateFeed t j) (sigma t • u j) := by
  have : Ladder := inferInstance
  obtain ⟨_, sign, hv, sim⟩ := h.launch j hj
  have slot : Ev ((w.L j).inputs = {w.slot j}) := .all (inputs_flight ..)
  have inflow : Channel (w.r.tone 1 j) (d+2000 + duration (w.L j)) d
      (w.launch j t (w.slot j)) (sigma t • w.v j) :=
    Channel.pulseIn sign ((hv.smul ht.small).mono le_rfl (by price!))
  obtain ⟨fire, ch, _⟩ := single h.lf (h.legOK hj) (by evt [slot]; simp [slot])
    (by price [ht.lo]) (by price) ht.small.modt hv inflow (by evt [slot]; simp [slot])
  exact ⟨fire, ch.adjust (by price) (hj.mono fun a => (ite_eq_left a).symm) (sim.smul ht.small.modt)⟩

theorem atGate (ht : Dial d t) :
    Fires w.e w.G (w.gateFeed t) ∧
    Channel 1 (3*d+2000 + duration w.M) d (w.midFeed t w.o)
      ((sigma t)^3 • rowOp w.e w.g w.n w.r 1 u) := by
  have : Ladder := inferInstance
  obtain ⟨fire, ch⟩ := collision h.lf h.layout h.row h.card w.n
    (by price [ht.lo]) (by price) ht.small.modt h.ripe (fun _ hi => (h.atLeg ht hi).2)
    (.all (fun _ _ no => ite_eq_right no))
  have len := h.short
  exact ⟨fire, ch.adjust (by price) (.all rfl) .refl⟩

theorem atMid (ht : Dial d t) :
    Channel 1 (3*d+1000 + duration w.P) d (w.printFeed t w.i) (factor3 t • light) := by
  have : Ladder := inferInstance
  have slot : Ev (w.M.inputs = {w.o}) := .all (inputs_flight ..)
  have ripe := (rowLaw h.layout w.n h.row Tone.one slopeCost).rapid h.lf h.ripe
  obtain ⟨_, ch, _⟩ := single h.lf h.midOK (by evt [slot]; simp [slot])
    (by price [ht.lo]) (by price [ht.lo]) (ht.small.pow 3).modt ripe (h.atGate ht).2
    (by evt [slot]; simp [slot])
  have len : duration w.P = 0 := duration_none (.all rfl)
  exact ch.adjust (by price)
    (.all (Eq.symm (ite_eq_left rfl)))
    (.of_eq (h.price.mono (· t)))

theorem atPrint (ht : Dial d t) :
    Fires w.e w.P (w.printFeed t) ∧
    ∀ x : ℋ (X 4), (view w.P).has x →
      K.Bd (-(4*d)) ((w.P.raw w.e (w.printFeed t)).wave x -
        (t^3*K.val^rho) • signal w.e w.P w.i 1 light x) := by
  have : Ladder := inferInstance
  obtain ⟨fire, _, model⟩ := single h.lf (.all w.printOK) h.input
    (by price [ht.lo]) (by price [ht.lo]) ht.amount h.lightRapid (h.atMid ht)
    (.all (fun _ _ ne => ite_eq_right ne))
  exact ⟨fire, fun x hx => (model x hx).mono (by price)⟩

/-- Plotting in the launch parameter: thus we can splice. -/
theorem testbed : Testbed w := by
  have leg (i : ℋ Addr) (hi : Ev (i ∈ w.r.inputs)) :
      Burning w.e (w.L i) (w.launch i) :=
    ⟨(h.launch i hi).plots, fun _ ht => (h.atLeg (Dial.unit ht) hi).1⟩
  have central : Burning w.e w.G w.gateFeed := by
    refine ⟨?_, fun _ ht => (h.atGate (Dial.unit ht)).1⟩
    intro i _
    exact mask fun hi => (leg i hi).run.output h.lf (h.legOK hi) _ ((h.edge hi).mono (·.slot))

  have middle : Run w.e w.M w.midFeed := by
    apply central.tail h.lf h.gateOK h.midOK
    · exact h.short
    · evt [cellNet, h.good] with net g
      exact ⟨_, g.mid.slot, inputs_flight ..⟩
  refine ⟨h.lf, h.good, fun i hi => ⟨(h.launch i hi).1, (leg i hi).run⟩, central,
    ?_, fun _ ht => (h.atPrint (Dial.unit ht)).1⟩
  intro i _
  exact mask fun _ => middle.output h.lf h.midOK _ (h.final.mono (·.slot))

theorem prism [Book] (clear : Clearance)
    {y : ℋ (X 4)} (near : K.Bd (-a) (y - w.P.loc)) (patch : (view w.P).has y) :
    Prism w.e (signal w.e w.P w.i 1 light) y rho w.wave := by
  have : Ladder := inferInstance
  apply h.testbed.prism clear near patch (by price)
  · have len : duration w.P = 0 := duration_none (.all rfl)
    exact (signal_band h.lf (.all w.printOK) h.input Tone.one h.lightRapid).grow (by price)
  · intro t ht x hx
    have a : Dial (3*b) t := ⟨by price, ht.mono (by price)⟩
    exact ((h.atPrint a).2 x hx).mono (by price)

end Prepared
end

/-! ## From a flash -/

def signed (s : ℤ) (u : Profile) : Profile :=
  if s < 0 then Star.star u else u

section

variable {e : ℋ LF} {c : ℋ Cell} {i : ℋ Addr} {s : ℋ ℤ} {u : ℋ Profile}

theorem rapid_signed {p : ℝ} (hu : K.Rapid capCost p u) : K.Rapid capCost p (signed s u) := by
  by_cases h : Ev (s < 0)
  · exact hu.star.congr (h.mono fun p => (ite_eq_left p).symm)
  · exact hu.congr ((Ev.not_iff.mpr h).mono fun p => (ite_eq_right p).symm)

theorem launch_signed [BeamOK] (he : BeamLF slopeCost e) (hc : Ev c.Ok)
    (hi : Ev (i ∈ c.inputs)) (hs : Sign s)
    (len : 2.02*b ≤ duration c)
    {v : ℋ Profile} (hv : K.Rapid capCost (duration c - 1000) v)
    (sim : K.Similar (c.pass e i 1 v) u) :
    Ready e c i s (signed s u) (signed s v) := by
  refine ⟨len, hs, rapid_signed hv, ?_⟩
  rcases Ev.or_iff.mp hs with pos | neg
  · apply sim.congr <;> (evt [pos]; rw [pos]; rfl)
  · have flip := (passLaw hc hi Tone.one slopeCost).flip he hv
    apply (flip.trans sim.star).congr <;> (evt [neg]; rw [neg]; rfl)

end

def Grid.baseInputs (w : Grid) (u : Addr → Profile) : Addr → Profile :=
  fun j => signed (w.r.tone 1 j) (u j)

namespace Grid

theorem match_price [Cur] {w : Grid} (h : w.Good) (u : Addr → Profile) (t : ℝ) :
    sigma t ^ 3 • rowStep w.e w.g w.n w.r 1 (w.baseInputs u) =
      factor3 t • (K.val ^ (χ / 2) • w.g.bare w.e w.n w.k u) := by
  let x := rowStep w.e w.g w.n w.r 1 (w.baseInputs u)
  rw [sigma, ← Complex.ofReal_pow]
  change (t * K.val^(-0.004*b))^3 • x =
    (t^3 * K.val^rho) • (K.val ^ (χ/2) •
      (K.val ^ (-(1-a + delay (w.g.shift w.o))) • x))
  rw [h.shift, show delay 0 = 0 by simp [delay, mark], add_zero, smul_smul, smul_smul]
  rw [mul_pow, ← Real.rpow_mul_natCast K.pos.le]
  simp only [mul_assoc, ← Real.rpow_add K.pos]
  apply congrArg (fun r : ℝ => (t^3 * K.val^r) • x)
  price

variable {w : ℋ Grid} {u : ℋ (Addr → Profile)}

theorem toneSign (h : Ev w.Good) {j : ℋ Addr} (hj : Ev (j ∈ w.r.inputs)) :
    Sign (w.r.tone 1 j) := by
  evt [h, hj]
  obtain ⟨_, hj⟩ := (w.r.mem_inputs j).mp hj
  rw [← hj, h.wf.tone_leaf, mul_one]
  unfold Far.sign
  split
  · exact .inr rfl
  · exact .inl rfl

variable [BeamOK]

theorem prepare (h : Ev w.Good) (he : BeamLF slopeCost w.e)
    (row : Ev (w.g.HasRow w.r)) (arity : Ev (w.r.n = 3))
    (ripe : Ripe w.r slopeCost (-10) u)
    (prov : ∀ j : ℋ Addr, Ev (j ∈ w.r.inputs) →
      Provenance (w.g.consumes j) w.e w.n 0 (u j))
    {light : ℋ Profile} (formula : Ev (light = K.val ^ (χ/2) • w.g.bare w.e w.n w.k u))
    (rapid : K.Rapid capCost (-10) light) :
    ∃ v : ℋ (Addr → Profile),
      Prepared (fun [Cur] => { (w : Grid) with v }) (w.baseInputs u) light := by
  have card : Ev (w.r.inputs.card = 3) := by
    evt [h, arity]
    rw [Far.Row.inputs, Finset.card_image_of_injective _ h.wf.inj,
      Finset.card_univ, Fintype.card_fin, arity]
  -- Select provenance profiles simultaneously, before the possible
  -- conjugation. Use the gain factor m (of magnitude exponent
  -- duration) in the relation for selection: rapidity cost is then
  -- constant (-1000) rather than slot-dependent.
  let m : ℋ (Addr → ℝ) := fun j => Real.exp ((w.L j).hi - (w.L j).lo)
  let R (j : ℋ Addr) (v : ℋ Profile) :=
    K.Rapid capCost (-1000) (m j • v) ∧ K.Similar ((w.L j).pass w.e (w.slot j) 1 v) (u j)
  obtain ⟨v, select⟩ := Sat.selector (R := R)
    (((K.sat_rapid capCost (-1000)).comp (fun p : Addr × Profile => m p.1 • p.2)).and
      (K.sat_vanish.comp fun p : Addr × Profile => (w.L p.1).pass w.e (w.slot p.1) 1 p.2 - u p.1))
  refine ⟨w.baseInputs v, ?_, row, card, he, fun j hj => rapid_signed (ripe j hj), rapid, ?_, ?_⟩
  · exact h.mono fun g => ⟨g.layout, g.wf, g.outs, g.send, g.input, g.port⟩
  · evt [formula, h]; intro t; rw [formula]; exact match_price h _ _
  intro j hj
  have ok : Ev (w.L j).Ok := by evt [cellNet, h, hj]; exact (h.launch hj).src
  obtain ⟨len, t, ht, sim⟩ := prov j hj (h.mono (·.layout))
    (by evt [h, hj]; exact h.ins hj) (.all rfl)
  have mag : K.Mag (duration (w.L j)) (m j) := duration_mag ok
  change K.Rapid capCost (0 + duration (w.L j) - 1000) t at ht
  obtain ⟨hv, sim⟩ := select j ⟨t, (ht.smul mag.bd).mono le_rfl (by price), sim⟩
  have mem : Ev (w.slot j ∈ (w.L j).inputs) := by
    evt []
    rw [show (w.L j).inputs = {w.slot j} from inputs_flight .., Finset.mem_singleton]
  refine launch_signed he ok mem (toneSign h hj) len ?_ sim
  exact ((hv.smul mag.inv.bd).mono le_rfl (by price)).congr
    (.all (inv_smul_smul₀ (Real.exp_ne_zero _) _))

end Grid

/-! ## Damping theorem -/

theorem result [BeamOK] [Book] (clear : Clearance) : Damping := by
  constructor
  intro q c lo hi hc e he M clean f _ fast n d J g k τ u row prov slot rapid y hy patch near
  have : Ladder := inferInstance
  have target : Target q e := ⟨lo, hi, he, c, hc, clean.toEulerClean⟩

  let w : ℋ Grid := ⟨e, g, k, n, f.sender, f.gate, 0⟩
  let light : ℋ Profile := flashAux e d f fast n J
  have lf : BeamLF slopeCost w.e :=
    ⟨⟨by price, le_rfl⟩, he.mono le_rfl (by price) (by price)⟩
  have good : Ev w.Good := by
    evt [row.aboard, row.aboard.valid.clear.wf, row.key, row.outs, row.prints, row.port, slot]
      with layout wf key outs send port slot
    exact ⟨layout, wf.row _ key, outs, send, slot.1, slot.2.trans port.symm⟩
  have ripe : Ripe w.r slopeCost (-10) u := fun j hj =>
    (row.inputs rfl j hj).rapid.mono (by unfold flashTop; price) (by price)
  obtain ⟨launch, ready⟩ := Grid.prepare good lf
    (row.key.mono fun key => ⟨_, key, rfl⟩) row.cubic ripe
    (row.provenance rfl prov) (light := light) row.formula rapid
  have bound : K.Bd (0.020*b - q)
      ((frozen e).linCℂ (metric e) (signal e (lastCell f n) f.gate 1 light) y) :=
    (ready.prism clear near patch).test target hy
  apply bound.congr
  evt [slot]
  unfold lightWave signal
  rw [slot.2]

end Damp
end

-- end internal

open scoped Tactic.Generic

public theorem damping : Usually Damping := /-impl-/ by
  generic ep =>
    have : BeamOK := demand% beamOK
    have : Damp.Book := demand% Damp.Book.usually
    exact Damp.result (demand% read_inactive)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
