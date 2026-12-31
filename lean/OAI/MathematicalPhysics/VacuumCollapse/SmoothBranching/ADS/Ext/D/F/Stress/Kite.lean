module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress.Bearer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutRadar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Road.PolarRace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED.Theory

/-!
# The ticket law

Provider `Badge`.

## Flying the kite

Ticket-priced run. This proves all induction bounds: including coatom
buildup, and **loss-free prices through all middle legs**. First we
capsule all the weak bounds on the assumption of good rounds at lower
indices only. Produce comparison data. Booth interaction then tightens
middle prices to close the induction; also sends us the coatom pairing
law at each crossing.

## Landing at the return ticket

Final projections for the D return stress (Geons F4, ADS demit).
For each signed leaf, tensor load and energy source use the
pilot times a coatom-trail jet. To select the return coefficient
we can use a single gap lane of the trail, even though the gap label
isn't a priori ticketed. Indeed if a pilot speaks, combining its label
with each speaking trail lane gives an allowed, clear sum;
the return listener therefore selects exactly the gap lane.
We then tie tensor load to energy source by opposite transport.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open ZoomCalc
open Road Bare Spool Fees
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway} {z : Cyl} {p : Place}

abbrev flare (a : Bool) (l : f.Leaf) : f.register.Label := .beam l (orient a)

theorem charge_flare (a : Bool) (l : f.Leaf) : charge (flare a l) = stick a l := by
  rw [stick, haul, run_singleton]
  rfl

theorem pureD_flare (a : Bool) (l : f.Leaf) : (flare a l).PureD :=
  ⟨l, _, orient_ne _, rfl⟩

theorem mono_stick (a : Bool) (l : f.Leaf) : Mono (stick a l) l (orient a) :=
  ⟨orient_ne _, look_haul_singleton ..⟩

theorem mono_minus (a : Bool) (l : f.Leaf) : Mono (-stick a l) l (-orient a) :=
  ⟨neg_ne_zero.mpr (orient_ne _), by rw [look_neg, (mono_stick ..).one, Finsupp.single_neg]⟩

theorem coupon_unique (τ : f.Txn) {i j} (hi : f.pay.coupon τ i ≠ 0)
    (hj : f.pay.coupon τ j ≠ 0) : i = j := by
  rcases τ with d|a
  · exact (hi rfl).elim
  · exact ((f.coupon_ne a _).mp hi).trans ((f.coupon_ne a _).mp hj).symm

theorem flare_tick (h : f.Won) (a : Bool) (l : f.Leaf) :
    f.road.Tickets (flare a l) where
  clear := Register.Label.clear_beam ..
  cost := (h.bound.cost_le _).trans (by
    rw [flare, Register.Label.size_beam, orient_size, one_mul]
    unfold Chance.wall
    eprice [])
  unique hi hj := by
    rw [flare, beam_coupon, Finsupp.smul_apply] at hi hj
    exact coupon_unique _ (fun e => hi (smul_eq_zero_of_right _ e))
      (fun e => hj (smul_eq_zero_of_right _ e))

variable {σ : Type}

namespace Ticket
variable (t : Ticket f)

abbrev tick (t : Ticket f) (i : f.Leg) : Index f.c σ := t.pattern.tick i

theorem tick_eq (i) : t.tick (σ := σ) i = token (t.tokenAt i) :=
  t.pattern.tick_basis i

theorem tick_leg (i) : (t.tokenAt i).leg ≠ none := by simp [t.leg_tokenAt]

theorem tick_lt (i) : t.tick (σ := σ) i < t.degree :=
  t.fits_degree.tick_lt i t.legs_degree

abbrev trail (t : Ticket f) (i : f.Leg) : Index f.c σ := t.pattern.tail i t.pins

theorem trail_lt (i) : t.trail (σ := σ) i < t.degree := by
  rw [trail, ← t.pins_degree (σ := σ)]
  exact t.fits_degree.tail_lt i t.legs_degree

end Ticket

variable [Finite σ] {t : Ticket f}
variable {ℓ : f.register.Label} {a : Bool} {l : f.Leaf} {τ : f.Txn}
variable {d : Index f.c σ} {s : Finset f.Leg} {i : f.Leg}

theorem Origin.flare (h : Origin f (t.tick (σ := σ) l.2) ℓ)
    (he : charge ℓ = stick a l) : ℓ = flare a l := by
  obtain ⟨_, _, _, rfl⟩ := (h.at_token (t.tick_eq _)).only_leg (t.tick_eq _) (t.tick_leg _)
  exact Register.Label.ext ((look_charge _ h.clear).symm.trans (he.symm ▸ (mono_stick a l).one)) rfl rfl

namespace Batch
variable (b : Batch f σ)

structure Flight (t : Ticket f) (launch : Launch f) : Prop extends
    b.Oven where
  shoot : b.Shooting launch
  top : b.OK t.degree

def pilot (t : Ticket f) (a : Bool) (l : f.Leaf) : Place → KM :=
  b.lane (t.tick l.2) (flare a l)

def tent (t : Ticket f) (p : Place) (a : Bool) (τ : f.Txn) :=
  stall f p a τ (fun i => b.pilot t a (τ, i) p)

abbrev Round (t : Ticket f) (d : Index f.c σ) :=
  ∀ z ∈ f.onBench,
    (b.stoveAt z).Round (priceKey f) t.pattern (drums f z.2.2) d

structure Drill (t : Ticket f) (launch : Launch f) (d : Index f.c σ) : Prop extends
    b.Flight t launch where
  le : d ≤ t.degree
  prev : ∀ c < d, b.Round t c

variable {b} {launch : Launch f}

theorem Flight.tick (g : b.Flight t launch) (i) : b.OK (t.tick i) :=
  g.top.mono (t.tick_lt i).le

namespace Drill
variable (v : b.Drill t launch d)
include v

theorem good : b.OK d := v.top.mono v.le

theorem fits : t.pattern.Fits d := t.fits_degree.mono v.le

theorem covered : b.Covered d := b.ticket_covered v.le

theorem mono {c} (hc : c ≤ d) : b.Drill t launch c :=
  ⟨v.toFlight, hc.trans v.le, fun _ he => v.prev _ (he.trans_le hc)⟩

theorem note_cost (a l) :
    b.LaunchCost d l (orient a) (noteGain (priceKey f) (d pinTag)) := by
  classical
  unfold noteGain
  split
  · exact v.shoot.ed _ _
  rename_i hn
  have ne : d ≠ token (f.token l) := by
    rintro rfl
    apply hn
    have ht := leaf_leg f l
    exact MI.basis_ne (fun e => ht ((Sum.inl.inj e) ▸ rfl))
  unfold LaunchCost
  rw [Wave.Rail.ed_beam, ite_eq_right ne, smul_zero]
  exact Price.zero

variable [ArcTheory] [ElemTheory] [FourierTheory] [TransferTheory] [FilterTheory] [Bare.Theory]

theorem parade (hz : z ∈ f.onBench) :
    (b.stoveAt z).Parade (priceKey f) t.pattern (drums f z.2.2) d :=
  ⟨b.hearth hz, v.warm hz, v.good.has v.le hz, fun c hc => v.prev c hc z hz⟩

theorem soft_prev (hp : t.pattern.legs d ≠ Finset.univ) (c) (hc : c < d) :
    b.Tender c :=
  fun _ hz => (v.parade hz).tender hp c hc

theorem body_primer (he : t.pattern.legs d = s) (hm : Middle s) (a τ) :
    b.Primer d (haul a τ s) 0 where
  toOK := v.good
  hard := haul_ne _ _ hm.1.proper hm.nonempty.ne_empty
  tender := v.soft_prev (he.symm ▸ hm.1.proper)
  prev _ hz := (v.parade hz).thin he hm.1 a τ

theorem lac_one (a) (l : f.Leaf) (he : t.pattern.legs d = {l.2}) :
    b.Lacquer d (stick a l) 0 l (orient a) where
  toOK := v.good
  toMono := mono_stick ..
  tender := v.soft_prev (he.symm ▸ singleton_proper _)
  prev c hc z hz := by
    rw [stick, base_haul]
    exact (v.parade hz).single he _ _ c hc

theorem lac_co (a) (l : f.Leaf) (he : t.pattern.legs d = {l.2}ᶜ) :
    b.Lacquer d (-stick a l) (-1.05 * priceKey f) l (-orient a) where
  toOK := v.good
  toMono := mono_minus ..
  tender := v.soft_prev (he.symm ▸ co_proper _)
  prev c hc z hz := by
    rw [base_neg, stick, base_haul, ← haul_compl]
    exact (v.parade hz).co he _ _ c hc

variable [GenericTheory] [MotionTheory]

theorem empty (he : t.pattern.legs d = ∅) : b.Tender d :=
  (v.good.tender v.toComb v.covered (fun _ hz => (v.parade hz).empty he)).1

theorem full (he : t.pattern.legs d = Finset.univ) (hz : z ∈ f.onBench) :
    Count (dust (priceKey f)) (-3.09 * priceKey f) (b.fuel 0 d z) := by
  have hh := key_pos f
  have hf := v.good.soft v.covered (by linarith) (fun _ => by linarith)
    (fun _ hx => (v.parade hx).price_fire he)
  exact (hf.fuel v.toComb hz).mono (by unfold Wave.slotFee; linarith only [room_price f])

theorem body (he : t.pattern.legs d = s) (hm : Middle s) (a τ) :
    b.Baked d (haul a τ s) (-0.01 * priceKey f) :=
  (v.body_primer he hm a τ).multiple v.toOven
    (fun ⟨_, _, m⟩ => hm.not_single _ _ _ _ m.one) (by linarith only [key_pos f])
    (fun z hz => ((v.parade hz).many he hm.1.proper a τ).mono (by linarith only [key_pos f]))

variable [Geo.MeridianTheory] [SW.Theory]

theorem one (a) (l : f.Leaf) (he : t.pattern.legs d = {l.2}) :
    b.Capped d (stick a l) (noteGain (priceKey f) (d pinTag)) l := by
  refine (v.lac_one a l he).cap v.toOven
    (by unfold noteGain; split <;> linarith only [key_pos f]) ?_ (v.note_cost a l)
  intro z hz
  rw [stick, (v.parade hz).many_single he]
  exact .zero

theorem co (a) (l : f.Leaf) (he : t.pattern.legs d = {l.2}ᶜ) :
    b.Capped d (-stick a l) (-1.05 * priceKey f) l := by
  have hh := key_pos f
  refine (v.lac_co a l he).cap v.toOven (by linarith) ?_ ((v.shoot.ed _ _).mono (by linarith))
  intro z hz
  rw [stick, ← haul_compl]
  exact ((v.parade hz).many he (co_proper _) _ _).mono (by linarith)

theorem thin (he : t.pattern.legs d = s) (hn : s.Nonempty) (ht : Thin s) (a τ) :
    b.Baked d (haul a τ s) (-0.01 * priceKey f) := by
  rcases ht.cases hn with ⟨i, rfl⟩ | hm
  · exact fun z hz => ((v.one a (τ, i) he).iced z hz).toBake.mono
      (by unfold noteGain; split <;> linarith only [key_pos f])
  · exact v.body he hm a τ

theorem close (hm : ∀ s, t.pattern.legs d = s → Middle s → ∀ a τ z, z ∈ f.onBench →
    Count (priceKey f) 0 (b.fuel (haul a τ s) d z)) : b.Round t d :=
  fun z hz => {
    tender := fun he => v.empty he z hz
    full := fun he => v.full he hz
    note := fun {i} he a τ => by
      rw [← base_haul]
      exact (v.one a (τ, i) he).iced z hz
    co := fun {i} he a τ => by
      rw [← base_haul, ← base_neg, haul_compl]
      exact (v.co a (τ, i) he).iced z hz
    middle := fun he h _ _ => hm _ he h _ _ _ hz
  }

end Drill

/-! ## The stall at a crossing

Every signed leaf has a pilot, even a wrong kind which might never
launch. For comparing any transaction we want the whole stall of
pilot polarizations; we can price these first, just needing the zero round.
-/

def panel (a : Bool) (τ : f.Txn) (z : Cyl) (i : f.Leg) :=
  gleam f (flare a (τ, i)) z

variable [ArcTheory] [ElemTheory] [FourierTheory] [Bare.Theory]

namespace Flight
variable (g : b.Flight t launch)
include g

theorem tick_force (i) (q) (hz : z ∈ f.onBench) :
    b.force q (t.tick i) z = 0 := by
  have hn : ¬ external (t.tokenAt i) := fun e => t.tick_leg i (ext_no_leg e)
  have h0 : t.tick (σ := σ) i pinTag = 0 := t.pattern.pin_tick i
  rw [force, b.fuel_base h0, b.Z_base h0, (g.tick i).jet_rawM _ hz, sub_self, map_zero,
    zero_add, b.urge_base h0]
  by_contra ne
  obtain ⟨ℓ, _, _, nz⟩ := chop_ne ne
  rw [band_S, t.tick_eq, b.sl_zero hn ℓ hz, Pi.zero_apply, smul_zero] at nz
  exact nz rfl

variable [TransferTheory] [FilterTheory] [GenericTheory]

theorem pilot_eq (hz : z ∈ f.onBench) (a l) :
    b.Z (stick a l) (t.tick l.2) z = gleam f (flare a l) z • b.pilot t a l z.2.2 := by
  have h := g.tick l.2
  rw [h.assemble g.wicks hz]
  exact Finset.sum_eq_single (flare a l)
    (fun ℓ ha e => smul_eq_zero_of_right _ (by
      obtain ⟨he, _, ht⟩ := of_roster b.stage hz ha
      rw [h.lane_base (t.pattern.pin_tick _) ht hz]
      exact (h.absent ht (fun ho => e (ho.flare he))).M hz))
    (fun he => smul_eq_zero_of_right _ (by
      rw [lane, charge_flare]
      exact by_contra fun ne => he ((h.lineZ g.wicks _).roster_mem b.stage h.thru
        (flare_tick b.won ..) hz ne)))

variable [Geo.MeridianTheory] [SW.Theory] [MotionTheory]

theorem zero : b.Round t 0 :=
  Drill.close (launch := launch)
    ⟨g, bot_le, fun _ hc => (hc.not_ge bot_le).elim⟩
    (fun _ he hm => (hm.nonempty.ne_empty (he.symm.trans t.pattern.legs_zero)).elim)

theorem drill_tick (i) : b.Drill t launch (t.tick i) := by
  refine ⟨g, (t.tick_lt i).le, fun c hc => ?_⟩
  suffices c = 0 from this.symm ▸ g.zero
  have h := MI.size_lt_size hc
  rw [t.tick_eq, token, MI.size_basis] at h
  exact by_contra fun ne => h.not_ge (MI.size_pos.mpr ne)

theorem tick_cap (a) (l : f.Leaf) : b.Capped (t.tick l.2) (stick a l) 0 l := by
  simpa only [Ticket.tick, Pattern.pin_tick, noteGain, ite_true] using
    (g.drill_tick l.2).one a l (t.pattern.legs_tick _)

theorem pilot (a) (l : f.Leaf) : b.Lacquered (t.tick l.2) l (flare a l) 0 :=
  (g.tick_cap a l).lane (flare_tick b.won _ _) (charge_flare ..)

theorem pilot_price (hp : p ∈ f.bench) (a l) : Price 0 (b.pilot t a l p) :=
  (g.pilot a l).price hp

theorem safe (hp : p ∈ f.bench) (hm : market f τ p) (a) :
    (b.tent t p a τ).Safe :=
  b.safe hm hp a (fun _ => g.pilot_price hp _ _)

theorem lead (hp : p ∈ f.bench) (hm : market f τ p) (he : t.Matches a τ) (i) :
    Price (RoadRates.κ * f.c.ω) ((b.tent t p a τ).tt i -
      ![launch a (τ, i) (p.1, (f.arrow (τ, i)).foot p.2), 0]) := by
  have hp := (g.pilot a (τ, i)).foot (pureD_flare ..) hp (market_portico hm i)
  rw [← g.shoot.plus, t.matches_token he i, ← t.tick_eq]
  exact hp.mono (by unfold RoadRates.κ; linarith only [room_price f])

end Flight

/-! ## Comparison -/

variable [TransferTheory] [FilterTheory] [GenericTheory]
variable [Geo.MeridianTheory] [SW.Theory] [MotionTheory]

namespace Drill
variable (v : b.Drill t launch d)
include v

theorem blueprint (hz : z ∈ f.onBench) (hm : market f τ z.2.2)
    (he : t.pattern.legs d = {i}) (a) :
    Price (0.2 * priceKey f)
      ((b.fuel (stick a (τ, i)) d z).1 -
        if d pinTag = 0 then panel a τ z i • (b.tent t z.2.2 a τ).h i else 0) := by
  split
  next h =>
    have eq : d = t.tick i := by
      simpa only [he, h, Ticket.tick, Pattern.tick] using v.fits.eq.symm
    rw [v.good.fuel_value hz, eq, v.pilot_eq hz, tent, b.stall_h hm, panel, ← smul_sub]
    exact ((price_gleam _ _).smul ((v.pilot a (τ, i)).tint hz)).mono
      (by linarith only [key_pos f])
  next h =>
    rw [sub_zero]
    simpa only [noteGain, ite_eq_right h, show (0.20 : ℝ) = 0.2 by norm_num] using ((v.one a (τ, i) he).iced z hz).count.zero

theorem form (hz : z ∈ f.onBench) (hm : market f τ z.2.2) (a) :
    (b.tent t z.2.2 a τ).Form (panel a τ z) (b.stoveAt z) t.pattern d := by
  have h := v.parade hz
  have hh := key_pos f
  have hk : 0.6 * priceKey f ≤ 0.99 * priceKey f := by linarith
  refine {
    exact_phase := fun _ => ExactPrice.phase _
    head := rfl
    solid := h.solid
    vol := b.vol hz
    cosmo := h.hearth.cosmo hk
    slow := h.hearth.slow hk
    stop := v.good.stop
    warm := h.warm
    has := h.has
    beta := fun _ => price_look_haul_dot (v.stroke_market hz hm)
    soft := fun hc he => ((v.mono hc).empty he z hz).all.weaken
      (show 0.7 * priceKey f ≤ _ by linarith) h.hearth.dusty
    planes := ?_
    single := fun hc he => (v.mono hc).blueprint hz hm he a
    middle := ?_
  }
  · intro c s hc he hn ht y
    have u := v.mono hc
    refine ⟨?_, ?_⟩
    · change SW.Slice (front f _) (b.fuel (haul a τ s) c z).1
      rw [u.good.fuel_value hz]
      exact u.good.slice (haul_ne _ _ ht.proper hn.ne_empty) hz
    · have hy : Brazier.Bake (priceKey f) ((b.tent t z.2.2 a τ).quick s) (-0.01 * priceKey f) y :=
        b.quick_bake hm (u.thin he hn ht a τ z hz) _
      exact ⟨hy.count.zero.mono (show -0.02 * priceKey f ≤ _ by linarith),
        hy.plane.mono (show 0.6 * priceKey f ≤ _ by linarith)⟩
  · intro c s hc he hmid
    have u := (v.mono hc).body_primer he hmid a τ
    refine ⟨_, (u.low v.toOven hz).mono (show -1.5 * priceKey f ≤ _ by linarith), ?_⟩
    have heq := u.test u.hard hz
    rw [u.urge_eq hz, ite_eq_right u.hard, add_zero] at heq
    exact (b.hold hz).pair heq

variable [BoothTheory]

theorem result (hz : z ∈ f.onBench) (hm : market f τ z.2.2) (a) :
    (b.tent t z.2.2 a τ).Result (panel a τ z) (b.stoveAt z) t.pattern d :=
  (v.safe hz hm a).interaction (v.form hz hm a)

theorem round : b.Round t d := by
  refine v.close (fun s he hmid a τ z hz => ?_)
  obtain e | ne := eq_or_ne (b.fuel (haul a τ s) d z) 0
  · rw [e]; exact .nil
  have ha := (b.table hz).mp ((v.good.lineFuel v.wicks _).in_stock b.stage v.good.thru hz ne)
  exact (v.result hz (ha.middle b.won hmid) a).price he hmid.1

end Drill

variable [BoothTheory]

namespace Flight
variable (g : b.Flight t launch)
include g

theorem drill (hd : d ≤ t.degree) : b.Drill t launch d := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    exact ⟨g, hd, fun c hc => (ih c hc (hc.le.trans hd)).round⟩

theorem trail (i) : b.Drill t launch (t.trail i) :=
  g.drill (t.trail_lt i).le

theorem trail_cap (a) (l : f.Leaf) :
    b.Capped (t.trail l.2) (-stick a l) (-1.05 * priceKey f) l :=
  (g.trail _).co a l (t.pattern.legs_tail ..)

end Flight

end Batch

/-! ## Reading the trail

Two unprojected laws. For each signed leaf:

* Pair the trail equation with the pilot, and insert also the
  pilot phase. This reads as a booth amount times a universal echo
  (phased transaction twist).
* Take energy of pilot with trail, again insert the pilot phase.
  The corresponding pressures add up to the full ticket soft source.
-/

namespace Batch
variable (b : Batch f σ)

open scoped Matrix

abbrev back (t : Ticket f) (a : Bool) (l : f.Leaf) :=
  b.Z (-stick a l) (t.trail l.2)

abbrev backJet (t : Ticket f) (a : Bool) (l : f.Leaf) := f.c.jet (b.back t a l)

/-- Include pilot phase in the trail jet. -/
def reel (t : Ticket f) (a : Bool) (l : f.Leaf) (z : Cyl) :=
  gleam f (flare a l) z • b.backJet t a l z

abbrev bow (t : Ticket f) (a : Bool) (l : f.Leaf) :=
  tinted f l (b.pilot t a l)

def meter (t : Ticket f) (a : Bool) (l : f.Leaf) (p : Place) : Jet →ₗ[KC] KC :=
  (duet (b.bow t a l p)).comp (b.linAt p)

def bond (t : Ticket f) (a : Bool) (l : f.Leaf) (p : Place) : KM →ₗ[KC] KC :=
  (-(bronze f)⁻¹) • (duet (EE.raise (f.c.met p)⁻¹ (b.bow t a l p))).comp (stamp f l p)

def platen (a : Bool) (l : f.Leaf) (p : Place) :=
  Matrix.vecMulVec (baton f a l p) (baton f a l p)

def load (t : Ticket f) (a : Bool) (l : f.Leaf) (p : Place) : Jet →ₗ[KC] KM :=
  (f.c.volume p * bronze f ^ 3) •
    ((b.bond t a l p).comp (LinearMap.fst ..)).smulRight (platen a l p)

theorem meter_apply (x) : b.meter t a l p x = EE.pair (b.bow t a l p) (b.linAt p x) := rfl

theorem bond_apply (x) : b.bond t a l p x =
    (-(bronze f)⁻¹) • energy (f.c.met p) (b.bow t a l p) (stamp f l p x) := rfl

theorem load_apply (x) : b.load t a l p x =
    (f.c.volume p * bronze f ^ 3) • (b.bond t a l p x.1 • platen a l p) := rfl

theorem meter_nil (he : b.pilot t a l p = 0) : b.meter t a l p = 0 := by
  refine LinearMap.ext fun _ => ?_
  rw [meter_apply, bow, tinted, he, map_zero, EE.zero_pair]; rfl

theorem bond_nil (he : b.pilot t a l p = 0) : b.bond t a l p = 0 := by
  refine LinearMap.ext fun _ => ?_
  rw [bond_apply, bow, tinted, he, map_zero, energy, EE.raise_zero, EE.zero_pair, smul_zero]; rfl

theorem load_nil (he : b.pilot t a l p = 0) : b.load t a l p = 0 := by
  refine LinearMap.ext fun _ => ?_
  rw [load_apply, b.bond_nil he, LinearMap.zero_apply, zero_smul, smul_zero]; rfl

theorem drums_nib : drums f p a l = bronze f • nib f a l p :=
  (nail_up a).symm

theorem shaft_drums : shaft (f.c.met p) (drums f p a l) = bronze f ^ 2 • platen a l p := by
  rw [shaft, drums_nib, Matrix.mulVec_smul, platen, baton_eq]
  ext i j : 1
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, nib]
  ring

theorem load_shaft (y) : b.load t a l p y =
    f.c.volume p •
      ((-energy (f.c.met p) (b.bow t a l p) (stamp f l p y.1)) •
        shaft (f.c.met p) (drums f p a l)) := by
  rw [load_apply, bond_apply, smul_eq_mul, shaft_drums]
  simp only [smul_smul]
  congr 1
  have h := (bronze_price f).ne_zero
  field_simp

open Classical in
def amount (t : Ticket f) (a : Bool) (τ : f.Txn) (p : Place) :=
  if market f τ p then (b.tent t p a τ).amount else 0

def echo (t : Ticket f) (a : Bool) (τ : f.Txn) (z : Cyl) :=
  (∏ i, panel a τ z i) * divided t.pins (b.g.inkpot a τ z)

def weight (t : Ticket f) (a : Bool) (τ : f.Txn) (p : Place) : KC :=
  2 * f.c.volume p * bronze f ^ 2 * f.c.dSlope ^ 2 * b.amount t a τ p

def crowd (b : Batch f σ) (p : Place) : Finset f.Leaf :=
  (finite_portico b.won p).toFinset

theorem mem_crowd : l ∈ b.crowd p ↔ portico f l p :=
  Set.Finite.mem_toFinset _

theorem heard (hz : z ∈ f.onBench) : (b.stoveAt z).Heard (b.crowd z.2.2) := by
  intro a l hl
  exact b.mem_crowd.mpr (((b.table hz).mp hl).port b.won
    (by rw [(mono_stick a l).one, Finsupp.single_eq_same]; exact orient_ne _))

theorem lonely (hz : z ∈ f.onBench) (hn : ¬ market f τ z.2.2) :
    (b.stoveAt z).Lonely a τ :=
  fun _ _ hx hy hx' hy' ha hb => by_contra fun ne => hn
    (((b.table hz).mp ha).thin_pair ((b.table hz).mp hb) b.won hx hy hx' hy' ne)

theorem neg_beta (hm : market f τ z.2.2) :
    -(b.stoveAt z).beta a τ {i}ᶜ = b.g.inkpot a τ z := by
  rw [Brazier.beta_coatom]
  change -(_ • ∑ j, b.stroke z (τ, j)) = _
  simp only [stroke, ite_eq_left (market_portico hm _), Glass.inkpot]

theorem bow_eq (hm : market f τ p) :
    b.bow t a (τ, i) p = (b.tent t p a τ).h i :=
  by rw [tent, b.stall_h hm]; rfl

theorem amount_market (h : b.amount t a τ p ≠ 0) : market f τ p :=
  by_contra fun hn => h (ite_eq_right hn)

variable {b} {launch : Launch f}
variable [ArcTheory] [ElemTheory] [FourierTheory] [Bare.Theory]
variable [TransferTheory] [FilterTheory] [GenericTheory]
variable [Geo.MeridianTheory] [SW.Theory] [MotionTheory]

namespace Flight
variable (g : b.Flight t launch)
include g

theorem bow_price (hp : p ∈ f.bench) (hl : portico f l p) (a) :
    Price 0 (b.bow t a l p) :=
  (b.helm hp hl).price_stamp (g.pilot_price hp a l)

variable [BoothTheory]

theorem amount_price (hp : p ∈ f.bench) (a τ) : Price 0 (b.amount t a τ p) := by
  unfold amount
  split
  · exact (g.safe hp (by assumption) a).facts.price
  exact .zero

theorem leading (hp : p ∈ f.bench) (hm : market f τ p) (he : t.Matches a τ) :
    Price (RoadRates.κ * f.c.ω) (b.amount t a τ p - principal launch a τ p) := by
  rw [amount, ite_eq_left hm]
  exact (g.safe hp hm a).facts.planar (fun _ => g.shoot.price _ _ _) (g.lead hp hm he)

/-- Read many on the pilot polarization, inserting also the last phase. -/
theorem tip (hz : z ∈ f.onBench) (a τ i) :
    Price (-1.87 * priceKey f)
      (panel a τ z i *
        EE.pair (b.bow t a (τ, i) z.2.2)
          ((b.stoveAt z).many (-stick a (τ, i)) (t.trail i)) +
        b.weight t a τ z.2.2 * b.echo t a τ z) := by
  have v := g.trail i
  have he : t.pattern.legs (σ := Token f.c ⊕ σ) (t.trail i) = {i}ᶜ := t.pattern.legs_tail ..
  rw [stick, ← haul_compl, weight, amount]
  split
  next hm =>
    have hv := (v.result hz hm a).tip he rfl
    change Price _ (_ - f.c.volume z.2.2 * _ * _ * _ * _ * _ *
      divided _ (-(b.stoveAt z).beta a τ {i}ᶜ)) at hv
    rw [b.neg_beta hm, show t.trail (σ := σ) i pinTag = t.pins from t.pattern.pin_tail ..] at hv
    rw [echo, ← Finset.prod_mul_prod_compl {i}, Finset.prod_singleton, b.bow_eq hm]
    have hp : Price 0 (panel a τ z i) := price_gleam ..
    have h := hp.mul hv
    rw [zero_add] at h
    convert! h using 1
    rw [mul_sub, sub_eq_add_neg]
    refine congrArg₂ (· + ·) rfl ?_
    unfold bronze
    ring
  next hn =>
    have h := v.parade hz
    rw [h.has.many_lonely h.warm he (co_proper i) (b.lonely hz hn), EE.pair_zero]
    simp only [mul_zero, zero_mul, add_zero]
    exact Price.zero
/-- Trail law. We read by the linear meter, which is also the
inhomogeneous term in energy transport after lane projection. -/
theorem trail_law (hz : z ∈ f.onBench) (hl : portico f l z.2.2) (a) :
    Price (-1.99 * priceKey f)
      (b.meter t a l z.2.2 (b.reel t a l z) - b.weight t a l.1 z.2.2 * b.echo t a l.1 z) := by
  have hj := b.helm hz hl
  have u := (g.trail _).lac_co a l (t.pattern.legs_tail ..)
  have ht := g.tip hz a l.1 l.2
  have hm := (price_gleam (flare a l) z).mul
    (u.muted g.toOven hz hl (hj.polar_stamp _) (g.bow_price hz hl a))
  have e := hj.pair (u.equation_Z u.hard hz) (b.bow t a l z.2.2) (hj.slice_stamp _)
  rw [u.force_eq g.toBurner hz u.hard, EE.pair_add, EE.pair_add] at e
  rw [reel, map_smul, smul_eq_mul, meter_apply, backJet, back, eq_neg_of_add_eq_zero_left e,
    mul_neg, mul_add, neg_add_rev, add_sub_assoc, ← neg_add']
  exact (hm.neg.mono (by linarith only [key_pos f])).add
    (ht.neg.mono (by linarith only [key_pos f]))

theorem back_price (hz : z ∈ f.onBench) (a l) :
    Price (-1.05 * priceKey f) (b.back t a l z) := by
  rw [back, ← (g.trail _).good.fuel_value hz]
  exact ((g.trail_cap a l).iced z hz).count.zero

theorem pound (hz : z ∈ f.onBench) (a l) :
    (b.stoveAt z).pound t.pattern t.pins a l =
      gleam f (flare a l) z *
        (-energy (f.c.met z.2.2) (b.pilot t a l z.2.2) (b.back t a l z)) := by
  change -energy (f.c.met z.2.2) (b.fuel _ (t.tick l.2) z).1
    (b.fuel _ (t.trail l.2) z).1 = _
  rw [(g.tick _).fuel_value hz, (g.trail _).good.fuel_value hz, g.pilot_eq hz,
    energy, EE.raise_smul, EE.smul_pair, mul_neg]
  rfl

theorem pressing (hz : z ∈ f.onBench) (hl : portico f l z.2.2) (a) :
    Price (-2.99 * priceKey f)
      (f.c.volume z.2.2 •
        ((b.stoveAt z).pound t.pattern t.pins a l • shaft (f.c.met z.2.2) (drums f z.2.2 a l)) -
        b.load t a l z.2.2 (b.reel t a l z)) := by
  rw [reel, map_smul, load_shaft, smul_comm (gleam ..), smul_smul (gleam ..),
    ← smul_sub, ← sub_smul, g.pound hz, ← mul_sub, ← neg_sub']
  have i := (b.hold hz).inv
  have h := price_energy_sub i (g.back_price hz a l) (g.bow_price hz hl a)
    ((g.pilot a l).tint hz) ((g.trail_cap a l).tint hz)
  exact ((b.vol hz).price.smul (((price_gleam _ _).mul h.neg).smul
    (price_shaft i (b.drums_price hl a)))).mono (by linarith only [key_pos f])

/-- Pressure law. Full nonlinear forcing at the soft charge. -/
theorem pressure_law (hz : z ∈ f.onBench) :
    Price (-2.99 * priceKey f)
      (b.urge 0 t.degree z -
        ∑ a, ∑ l ∈ b.crowd z.2.2, b.load t a l z.2.2 (b.reel t a l z)) := by
  have hh := key_pos f
  rw [g.top.urge_eq hz, ite_eq_left rfl, ← Brazier.soft_eq, add_comm, add_sub_assoc]
  have v := g.drill le_rfl
  apply ((v.covered.issue g.top hz).mono (by linarith)).add
  have hn (a l) (hl : l ∈ b.crowd z.2.2) : Tree.sq (f.c.met z.2.2) (drums f z.2.2 a l) = 0 := by
    rw [drums_nib]
    exact null_scale ((b.helm hz (b.mem_crowd.mp hl)).null_nib _) _
  have h := (v.parade hz).pressure t.legs_degree (b.heard hz)
    (fun _ _ hl => b.drums_price (b.mem_crowd.mp hl) _) hn
  rw [t.pins_degree] at h
  have tri {x y z : KM} {r : ℝ} (hx : Price r (x - y)) (hy : Price r (y - z)) : Price r (x - z) :=
    sub_add_sub_cancel x y z ▸ hx.add hy
  refine tri (h.mono (by linarith)) ?_
  simp only [Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Price.sum fun _ _ => Price.sum fun _ hl => g.pressing hz (b.mem_crowd.mp hl) _

end Flight
end Batch
end

/-! ## Landing at the return ticket -/

section
open ZoomCalc
open Road Spool Fees Bare
open scoped Classical Matrix

variable [Request] [Design] [Forecast] [Zoom] {f : Gateway}
variable {ℓ : f.register.Label} {p : Place}

theorem Books.select [FourierTheory]
    {V SV : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
    [Reps V SV] [AddCommGroup SV] [Module ℝ SV] [RepsCart V SV]
    [Module KC V] [IsScalarTower K KC V]
    {u : Cyl → V} {v}
    (h : Books f p ℓ u v) (key : f.road.Keyed) (ht : f.road.Tickets ℓ) :
    Local f p u ∧ listen f ℓ p u = v := by
  induction h with
  | zero => exact ⟨.const _, (listen f ℓ p).map_zero⟩
  | add _ _ ih jh => exact ⟨ih.1.add jh.1,
      ((listen f ℓ p).map_add _ _).trans (congrArg₂ (· + ·) ih.2 jh.2)⟩
  | cong _ e ih => exact ⟨ih.1.congr (fun _ _ => e _ rfl), (listen_congr e _).symm.trans ih.2⟩
  | @one i hi x =>
    let k := f.road.pairFreq i
    let y := gleam f i (origin p) • x
    have hw : Lifts (waveZ k) :=
      ((LiftsOn.const _).mul ((LiftsOn.const _).pairZ LiftsOn.id)).phase
    have e : f.road.wheel (fun z => gleam f i z • x) p = fun s => waveZ k s • y :=
      funext (key.stage_spin i (fun _ => x) (origin p))
    constructor
    · rw [Local, e]
      exact hw.linear (((LinearMap.id : KC →ₗ[KC] KC).smulRight y).restrictScalars K)
    change f.road.band ℓ (fun z => gleam f i z • x) p = _
    rw [band_sound, sound, e, chime_single key ht i y (fun _ => hi)]
    split
    · subst i
      simp [tuning, y, gleam, smul_smul, ← KC.phase_add]
    · simp

namespace Ticket
variable (t : Ticket f)

def gap (a : Bool) (l : f.Leaf) := t.label - flare a l

theorem soft : charge t.label = 0 := charge_of_D _ t.D_label

theorem gap_charge (a l) : charge (t.gap a l) = -stick a l := by
  rw [gap, map_sub, t.soft, zero_sub, charge_flare]

theorem eq_gap (a l) : flare a l + ℓ = t.label ↔ ℓ = t.gap a l :=
  eq_sub_iff_add_eq'.symm

theorem allowed : f.road.Tickets t.label := by
  cases t with
  | det j =>
    refine allowed_primary _ _ (show 1 ≤ f.c.wall by unfold Chance.wall; eprice [])
  | emit i n =>
    apply allowed_note
    rw [Int.natAbs_natCast]
    exact (Nat.succ_le_of_lt n.isLt).trans
      (show f.c.banner ≤ f.c.wall by unfold Chance.banner Chance.wall; eprice [])

end Ticket

variable {a : Bool} {l : f.Leaf} {τ : f.Txn} {t : Ticket f}

theorem can_add (g : Venue f) (hp : p ∈ f.bench)
    (h : f.road.Plays (limit f) p (flare a l))
    (k : ℓ ∈ roster f (-stick a l) p) :
    f.road.Plays f.c.wall p (flare a l + ℓ) := by
  obtain ⟨he, hl, ht⟩ := of_roster g hp k
  have hs : limit f + limit f ≤ f.c.wall := by unfold limit; omega
  have braid := (g.room p hp).braid
  have ha := (h.add hl braid hs).mono braid le_rfl hs
  have z : (flare a l + ℓ).D = 0 := by
    rw [Register.Label.D_add, (mono_minus a l).single ht he, Finsupp.single_neg]
    exact add_neg_cancel _
  rwa [Payee.see_eq _ (Register.Label.clear_of_D z)] at ha

namespace Batch
variable {σ : Type} [Finite σ] (b : Batch f σ)

def runner (t : Ticket f) (a : Bool) (l : f.Leaf) : Place → KM :=
  if f.road.Tickets (t.gap a l) then b.lane (t.trail l.2) (t.gap a l) else 0

abbrev returnJet (t : Ticket f) (a : Bool) (l : f.Leaf) : Place → Jet :=
  f.c.pack (f.road.momentum (t.gap a l)) (b.runner t a l)

def note (t : Ticket f) : Bid f where
  amount := b.amount t
  B a l p := b.bond t a l p (b.runner t a l p)

theorem note_ne (h : (b.note t).B a l p ≠ 0) :
    b.pilot t a l p ≠ 0 ∧ b.returnJet t a l p ≠ 0 := by
  change b.bond t a l p (b.returnJet t a l p).1 ≠ 0 at h
  exact ⟨fun e => h (by rw [b.bond_nil e]; rfl), fun e => h (by rw [e]; exact map_zero _)⟩

variable {b} {launch : Launch f}

namespace Flight
variable (g : b.Flight t launch)
include g

theorem pins : f.c.m.v 241.31 + t.pins ≤ f.c.wall := by
  have e := split_cost (d := t.degree (σ := σ)) (j := t.pins)
    (by rw [t.pins_degree]; simp)
  have hi : 1 ≤ inkCost f := by unfold inkCost; eprice []
  have hp : t.pins ≤ limit f :=
    (Nat.le_mul_of_pos_right t.pins hi).trans
      ((Nat.le_add_right _ _).trans (e.le.trans g.top.thru))
  have hk : f.c.m.v 241.31 ≤ limit f := (show _ ≤ inkCost f by unfold inkCost; eprice []).trans b.paying
  unfold limit at hp hk
  omega

theorem path_ok (i) : b.OK (t.trail i) := g.top.mono (t.trail_lt i).le

theorem echo_select (flags : Ticket.Flags f) (hp : p ∈ f.bench) (ht : t.here p.2.1)
    (a τ) :
    Books f p t.label (fun z => b.weight t a τ p * b.echo t a τ z)
      (b.weight t a τ p * t.xi b.g.psi a τ p) := by
  by_cases hm : market f τ p
  · exact (g.shield.return_xi t flags b.won g.pins hp hm ht a).smul _
  simp only [weight, amount, ite_eq_right hm, mul_zero, zero_mul]
  exact .zero

variable [GenericTheory] [FourierTheory]

theorem pilot_live (hp : p ∈ f.bench) (ne : b.pilot t a l p ≠ 0) :
    f.road.Plays (limit f) p (flare a l) :=
  (((g.tick _).bands g.wicks).plays (flare_tick b.won _ _) hp ne).mono
    (b.stage.room p hp).braid (limit_le _) (g.tick _).thru

theorem pilot_hol (hp : p ∈ f.bench) (a l) : Hol (b.pilot t a l) (hood f p) :=
  ((g.tick _).bands g.wicks).hol p hp _ (flare_tick b.won _ _)

theorem runner_hol (hp : p ∈ f.bench) (a l) : Hol (b.runner t a l) (hood f p) := by
  rw [runner]
  split
  next h => exact ((g.path_ok _).bands g.wicks).hol p hp _ h
  exact .const _

variable [ArcTheory] [ElemTheory]

theorem gap_mem (hp : p ∈ f.bench) (ne : b.returnJet t a l p ≠ 0) :
    t.gap a l ∈ roster f (-stick a l) p := by
  have u := g.path_ok l.2
  rw [returnJet, runner] at ne
  split at ne
  next h =>
    rw [← u.listen_jet g.wicks h hp, t.gap_charge] at ne
    exact (u.lineJet g.wicks _).roster_mem b.stage u.thru h hp ne
  · exact (ne (f.c.pack_zero ..)).elim

theorem support (hp : p ∈ f.bench) (ne : (b.note t).B a l p ≠ 0) :
    portico f l p ∧ Plays f p t.label := by
  obtain ⟨ha, hb⟩ := b.note_ne ne
  have h := g.pilot_live hp ha
  have add := can_add b.stage hp h (g.gap_mem hp hb)
  exact ⟨(mono_stick ..).port (h.mono (b.stage.room p hp).braid le_rfl (limit_le _)) (charge_flare ..),
    ((t.eq_gap ..).mpr rfl) ▸ add⟩

theorem select_reel (hp : p ∈ f.bench) (ne : b.pilot t a l p ≠ 0) :
    Books f p t.label (b.reel t a l) (b.returnJet t a l p) := by
  let x (i : f.register.Label) := f.c.pack (f.road.momentum i) (b.lane (t.trail l.2) i) p
  have e : b.returnJet t a l p = ∑ i ∈ roster f (-stick a l) p,
      if flare a l + i = t.label then x i else 0 := by
    simp_rw [t.eq_gap]
    rw [Finset.sum_ite_eq']
    split
    next h => rw [returnJet, runner, ite_eq_left (of_roster b.stage hp h).2.2]
    next h => exact by_contra fun nz => h (g.gap_mem hp nz)
  rw [e]
  refine (Books.sum fun i hi =>
    Books.one (can_add b.stage hp (g.pilot_live hp ne) hi).toAllowed (x i)).cong ?_
  rintro z rfl
  simp only [gleam_add b.won, mul_smul, ← Finset.smul_sum, reel]
  congr 1
  exact ((g.path_ok _).assemble_jet g.wicks (z := z) hp _).symm

theorem select (hp : p ∈ f.bench)
    {V : Type} [AddCommGroup V] [Module KC V] (L : Jet →ₗ[KC] V)
    (h : b.pilot t a l p = 0 → L = 0) :
    Books f p t.label (fun z => L (b.reel t a l z)) (L (b.returnJet t a l p)) := by
  obtain e | ne := eq_or_ne (b.pilot t a l p) 0
  · rw [h e]
    exact .zero
  exact (g.select_reel hp ne).linear L

theorem stress_eq (hp : p ∈ f.bench) :
    (b.note t).stress p = ∑ a, ∑ l ∈ b.crowd p, (b.note t).B a l p • platen a l p :=
  Finset.sum_congr rfl fun a _ => finsum_eq_sum_of_support_subset _ fun _ ne =>
    b.mem_crowd.mpr (g.support (a := a) hp (fun e => ne (by dsimp only; rw [e, zero_smul]))).1

theorem select_load (hp : p ∈ f.bench) :
    Books f p t.label (fun z => ∑ a, ∑ l ∈ b.crowd p, b.load t a l p (b.reel t a l z))
      ((f.c.volume p * bronze f ^ 3) • (b.note t).stress p) := by
  rw [g.stress_eq hp]
  simp only [Finset.smul_sum]
  exact Books.sum fun _ _ => Books.sum fun _ _ => g.select hp _ b.load_nil

/-! ## Energy transport -/

omit [GenericTheory] in
theorem pilot_slice (hp : p ∈ f.bench) (a l) :
    SW.Slice (front f p) (b.pilot t a l p) :=
  listen_slice (fun _ e => by
    subst p; rw [charge_flare]; exact (g.tick _).slice (mono_stick ..).hard hp)

omit [GenericTheory] in
theorem runner_slice (hp : p ∈ f.bench) (a l) :
    SW.Slice (front f p) (b.runner t a l p) := by
  rw [runner]
  split
  · exact listen_slice (fun _ e => by
      subst p; rw [t.gap_charge]; exact (g.path_ok _).slice (mono_minus ..).hard hp)
  · exact SW.slice_zero _

end Flight

theorem flare_false : flare false l = -flare true l :=
  (Register.Label.neg_beam _ 1).symm

theorem flare_pitch (a) :
    pitch (f.road.momentum (flare a l)) p = bronze f • nib f a l p := by
  rw [← drums_nib, drums]
  change steel (f.road.momentum (flare a l) p) = _
  cases a
  · rw [flare_false, momentum_neg, Pi.neg_apply, map_neg, orient_false, neg_one_smul]
    rfl
  · rw [orient_true, one_smul]; rfl

theorem flare_space (b : Batch f σ) (hl : portico f l p) (a) :
    HolAt (f.road.space (flare a l)) p.2 := by
  have hp : HolAt (f.road.space (flare true l)) p.2 := by
    rw [flare, orient_true, space_beam_one]; exact b.hol_space hl
  cases a
  · rw [flare_false, funext (f.road.space_neg _)]
    exact hp.neg
  · exact hp

variable [ArcTheory]

theorem gap_pitch (b : Batch f σ) (hp : p ∈ f.bench) (hl : portico f l p)
    (ht : Plays f p t.label) (a) :
    pitch (f.road.momentum (t.gap a l)) p =
      pitch (f.road.momentum t.label) p - bronze f • nib f a l p := by
  rw [← flare_pitch]
  change steel (f.road.momentum (t.gap a l) p) =
    steel (f.road.momentum t.label p) - steel (f.road.momentum (flare a l) p)
  rw [← map_sub, Ticket.gap, sub_eq_add_neg,
    momentum_add _ _ _ (b.stage.spaceAt hp ((b.stage.room p hp).mem.mpr ht)) (by
      rw [funext (f.road.space_neg _)]; exact (b.flare_space hl a).neg),
    momentum_neg, Pi.neg_apply, sub_eq_add_neg]

namespace Flight
variable (g : b.Flight t launch)
include g
variable [ElemTheory] [FourierTheory] [GenericTheory]

theorem hol [Geo.MeridianTheory] (hp : p ∈ f.bench) (a l) :
    Hol ((b.note t).B a l) (hood f p) := by
  by_cases hl : portico f l p
  · have hx := g.stamp hp hl (g.pilot_hol hp a l)
    have hy := g.stamp hp hl (g.runner_hol hp a l)
    have hi : Hol (fun x => (f.c.met x)⁻¹) (hood f p) :=
      (b.rock.met_inv.wide (b.benched.rock hp)).mono (b.benched.shoe _ _ hp)
    exact (Hol.const (-(bronze f)⁻¹)).mul (((hi.mul hx).mul hi).bilinear hy pairK)
  exact (Hol.const 0).congr fun x hx => Eq.symm (by_contra fun ne =>
    hl ((g.portico_hood hx).mp (g.support (b.closed hp hx) ne).1))

variable [Bare.Theory]

theorem pilot_nil (hp : p ∈ f.bench) (a l) :
    tryAt f p (f.c.lin b.Λ (f.road.momentum (flare a l)) (b.pilot t a l) p) = 0 := by
  change tryAt f p (b.linAt p (f.c.pack _ (b.lane _ _) p)) = _
  rw [← (g.tick _).listen_jet g.wicks (flare_tick b.won a l) hp, charge_flare,
    map_listen, map_listen]
  refine listen_nil fun z e => ?_
  subst p
  simpa only [g.tick_force _ _ hp, add_zero] using
    (g.tick l.2).equation_Z (z := z) (mono_stick a l).hard hp

variable [TransferTheory] [FilterTheory] [MotionTheory] [Geo.MeridianTheory] [SW.Theory]

theorem pilot_env (hp : p ∈ f.bench) (hl : portico f l p) (a) :
    Envelope f.c (nail f a l) (rudder f a l p) (priceKey f) p
      (KC.I * bronze f) (f.road.momentum (flare a l)) 0
      0 (b.pilot t a l) (b.bow t a l) :=
  g.envelope hp hl
    ⟨g.pilot_hol hp a l, fun _ hx => g.pilot_price (b.closed hp hx) _ _⟩
    (g.pilot_slice hp a l).1 (fun _ hx =>
      ((g.pilot a l).tint (b.closed hp hx)).mono (by linarith only [key_pos f]))
    ⟨Hol.const 0, fun _ _ => Price.zero⟩
    (Filter.Eventually.of_forall fun _ i => by
      rw [flare_pitch, Pi.smul_apply, smul_eq_mul, mul_assoc]
      simp [pitch])

variable [BoothTheory]

theorem runner_price (hp : p ∈ f.bench) (a l) :
    Price (-1.05 * priceKey f) (b.runner t a l p) ∧
    Price (-1.05 * priceKey f + 0.3 * priceKey f)
      (b.runner t a l p - stamp f l p (b.runner t a l p)) := by
  rw [runner]
  split
  next h =>
    have j := (g.trail_cap a l).lane h (t.gap_charge ..)
    exact ⟨j.price hp, (j.tint hp).mono (by linarith only [key_pos f])⟩
  · simp [Price.zero]

theorem runner_env (hp : p ∈ f.bench) (hl : portico f l p) (ht : Plays f p t.label) (a) :
    Envelope f.c (nail f a l) (rudder f a l p) (priceKey f) p
      (-(KC.I * bronze f)) (f.road.momentum (t.gap a l)) (f.road.momentum t.label)
      (-1.05 * priceKey f) (b.runner t a l) (tinted f l (b.runner t a l)) := by
  refine g.envelope hp hl
    ⟨g.runner_hol hp a l, fun _ hx => (g.runner_price (b.closed hp hx) _ _).1⟩
    (g.runner_slice hp a l).1 (fun _ hx => (g.runner_price (b.closed hp hx) a l).2)
    (b.soft_pass hp ht t.soft) ?_
  have hn : NearZ p (hood f p) := Stage.hood_near
  refine Filter.mem_of_superset hn (fun x hx i => ?_)
  rw [b.gap_pitch (b.closed hp hx) (g.portico_move hx hl) (b.stable hp hx ht)]
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, neg_mul, mul_assoc, sub_eq_add_neg]

theorem bound (hp : p ∈ f.bench) (a l) :
    Price (-0.1 * priceKey f) ((b.note t).B a l p) := by
  obtain e | ne := eq_or_ne ((b.note t).B a l p) 0
  · rw [e]; exact Price.zero
  have hl := (g.support hp ne).1
  have j := b.helm hp hl
  exact ((bronze_price f).inv.price.neg.smul
    (price_energy j.inv (g.bow_price hp hl a)
      (j.price_stamp (g.runner_price hp a l).1))).mono (by linarith only [key_pos f])

theorem return_law (hp : p ∈ f.bench) :
    Price (-2.99 * priceKey f)
      (f.road.band t.label (b.S t.degree) p -
        (f.c.volume p * bronze f ^ 3) • (b.note t).stress p) := by
  obtain ⟨hv, e⟩ := (g.select_load hp).select b.won.keyed t.allowed
  rw [← e, g.top.urge_soft t.allowed hp t.soft]
  change Price _ (listen f t.label p (b.urge 0 t.degree) - _)
  rw [← map_sub]
  have hu : Local f p (b.urge 0 t.degree) := by
    rw [b.urge_soft]
    exact (g.top.lineS 0).meter.localAt hp
  apply (hu.sub hv).price
  rintro z rfl
  exact g.pressure_law hp

variable (flags : Ticket.Flags f)
include flags

theorem powered (hp : p ∈ f.bench) (ht : t.here p.2.1) (hl : portico f l p) (a) :
    Price (-1.99 * priceKey f)
      (b.meter t a l p (b.returnJet t a l p) -
        b.weight t a l.1 p * t.xi b.g.psi a l.1 p) := by
  have x := g.select hp (b.meter t a l p) b.meter_nil
  obtain ⟨hv, e⟩ := (x.sub (g.echo_select flags hp ht a l.1)).select b.won.keyed t.allowed
  rw [← e]
  apply hv.price
  rintro z rfl
  exact g.trail_law hp hl a

theorem stress (hp : p ∈ f.bench) (ht : t.here p.2.1) (hl : portico f l p)
    (hv : Plays f p t.label) (a) :
    Price (0.01 * priceKey f)
      (transport f.c (nail f a l) (f.road.momentum t.label) ((b.note t).B a l) p -
        KC.I * f.c.dSlope ^ 2 * b.amount t a l.1 p * t.xi b.g.psi a l.1 p) := by
  rw [mul_assoc KC.I, mul_assoc KC.I]
  refine (b.breeze hp hl a).stress _
    (g.pilot_env hp hl a) (g.runner_env hp hl hv a)
    ((b.hold hp).pair (g.pilot_nil hp a l) _ ((b.helm hp hl).slice_stamp _)) ?_
  rw [← mul_assoc ((2 * _) * _), ← mul_assoc ((2 * _) * _)]
  exact g.powered flags hp ht hl a

/-- A law at every ticket reached by this valuation. -/
theorem law : (b.note t).Law b.g t launch (f.road.band t.label (b.S t.degree)) where
  price hp := g.amount_price hp
  nil _ := b.amount_market
  leading hp hm _ := g.leading hp hm
  hol hp := g.hol hp
  bound hp := g.bound hp
  support hp := g.support hp
  div hp ht hl hv a := ⟨_, b.blow_price hp hl a,
    by rw [transport_eq]; exact g.stress flags hp ht hl hv a⟩
  return_law hp _ := g.return_law hp

end Flight
end Batch
end

/-! ## Provider

Taking care of the width and side flags to apply both estimates.
-/

section
open ZoomCalc
open Spool

variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway}

theorem flags (h : f.Won) (r : f.c.Room) : Ticket.Flags f where
  crew p j hj := by
    rw [f.crew_apply, ite_eq_left ((f.crew_ne p j).mp (Finsupp.mem_support_iff.mp hj))]
  aimed hm hs :=
    (h.good.port_side _).symm.trans ((h.good.halo_half r
      ((h.exchange hm.1).radial.mono r.halo_beam.le)).mp hs)

theorem race_le {p : Place} (r : f.c.Room) (hp : p ∈ f.bench) (i) :
    f.road.race .regular p f.c.ω i ≤ breezeCost f := by
  unfold Road.race breezeCost
  have hy := f.c.y.pos
  have hn := r.normal_le f.road.center .regular p.2.1
  have hc : Price (2 * 0) f.road.center := (Price.mon _).mono (by eprice [hy])
  have ht : 0 ≤ f.c.turnPrice f.road.center p.2.1 :=
    (f.c.le_turn_iff 0).mpr ⟨by eprice [hy], .inr (hc.sub (hp.1.price.mono (by eprice [hy])))⟩
  fin_cases i
  · change f.c.η + _ ≤ _
    eprice [hy]
  · exact mul_nonneg (by norm_num) (room_price f).1.le
  · exact hn.trans (by eprice [hy, r.2])
  · exact (sub_le_self f.c.loWidth ht).trans (by eprice [hy, r.2])

variable [ED.Theory]

namespace Batch
variable {σ : Type} [Finite σ] {b : Batch f σ}

theorem Lit.oven (h : b.Lit) : b.Oven := by
  have v := b.usable.valid
  have room : f.c.Room := v.room
  have time : Price (-f.c.ω) (f.c.b.pocketUnit * f.c.b.red) :=
    (v.unit_price.mul v.red_exact.price).mono (by eprice [f.c.y.pos])
  refine
    { toLit := h
      room := room
      sharp := ED.Theory.sharp b.usable b.ready.prepped.price
      path := ?_ }
  intro p hp x hx i t ht
  let k := mon (f.road.race .regular p f.c.ω i)
  have high : t / k ∈ delta := mem_delta.mpr
    ((ht.div (ExactPrice.mon _).low).mono (sub_nonneg.mpr (race_le room hp i)))
  have along := Road.hood_race (r := f.road) time hx i high
  rwa [smul_smul, div_mul_cancel₀ _ (mon_pos _).ne'] at along

end Batch

theorem badge
    [ArcTheory] [ElemTheory] [FourierTheory] [GenericTheory]
    [TransferTheory] [FilterTheory] [Geo.MeridianTheory]
    [SW.Theory] [Bare.Theory] [Bare.MotionTheory] [BoothTheory] :
    Badge where
  findings := Batch.release
    (fun _ h hs _ hd => (h.oven.sanitize hs hd).secure)
    (fun b h _ hf _ ht => ⟨_, Batch.Flight.law
      ⟨h.oven, hf, ht⟩ (flags b.won h.oven.room)⟩)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Stress.badge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Stress
