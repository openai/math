module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Admiralty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bridgehead
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.ReefAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRelief
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Cmd.Tender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Shore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Flare.Knot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Sails
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoWarrant

/-!
# Cruising with crossing pens in a private disk

* Activation (portfolio, interaction with short chords).
* Licensing: supply the pens for an entire exterior year,
  meeting the geometric conditions and budgets.
* Launching the crossings at private birth; combining with shimmer
  to license even the calibration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Cmd

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped KBnd KArith

/-!
# Activation and portfolio geometry in a private disk

We complete the checks of a crossing-pen portfolio, and of
its interactions with short chords including near the wall.
-/

/-!
## Angular clearance for activation

Uses bearing diagnostics for one wing at a time (no tiling).
-/

section
open Ultra ZoomCalc

open Stave DSL Pen Act
open scoped Matrix

variable [Zoom]

/-- Sharp bearing information on a guarded pen. -/
structure Lookout (h : Hall K) (r : Stave.Gear) (τ : K)
    (g : Sky → K4 → KMat 4 4) (s : Sky → Stave K) : Prop where
  guard : Glass.Guard r τ g s channel
  untiled : r.tiled = false
  skipper : ∃ gap tag, Skipper gap tag r g s
  stamp (v e a) : 0 < ((s v).wing e).chart.light a →
    let x := ((s v).wing e).chart.pos a
    ∃ b ε, Bearing.Stamp h x (g v x) (tangentV ((s v).wing e) a) b ε

namespace Lookout

/-- Fixed numerical signal-to-momentum margins at a lit ray. -/
structure OpenRay (p v : K4) : Prop where
  signal : 1e-6 < |p ⬝ᵥ v|
  size : p ⬝ᵥ p ≤ 1e6

theorem OpenRay.strict {p v} (h : OpenRay p v) :
    100 * 1e-12 ^ 2 * (p ⬝ᵥ p) < (p ⬝ᵥ v)^2 := by
  rw [← sq_abs (p ⬝ᵥ v)]
  karith [h.size, h.signal, h.signal*h.signal]

theorem OpenRay.exact {p v} (h : OpenRay p v) (hv : Price 0 v) : ExactPrice 0 p := by
  constructor
  · exact Relay.Flare.KnotEstimate.cheap (h.size.trans (by norm_num))
  intro hi
  have hp : High 0 (p ⬝ᵥ v) := by zprice [hi, hv]
  have lo : Low 0 |p ⬝ᵥ v| := by zprice +sign [h.signal]
  exact lo hp.abs

section Knot
open KnotFrame
variable {h : Hall K} {x : K4} {b ε : K} {k : KnotFrame}
variable (m : Bearing.Stamp h x k.m k.plus b ε)
include m

lemma test (d : k.d = dt) {w : ℝ} (hw : 0 ≤ w) : k.Test w where
  price := by
    rw [d]
    exact Relay.Flare.KnotEstimate.dt_price.mono (neg_nonpos.mpr hw)
  low := by
    rw [amp, d, dt, single_dotProduct, one_mul]
    apply Low.mono _ hw
    zprice +sign [m.time.1]

lemma knot (d : k.d = dt) (l : k.Laws) :
    OpenRay (k.send 0) k.plus := by
  constructor
  · rw [← neg_neg (_ ⬝ᵥ _)]
    change _ < |-k.amp _|
    rw [l.amp_send, rho, amp, d, dt, single_dotProduct]
    kbnd [m.time]
  let Q := k.m *ᵥ k.plus
  have q : |Q 0| ≤ 1 := by
    have i := abs_le.mp m.yaw.forward
    have lo : 1.5 ≤ K.sqrt 3 := by kbnd []
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_left _ (show 0 < K.sqrt 3 by karith [lo])
      karith [i.1, m.yaw.small, lo]
    · apply le_of_mul_le_mul_left _ (show 0 < K.sqrt 3 by karith [lo])
      karith [i.2, m.yaw.small, lo]
  have r : Q ⬝ᵥ Q ∈ Set.Icc 0 109 := by
    rw [Bearing.dot_eq]
    kbnd [q, m.momentum, Bearing.sq_nn Q]
  rw [l.send_zero, d, quad, amp, dt, single_dotProduct, single_dotProduct, sharp]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul]
  rw [show (k.m⁻¹ *ᵥ Pi.single 0 1) 0 = k.m⁻¹ 0 0 by
    simp [Matrix.mulVec]]
  simp only [single_dotProduct, dotProduct_single, Pi.single_eq_same, smul_eq_mul, KnotFrame.flat]
  kbnd [m.clock, m.time, q, r]

end Knot

variable {h r τ g s} (l : Lookout h r τ g s)
variable [ArcTheory] [Glass.Theory] [Stave.Theory]
include l

/-- A single lit wing can be used to check an optical aperture.
The dark wing drops out of the angle test. -/
theorem snow {v e a p} (br : Bright (((s v).wing e).chart.light a))
    (pos : 0 < ((s v).wing e).chart.light a)
    (ray : OpenRay p (tangentV ((s v).wing e) a)) :
    ExactPrice 0 p ∧
      White (Glass.make τ (g v) (s v) (channel v)).χH
        (((s v).wing e).chart.pos a, p) := by
  obtain ⟨_, _, k⟩ := l.skipper
  have law := k.quality.legal v
  have c := (law.wing e).chart
  have m := ray.exact ((k.flies v e).light pos).price
  refine ⟨m, (Relay.Flare.beacon l.guard v).white (i := some e) (m.low.mono k.nonneg) ?_⟩
  rintro (_|d) like hi
  · exact nomatch like.mpr rfl
  let x := ((s v).wing e).chart.pos a
  have eb : Bright (((s v).wing e).chart.pad x) := (c.pad_at pos).symm ▸ br
  have db : Bright (((s v).wing d).chart.pad x) :=
    ⟨1/16, by norm_num, by rw [map_div₀, map_one, map_ofNat]; exact hi⟩
  have sep := law.disjoint (x := x) l.untiled
  have : e = d := by
    cases e <;> cases d
    · rfl
    · exact (sep eb db).elim
    · exact (sep db eb).elim
    · rfl
  subst d
  rw [Glass.speed, Glass.V_pos c pos, dotProduct_neg, neg_sq]
  exact ray.strict.le

theorem launch [KnotFrame.Theory] {v e z a}
    (band : z ∈ r.band (-1) 1) (can : 0 < ((s v).wing e).canvas a) :
    let w := (s v).wing e
    let k := w.poseFrame (g v) dt z a
    Low r.b (k.amp dt) ∧ ExactPrice 0 (k.send 0) ∧
      White (Glass.make τ (g v) (s v) (channel v)).χH (w.hit z a, k.send 0) := by
  intro w k
  obtain ⟨_, _, sk⟩ := l.skipper
  have rich := (sk.quality.rich v).pen e
  have u := rich.aperture.light can
  have br : Bright (w.chart.light a) := ⟨1, zero_lt_one, (map_one _).trans_le u.ge⟩
  have pos := lt_of_lt_of_eq zero_lt_one u.symm
  have col : k.plus = tangentV w a :=
    (funext (rich.posed band br).frame_last).trans ((sk.flies v e).jac z a)
  have hit : w.hit z a = w.chart.pos a := (sk.flies v e).hit z a
  obtain ⟨b, ε, st⟩ := l.stamp v e a pos
  have m : Bearing.Stamp h (w.chart.pos a) k.m k.plus b ε := by
    rw [col, show k.m = g v (w.chart.pos a) from congrArg _ hit]
    exact st
  have t := test m rfl sk.nonneg
  have a : OpenRay (k.send 0) (tangentV w a) := by
    rw [← col]
    exact knot m rfl
      ((KnotFrame.Theory.ready sk.quality e dt).valid (q := (z, v, a)) ⟨⟨band, br⟩, t⟩).toLaws
  rw [hit]
  exact ⟨t.low, l.snow br pos a⟩

open Silo.Warden

theorem clear [LowTheory] {v e x p} (pad : 0.24 ≤ ((s v).wing e).chart.pad x)
    {μ} (small : μ ≤ 1e-3) (hx : h.Cone μ x p) (hp : p ⬝ᵥ p = 1) :
    White (Glass.make τ (g v) (s v) (channel v)).χH
      (Plate.shell (fun z => OpticK.root (g v z.1) z.2) (x, p)) := by
  obtain ⟨_, _, k⟩ := l.skipper
  have c := ((k.quality.legal v).wing e).chart
  obtain ⟨a, ha, e⟩ := pad_point c (lt_of_lt_of_le (by norm_num) pad)
  let q := ktx (-OpticK.root (g v x) p) p
  have u : Hall.spatialPart q = p := by funext j; fin_cases j <;> rfl
  have hn : q ⬝ᵥ (g v x)⁻¹ *ᵥ q = 0 := (k.healthy v x).root_quad p
  subst x
  obtain ⟨_, _, st⟩ := l.stamp v _ a ha
  obtain ⟨sig, t⟩ := st.clear small (by rw [u, hp]) (by rw [u]; exact hx) hn
  rw [c.pad_at ha] at pad
  exact (l.snow ⟨1/8, by norm_num, by rw [map_div₀, map_one, map_ofNat]; exact le_trans (by norm_num) pad⟩
    ha ⟨sig, t.trans (by norm_num)⟩).2

end Lookout

end

/-!
## Harbor operations

Preservation through disk movement at all levels, coverage breakdown.
See ADS `tprivate`.
-/

section
open Ultra ZoomCalc

open Stage D.Geo Silo Silo.Passport Rotate DSL

variable [Request] [Design] [Forecast] [Zoom]

structure Buoy [Widget] (b : Brochure) : Prop where
  lane : b.hall.lane ≠ .main
  fresh : b.toTicket.vintage.Fresh
  margin : b.hall.Margin b.slip.X b.slip.x
  waves : Waves b

section Setup
variable [Block] [Aperture] [Vista] [Bell] [Glide.Early] [AlmanacTables] [Script]
  [Forecast.Ready] [FrontTheory] [Glide.Safe] [Widget] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar

theorem buoy {b : Brochure} {t} (h : Quay b t) (hw : Waves b) :
    Buoy b := by
  refine ⟨?_, ?_, ?_, hw⟩
  · rcases h.ticket with e | e <;> rw [e] <;> exact h.lane
  · rcases h.ticket with e | e
    · rw [e]; exact fresh_now
    · rw [e]; exact fresh_next
  · rcases h.ticket with e | e
    · rw [e]; exact FrontTheory.conditions.margin Calendar.today
    · rw [e]; exact FrontTheory.conditions.margin (Calendar.run (by decide))

end Setup

theorem smallH {v : Vintage} (h : v.Fresh) :
    1000 * v.dial.Hdiam < v.ann.quiet :=
  tiny (scalePrice v.slip.H_price (Price.ofNat 1000)) (pos_low h.regular.quiet)
    ((le_add_of_nonneg_right v.slip.annulusFee_pos.le).trans_lt (fee_lt_W h.seq))
    h.regular.quiet.pos

namespace Buoy
variable [Widget] {b : Brochure} (p : Buoy b)
include p

theorem small : 1000 * b.slip.dial.Hdiam < b.hall.ann.quiet := smallH p.fresh

theorem score {x} (hx : 0 < b.hall.level x) : 20 ≤ diskScore x := by
  refine le_min le_rfl (le_max_of_le_right ?_)
  obtain ⟨h₂, h₄⟩ := p.margin.disk p.lane x hx
  have e : Hall.radius x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    refine Eq.trans (K.sq_sqrt ?_) ?_
    · exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    · simp [dotProduct, Fin.sum_univ_three, Hall.spatialPart, sq]
  have hh : Hall.radius x ^ 2 ≤ 4 ^ 2 :=
    pow_le_pow_left₀ ((by norm_num : (0:K) ≤ 2).trans h₂.le) h₄.le _
  karith [hh, e]

theorem nudge {s : Slip} {w} {x x'} (stop : 0 < b.hall.level x')
    (c : Coast b.hall s w) (u : Swoop w x x')
    {j : ℤ} {t : ℝ} (ht : t ∈ Set.Icc (-10 : ℝ) 10) {shell}
    (r : Reached (Widget.flagsK b.print.hall b.print.year).sound shell j t x) :
    Reached (Widget.flagsK b.print.hall b.print.year).sound shell j t x' := by
  obtain ⟨k, a⟩ := p.waves.split ht r
  have h : b.slip.Sequence := p.fresh.seq
  obtain ⟨le, Y', Y, g', g, d⟩ := c.water u (by
    refine a.upper.trans ?_
    karith [(h.diam_bounds k).2, p.small, b.slip.H_pos])
  apply a.nudge g g' stop.le
  apply Lap.of_le
  have f : 1000 * k.ℓ b.slip.dial < 1 := by
    have q := scalePrice (b.slip.ℓ_price k) (Price.ofNat 1000)
    exact tiny q ExactPrice.one.low (h.fee_pos k) zero_lt_one
  change b.hall.level x' ≤ b.hall.level x - 100 * _ * _
  karith [d, f.le * abs_nonneg (Y'-Y)]

variable [Relay.Loom]

theorem deep {j : ℤ} (hj : 3 ≤ j) {x} (hx : 0 < b.hall.level x) {t : ℝ}
    (ht : t ≤ 10) {v} :
    x ∈ Act.patch (b.through j) t v ∧ x ∈ Act.patch (b.envelope j) t v := by
  have bound (r) (l : r < t) : K.real r ≤ diskScore x := by
    have h := K.real_strictMono.monotone (show r ≤ 20 by karith [ht, l])
    rw [map_ofNat] at h
    exact h.trans (p.score hx)
  constructor <;> intro r l <;>
    simp only [Brochure.through, Brochure.envelope, Ticket.through, Ticket.envelope,
      mergeScore, ite_eq_right (not_lt.mpr hj), ite_eq_right p.lane] <;>
    exact bound r l

omit p in
theorem short {j : ℤ} (hj : j < 3) (x : K4) (v : K) (t : ℝ) :
    (x ∈ Act.patch (b.through j) t v ↔
      Reached (Widget.flagsK b.print.hall b.print.year).sound false j t x) ∧
    (x ∈ Act.patch (b.envelope j) t v ↔
      Reached (Widget.flagsK b.print.hall b.print.year).sound true j t x) := by
  simp only [Act.patch, Brochure.through, Brochure.envelope, Ticket.through, Ticket.envelope,
    mergeScore, ite_eq_left hj]
  exact ⟨.rfl, .rfl⟩

theorem keeps {s w X X'} (c : Coast b.hall s w) (h : 0 < s.dial.Hdiam)
    (u : Swoop w X X') : Keeps b X X' := by
  have hx : 0 < b.hall.level X' := lt_of_lt_of_le (by positivity) (c.level u.lamp_stop)
  intro j t ht v
  rcases lt_or_ge j 3 with a | a
  · rw [(short a X v t).1, (short a X' v t).1, (short a X v t).2, (short a X' v t).2]
    exact ⟨p.nudge hx c u ht, p.nudge hx c u ht⟩
  · exact ⟨fun _ => (p.deep a hx ht.2).1, fun _ => (p.deep a hx ht.2).2⟩

theorem catchment {x} (lo : 0 ≤ b.hall.level x)
    (hi : b.hall.level x ≤ 0.99 * b.slip.dial.Hdiam)
    {t} (ht : t ∈ Set.Icc (-10 : ℝ) 10) {v} : x ∈ Act.patch (b.through 2) t v := by
  apply (short (by decide : (2:ℤ) < 3) x v t).1.mpr
  refine p.waves.acquire (k := .high) (by rintro ⟨⟩) le_rfl ht
    ((mul_nonpos_of_nonpos_of_nonneg (by norm_num) b.slip.L_pos.le).trans lo) hi ?_ false
  apply private_admit p.fresh p.lane
  apply zone_central p.fresh
  change |b.hall.level x| ≤ 2*b.slip.dial.Hdiam
  rw [abs_of_nonneg lo]
  karith [hi, b.slip.H_pos]

end Buoy

structure Signal (b : Brochure) (a : Act.Actor) : Prop where
  coast (v e) : Coast b.hall b.slip (a.wing v e)
  aperture (v e) : (a.wing v e).Aperture a.gear

namespace Buoy
variable {b : Brochure} {a : Act.Actor}

theorem level (s : Signal b a) {v e α} (lit : 0 < (a.wing v e).canvas α) :
    0.2 * b.slip.dial.Hdiam ≤ b.hall.level ((a.wing v e).chart.pos α) :=
  (s.coast v e).level ⟨α, ((s.aperture v e).light lit).symm ▸ zero_lt_one, rfl⟩

variable [Widget] (p : Buoy b)
include p

theorem front : Hall.front b.slip.X 0.006 ≤ 0.2 * b.slip.dial.Hdiam := by
  have hc := ((p.margin.X_exact.pow (c 63)).inv.pow 2).price
  have f : b.slip.Sequence := p.fresh.seq
  have g : Hall.collar b.slip.X < b.slip.dial.Hdiam := by
    refine tiny hc b.slip.H_price.low ((W_lt_x f).trans_le ?_) b.slip.H_pos
    rw [Nat.cast_ofNat]
    have : (1:ℝ) ≤ c 63 := by exact_mod_cast c_pos (q := 63) (by decide)
    karith [this * b.slip.pos.le, b.slip.pos]
  unfold Hall.front
  karith [g, b.slip.H_pos]

theorem display (s : Signal b a) :
    a.Display (fun _ => exhibit b) := by
  intro v e z α lit
  rw [(s.coast v e).hit]
  exact Or.inl ⟨p.front.trans (level s (lt_of_lt_of_le (by norm_num) lit.canvas)),
    fun h => (p.lane h).elim⟩

theorem clean [Relay.Loom] (s : Signal b a)
    (t : ℝ) (ht : t ∈ Set.Icc (-10 : ℝ) 10) {D}
    (apart : ∀ v, ∀ x ∈ D v, x ∉ Act.patch (b.through 2) t v) :
    a.Clean D := by
  intro v e z α lit mem
  rw [(s.coast v e).hit] at mem
  have cp := lt_of_lt_of_le (show 0 < (0.05:K) by norm_num) lit.canvas
  by_contra! low
  apply apart _ _ mem
  have g := (s.coast v e).danger (by karith [lit.shine]) cp (by karith [low])
  apply p.catchment ((by karith [b.slip.H_pos] : 0 ≤ 0.2 * b.slip.dial.Hdiam).trans (level s cp)) _ ht
  karith [g, b.slip.H_pos]

end Buoy

omit [Request] [Design] [Forecast] in
theorem dry {I : Type} [Fintype I] (p : Pass.Cover.Problem I)
    (h : 0 < p.b) (hempty : ∀ z, z ∉ p.demand) : p.Coverage where
  cover := by
    refine ⟨fun _ _ => 0, {
      uniform := fun _ => UniformZ.const _
      per := fun _ _ _ _ _ _ _ => rfl
      range := fun _ _ => ⟨le_rfl, zero_le_one⟩
      sum := fun z hz => (hempty z hz).elim
      support := fun _ _ hz => (hz rfl).elim
    }⟩
  split := by
    intro S r r' q hb hr hf
    have hs z : S z = 0 := by
      by_contra h
      exact hempty z (hf.support z h)
    refine ⟨fun _ => S, fun i => ⟨hf.symm, hf.uniform.mono' hr.le, ?_, hf.per,
      fun z h => (h (hs z)).elim⟩, ?_, ?_⟩
    · simp only [funext hs]
      exact Price.zero
    · simp [show S = 0 from funext hs]
    · intro i z _ k hk
      apply hk.mono
      karith [h, hb]

theorem affords {s : Slip} (h : s.Sequence) :
    2 * s.annulusFee + s.dialPrices.W ≤ s.x := by
  have d : (2:ℝ) ≤ Slip.dialMargin := le_trans (by norm_num) Slip.dialMargin_large
  karith [fee_lt_W h, h.W_delta, h.delta_lt_x, d * h.W_pos.le]

namespace Buoy
open Silo.Warden

def mask (y : Brochure) (x : K4) : K :=
  K.smoothTransition ((y.hall.level x - 0.5*y.slip.dial.Hdiam) / (y.slip.dial.Hdiam / 4))

variable {y : Brochure}

theorem high {x} (h : mask y x ≠ 0) : 0.5*y.slip.dial.Hdiam < y.hall.level x :=
  lt_of_not_ge fun g => h (K.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr g) (by karith [y.slip.H_pos])))

variable [Widget] (p : Buoy y)
include p

theorem edge {θ : ℝ} (ht : 0 ≤ θ) {x}
    (g : y.hall.Scan y.slip.X (K.real θ) x) : 0 < y.hall.level x := by
  refine lt_of_lt_of_le ?_ g.1
  unfold Hall.front Hall.collar
  have h : 0 ≤ K.real θ := map_zero K.real ▸ K.real_strictMono.monotone ht
  have hx := p.margin.X_pos
  positivity

theorem plateau [Relay.Loom] {θ : ℝ} (ht : 0 ≤ θ) {x}
    (g : y.hall.Scan y.slip.X (K.real θ) x)
    {t} (h : t ∈ Set.Icc (-10 : ℝ) 10) {v} (hx : x ∉ Act.patch (y.through 2) t v) :
    mask y x = 1 := by
  have a : 0.99 * y.slip.dial.Hdiam < y.hall.level x :=
    lt_of_not_ge fun low => hx (p.catchment (p.edge ht g).le low h)
  exact K.smoothTransition.one_of_one_le ((one_le_div (by karith [y.slip.H_pos])).mpr
    (by karith [a, y.slip.H_pos]))

theorem width [RepairTheory] : UniformZ y.slip.year.B0 (mask y) := by
  have r : y.hall.ann.Regular y.slip.annulusFee := p.fresh.regular
  have u := r.a_one (p.fresh.orient.trans (ite_eq_right p.lane))
  have s : y.slip.Sequence := p.fresh.seq
  refine (RepairTheory.ramp r ?_ ?_ s.W_pos.le ?_).mono' ?_
  · rw [u, abs_of_pos (by karith [y.slip.H_pos])]
    karith [p.small, r.quiet_small, r.near_small, y.slip.H_pos]
  · rw [u, abs_of_pos (by karith [y.slip.H_pos])]
    karith [p.small, r.quiet_small, r.near_small, y.slip.H_pos]
  · rw [inv_div, div_eq_mul_inv]
    simpa only [zero_add] using (Price.ofNat 4).mul y.slip.H_price.inv.price
  · refine (affords s).trans (le_mul_of_one_le_right y.slip.pos.le ?_)
    exact_mod_cast c_pos (q := 100) (by decide)

end Buoy

variable [Block] [Widget] [Relay.Press] [Engine] [Relay.Head] [Pen.Press]

structure Steer (y : Brochure) (q : Survey) (t : Toll) (a : Year.Cell) : Prop where
  lookout : Lookout y.hall (actor y q t a).gear (y.slip.leaflet.tau a)
    (fun v => y.nom (v 2)) (fun v => y.stave q a (v 2))
  band : y.band q a = fun _ _ => 1e-12
  coast (v e) : Coast y.hall y.slip ((y.stave q a v).wing e)

structure Sweep (y : Brochure) (q : Survey) (t : Toll) : Prop where
  cells : outer (all y q) = Net.cells
  steer {a} : a ∈ Net.cells → Steer y q t a

variable {y : Brochure} {a : Year.Cell} {q : Survey} {t : Toll}

theorem Steer.signal (w : Steer y q t a) : Signal y (actor y q t a) where
  coast := w.coast
  aperture v e := ((w.lookout.guard.quality.legal (fun _ => v)).wing e).aperture

open Pen

theorem Steer.glass (w : Steer y q t a) (v : K) :
    (actor y q t a).glass v =
      Glass.make (y.slip.leaflet.tau a) (y.nom v) (y.stave q a v) (fun _ => 1e-12) :=
  congrArg (Glass.make (y.slip.leaflet.tau a) (y.nom v) (y.stave q a v)) (congrFun w.band v)

variable [Ridge] [Glide.Loop] [Net]

structure Mission (y : Brochure) (f : Flotilla) : Prop
    extends Sweep y .full (.base y.slip.year) where
  sails : f.Sails
  fee : 1e200 * f.w ≤ y.slip.year.B0
  nom (v) : f.g v = y.nom (v 2)
  pool {x} : 0 < y.hall.level x → f.Pool x
  hits {a : Year.Cell} : a ∈ Net.cells → ∀ {v x}, f.Hits a false v x →
    0.5 * y.slip.dial.Hdiam ≤ y.hall.level x →
    let w := (y.stave .full a (v 2)).wing false
    ∃ α, w.chart.pos α = x ∧ w.shine α.1 = 1 ∧ w.canvas α = 1

namespace Buoy

variable [Relay.Loom] {y : Brochure} (p : Buoy y) {f : Flotilla} (m : Mission y f)

include p m in
theorem thru {a v x} (ha : a ∈ Net.cells) (ne : mask y x ≠ 0)
    (hit : f.Hits a false v x) {h : ℝ} (low : h ≤ 10) :
    (actor y .full (.base y.slip.year) a).Through
      (Act.patch (y.through 3) h) (v 2) false x := by
  obtain ⟨α, r, s, c⟩ := m.hits ha hit (high ne).le
  exact ⟨α, r, le_trans (by norm_num) s.ge, le_trans (by norm_num) c.ge, fun _ lit =>
    (p.deep le_rfl (lt_of_lt_of_le (by karith [y.slip.H_pos])
      (level (m.steer ha).signal (lt_of_lt_of_le (by norm_num) lit))) low).1⟩

variable [Aperture] [Vista] [Bell] [Glide.Early] [AlmanacTables] [Script]
  [Desk] [Desk.Compact] [Scenario] {z : Brochure}

include p m in
theorem openDoor [Commission] [Warden.RepairTheory]
    (hz : Port y z) (π) (j : Year.Rank) (hj : 3 ≤ j.val)
    (h H r P θ φ : ℝ) (_ : 0.07 < h) (hi : h < H) (hh : H < 0.95)
    (lo : 0.06 < r) (mid : r < P) (mp : P < h)
    (st : 0.03 < θ) (gt : θ < φ) (_ : φ < 0.95) :
    ((troupe y z π).door j h H r P θ φ).Coverage := by
  have lim : P ∈ Set.Icc (-10 : ℝ) 10 := ⟨by karith [lo, mid], by karith [mp, hi, hh]⟩
  rcases hj.lt_or_eq with big | third
  · apply dry _ y.slip.year.B0_pos
    rintro ⟨v, x⟩ ⟨⟨scan, _⟩, fail⟩
    exact fail (p.deep (by omega) (p.edge (by karith [st]) scan) lim.2).1
  have : j = 3 := Fin.ext third.symm
  subst j
  have ha i : Net.cell i ∈ Net.cells := Net.mem_cells.mpr ⟨i, rfl⟩
  have each i : Net.cell i ∈ outer (all y .full) := m.cells.symm ▸ ha i
  let bid (i : Net.Pen) : (troupe y z π).Wings 3 :=
    (⟨_, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (each i)).1, Net.rank (ha i)⟩⟩, false)
  apply Commission.coverage (f := f) (χ := mask y) (bid := bid)
  exact {
    toSails := m.sails
    fee := m.fee
    nom v x := congrFun (m.nom v) x
    periodic := fun _ _ _ _ e _ => hz.jump e (Set.mem_univ _)
    range _ := ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩
    uniform := p.width
    invariant := by
      intro v v' t w _ x
      dsimp only [mask]
      rw [Iso.pos_az_eq, p.margin.level_time, p.margin.level_rot]
    pool ne := m.pool (by karith [high ne, y.slip.H_pos])
    plateau _ d := p.plateau (by karith [st]) d.1.1 lim d.2
    level nw := Or.inr (p.plateau (by karith [st, gt]) (by_contradiction (nw <| .inr ·))
      ⟨by karith [lo], mid.le.trans lim.2⟩ (nw <| .inl ·))
    thru := fun {i} _ _ ne hit => p.thru m (ha i) ne hit (by karith [hi, hh])
  }

variable [Forecast.Ready] [FrontTheory] [Glide.Safe] [Commission] [Warden.RepairTheory]
  [ArcTheory] [Glass.Theory] [Stave.Theory] [KnotFrame.Theory] [Warden.LowTheory]

include m in
theorem season (k : Sweep z .lite (.base y.slip.year)) (hz : Port y z) (π) :
    Season y z π := by
  have b := buoy hz.here hz.waves
  refine ⟨b.keeps, ?_, ?_, b.openDoor m hz π⟩
  · intro a ha
    rw [m.cells] at ha
    have w := m.steer ha
    refine ⟨b.display w.signal, ?_, ?_, ?_⟩
    · rw [Net.rank ha]
      exact b.clean w.signal 0.96 ⟨by karith, by karith⟩ fun _ _ h => h.2
    · change (actor y .full (.base y.slip.year) a).Focused y.nom
      intro v e z α lit
      rw [w.glass v]
      exact w.lookout.launch (v := fun _ => v) (e := e) lit.band
        (lt_of_lt_of_le (by norm_num) lit.canvas)
    · intro v x test
      constructor
      · intro e pad
        change Act.White ((actor y .full (.base y.slip.year) a).glass v).χH _
        rw [w.glass v]
        refine w.lookout.clear (v := fun _ => v) (e := e) pad ?_ test.cone test.unit
        change y.hall.aperture + (2 - K.real 0.03) / y.slip.X ≤ _
        have u := (b.margin.X_exact.inv.price.high
          (show 0 < - -y.slip.x by simpa using y.slip.pos)).abs_lt
          (ExactPrice.real (show (1 : ℝ) / 10000 ≠ 0 by norm_num)).low
        rw [map_div₀, map_one, map_ofNat, abs_of_pos (by karith : (0:K) < 1/10000)] at u
        rw [Act.map_ofScientific, Hall.aperture, div_eq_mul_inv]
        karith [b.margin.eta_tiny, abs_lt.mp u]
      · exact fun h => nomatch w.lookout.untiled.symm.trans h
  · intro a ha
    rw [k.cells] at ha
    rw [Net.rank ha]
    exact (buoy hz.there hz.ahead).clean (k.steer ha).signal 0.99 ⟨by karith, by karith⟩
      fun _ _ h => h.2

end Buoy
end

/-! ## Disk portfolios from crossing pens -/

section
open Ultra ZoomCalc

open DSL Rotate Silo Silo.Passport

variable [Request] [Design] [Forecast] [Zoom] [Block] [D.Geo.Widget] [Engine]
  [Relay.Press] [Relay.Head] [Net]

section

abbrev rigging (b : Brochure) (t : Toll) (q : Survey) (a : Year.Cell) :=
  (folio b q).gear t a

abbrev bed (b : Brochure) (v : Sky) := b.nom (v 2)
abbrev pen (b : Brochure) (q : Survey) (a : Year.Cell) (v : Sky) := b.stave q a (v 2)

structure Rail (b : Brochure) (t : Toll) (q : Survey) (a : Year.Cell) : Prop where
  band : b.band q a = fun _ _ => 1e-12
  arm : Armed (rigging b t q a) (bed b) (pen b q a)
  compact : ∀ e v, Breeze.Spin.CompactT ((pen b q a v).wing e).chart
  flies (v e) : Flies Net.gap (tag b.slip.odd a) (bed b v) ((pen b q a v).wing e)
  stamp (v e α) : 0 < ((pen b q a v).wing e).chart.light α →
    let x := ((pen b q a v).wing e).chart.pos α
    ∃ u ε, Bearing.Stamp b.hall x (bed b v x) (tangentV ((pen b q a v).wing e) α) u ε
  coast (v e) : Coast b.hall b.slip ((b.stave q a v).wing e)
  facing {v v' u z} :
    IntK (u / (2*K.pi)) → IntK (b.hall.mz * z / (2*K.pi)) →
    NomMatch (Iso.az u z) Set.univ (b.nom v) (b.nom v') →
    Facing (b.slip.year.pen a 20000) (b.slip.leaflet.ratio a)
      Set.univ (Iso.az u z) false true
      (b.stave q a v) (b.stave q a v') (b.band q a v) (b.band q a v')
  render {v} {r : Hy (Relay.Ledger ℝ)} :
    Models (b.nom v) r.nom →
    (b.stave q a v).Renders (staveRaw b.print r q a) ∧
    Models (b.band q a v) (bandRaw b.print r q a)

structure Tour (b : Brochure) (t : Toll) : Prop where
  balance : Balanced t
  fresh : b.vintage.Fresh
  lane : b.hall.lane ≠ .main
  width : UniformZ t.charge (Function.uncurry b.nom)
  health (v x) : Healthy (b.nom v x)
  far (v x) : 6 ≤ Hall.radius x → b.nom v x = keta 4
  cells (q) : outer (all b q) = Net.cells
  rail (q a) : a ∈ Net.cells → Rail b t q a

end

namespace Tour

variable {b : Brochure} {t : Toll} (h : Tour b t)
include h

lemma leaf : b.slip.leaflet.Good b.slip.year := h.fresh.leaflet

variable {a : Year.Cell} {q : Survey} (ha : a ∈ Net.cells)

include ha in
lemma mast (short) : (file b q short).mast a = post := by
  have d : sector b.hall.lane a = .disk := sector_disk.mpr ⟨by rw [Net.rank ha]; exact le_rfl, h.lane⟩
  funext v
  unfold file sky Passport.mast masts mastOf
  dsimp only
  rw [d]; rfl

include ha in
lemma band (short) : (file b q short).band a = channel := by
  change Passport.band (b.band q a) = _
  rw [(h.rail q a ha).band]; rfl

variable [ArcTheory]

theorem sweep [Pen.Press] : Sweep b q t where
  cells := h.cells q
  steer {a} ha := by
    have u := h.rail q a ha
    have w : UniformZ t.charge (Function.uncurry (bed b)) := by
      have f := h.width
      let read := fun p : Sky × K4 => (p.1 2, p.2)
      exact ⟨f.lifts.comp (.pair (.apply (.fst .id) 2) (.snd .id)) (Set.mapsTo_univ ..),
        fun x => (f.hol (read x)).comp (.pair (.apply (.fst .id) 2) (.snd .id)) (fun _ hy =>
          mem_disc.mpr (.pair ((mem_disc.mp hy).fst.apply 2) (mem_disc.mp hy).snd))⟩
    have k := u.arm.equipped (t := t) rfl rfl (fun v => h.health _) w
    exact ⟨⟨⟨k.quality, h.leaf.knob_pos .., h.leaf.knob .., k.good⟩, u.arm.tiled,
      ⟨_, _, k.quality, (fun _ => h.health _), u.flies⟩, u.stamp⟩, u.band, u.coast⟩

variable [ElemTheory]

include ha in
theorem equipped (short) :
    let p := file b q short
    Equipped t (p.gear t a) p.base (p.stave a) (p.band a) (p.mast a) := by
  dsimp only
  rw [h.band ha, h.mast ha]
  have r := h.rail q _ ha
  exact (r.arm.spin r.compact).equipped rfl rfl (healthy_base h.health)
    (Breeze.base_width h.width h.far (h.balance.wide_nonneg.trans h.balance.wide_le))

include ha in
theorem skipper :
    Skipper Net.gap (tag b.slip.odd a) (rigging b t q a)
      (base b.nom) (Passport.stave (b.stave q a)) where
  quality := (h.equipped ha false).quality
  healthy := healthy_base h.health
  flies v e := by
    have u := h.rail q _ ha
    apply (u.flies v e).change _ _ (Breeze.Spin.m_price _)
    intro α
    exact (((u.arm.sharp e).pos.hol (v, α)).atZ (.disc ..)).comp (.pair (.const v) .id)

variable [ChartTheory]

include ha in
theorem cuff {Z} (hz : Quiet b Z) :
    D.Geo.Pair.Cuff (broad t) t.wide 0 (rigging b t q a) b.hall.ann.gCart
      (occ Z) (Passport.stave (b.stave q a)) post :=
  (h.skipper ha).cuff (fun hx => by rw [← neg_sub]; exact (hz _ _ hx).neg) _

include ha in
theorem foe {b' a'} (k : Tour b' t) (ha' : a' ∈ Net.cells)
    (close : ∀ v x, High 0 (b.nom v x - b'.nom v x))
    (ne : (b.slip.odd, a) ≠ (b'.slip.odd, a'))
    (short q' short' e) :
    let p := file b q short
    Against (broad t) t (p.gear t a) p.base (p.stave a) (p.mast a)
      ((file b' q' short').ruling a' e) := by
  dsimp only
  rw [h.mast ha]
  refine (h.skipper (q := q) ha).cross (k.skipper (q := q') ha') ?_ Net.pos (tag_gap ne) _ _
  intro v x
  unfold base Breeze.base
  rw [← sub_mul, ← mul_sub]
  have p := Breeze.Spin.m_price (wind v)
  zprice [p, close (v 2) ((wind v).pos x)]

theorem valid [Tabs.Theory] (q short) :
    (file b q short).Valid (broad t) t Net.cells where
  leaflet _ := h.leaf
  each ha := h.equipped ha _
  solo ha := (h.equipped ha _).broad h.balance rfl
  pair ha ha' ne := h.foe ha h ha'
    (fun _ _ => by rw [sub_self]; exact .zero)
    (fun e => ne.ne' (congrArg Prod.snd e)) _ _ _

variable [Aperture] [Vista] [Bell] [Glide.Early] [AlmanacTables] [Stage.Script]
  [Desk] [Desk.Compact] [Stage.Scenario]

theorem guide [Tabs.Theory] (more : ∀ b', Quay b' t → Tour b' t) :
    Guide b t where
  outer hz q short := {
    valid := by rw [h.cells]; exact h.valid ..
    lapel := by
      rw [h.cells]
      intro a ha
      rw [h.mast ha]
      exact (h.cuff ha hz).lapel
  }
  allow hz q short := by
    intro a ha e
    rw [h.cells] at ha
    exact (h.cuff ha hz).hem e
  rank ha := by rw [h.cells] at ha; exact congrArg Fin.val (Net.rank ha)
  tiled ha v := by
    rw [h.cells] at ha; exact (h.rail _ _ ha).arm.plain (fun _ => v)
  coast ha := by rw [h.cells] at ha; exact (h.rail _ _ ha).coast
  sky ha v e := by
    rw [h.cells] at ha
    exact coast_spin _ _ h.fresh.regular ((h.rail _ _ ha).coast _ _)
  facing ha := by rw [h.cells] at ha; exact (h.rail _ _ ha).facing
  render ha := by rw [h.cells] at ha; exact (h.rail _ _ ha).render
  after {b'} hb n j close q short q' short' := by
    have next := more b' hb
    have f : b'.slip.odd = !b.slip.odd := by
      let := Stage.Scenario.calendar
      rw [n, j]
      exact (Calendar.sendsTo Calendar.today).odd
    rw [h.cells, next.cells]
    intro a' ha' e a ha
    refine h.foe ha next ha' close ?_ short q' short' e
    rw [f]; simp

end Tour
end

/-!
# Cruising with long chords

Putting the disk checks together for the geometry and activation
in an exterior year. See also `Admiralty` for how very similar
geometry is used in the special private-year calibration.
-/

section
open Ultra ZoomCalc

section Budget
variable [Request] [Design] [Forecast] [Zoom]

abbrev kit (s : Slip) (t : Toll) (a : Year.Cell) :=
  t.gear s.year s.leaflet a (1/10^9) false

omit [Request] [Design] [Forecast] in
lemma port_low : Low 0 (1/10^9 : K) := by
  have h := ExactPrice.real (show (1/10^9 : ℝ) ≠ 0 by karith)
  rw [map_div₀, map_one, map_pow, map_ofNat] at h
  exact h.low

lemma equipped {s : Slip} {t : Toll} {y : Year} {u} (h : t.Valid y u)
    (hoy : y.x ≤ s.x) (a : Year.Cell) : (kit s t a).Valid :=
  let k := Slip.gear_valid hoy h a
  { k with
    port_low := port_low.mono k.offset_nonneg
    port_pos := show 0 < (1/10^9 : K) by karith
    port_le := show (1/10^9 : K) ≤ _ by karith }

lemma economy {s : Slip} {t : Toll} {a : Year.Cell} (h : (kit s t a).Valid)
    {v : ℝ} (hv : 0 ≤ v) (hvt : v ≤ t.charge) :
    (kit s ⟨v, 0, 0, 0⟩ a).Valid :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, hv, hv, hv, hv,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hvt (by positivity)) h.lt_pitch,
    h.lt_stitch, h.port_pos, h.port_le, port_low⟩

end Budget

open Glide Stage Silo Rotate DSL Bow

theorem sector_cells [Request] [Design] [Forecast] [Block] [Foundry] [Engine]
    [Foundry.Aligned] [Relay.Press] {l} (hl : l ≠ .main) (q : Survey) :
    Passport.outer (cells l q) = Net.cells := by
  ext a
  rw [Passport.mem_outer]
  by_cases h : 3 ≤ a.rank.val
  · rw [mem_cells_disk (sector_disk.mpr ⟨h, hl⟩), Foundry.Aligned.cells, and_iff_left h]
  · exact iff_of_false (fun ha => h ha.2)
      (fun ha => h (by rw [Net.rank ha]; exact le_rfl))

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [AlmanacTables]
  [Script] [Early] [Ridge] [Loop] [Net] [Foundry]

section
variable [Zoom] [Desk] [Desk.Compact] [Scenario]

attribute [local instance] Scenario.calendar

section

/-! ## Cruising

A family in the working coordinates. `Booking` gives the ticket
and price policies without nomination or charging gears; then
`Cruise` accounts for all of these, allowing also a policy on
shutter use. -/

abbrev cost := Reef.cost Calendar.dw
abbrev epsilon := Reef.eps Scenario.belt
abbrev bearing (a : Year.Cell) : Seat := ⟨Scenario.belt, a⟩

section
variable (y : Ticket)
abbrev boat := Foundry.raft (diskPrint y.print)
abbrev sailings (a) := (boat y a).setup

structure Booking (w : ℝ) : Prop where
  hall : y.hall = Scenario.hall
  fresh : y.vintage.Fresh
  power (a) : Reef.Powered Calendar.dw w (bearing a) y.hall y.slip Scenario.venue
    (boat y a) (Foundry.raw (diskPrint y.print) a)
  rim : Rim Scenario.belt y.hall.ann
  currency : Calendar.dw * DVal ≤ cost w

variable (w : ℝ) (g : Sky → Metric K) (m : Sky → K)

abbrev freight (a v) := (boat y a).load (g v) (m v)
abbrev oars (a v) := (boat y a).stave (g v) (m v)

def fleet : Flotilla where
  belt := Scenario.belt
  odd := y.slip.odd
  w := cost w
  ε := epsilon
  g := g
  cfg := sailings y
  load a _ := freight y g m a

structure Cruise (t : Toll) : Prop extends Booking y w where
  warm (a e) : WarmInput (cost w) epsilon (sailings y a e) (freight y g m a)
  move : Slider m
  room : 10 ^ 210 * cost w ≤ t.charge
  wall : (∀ v, m v = 0) ∨ 2*y.slip.annulusFee + y.slip.dialPrices.W ≤ t.charge/2
  valid (a) : (kit y.slip t a).Valid
end
end

variable {y : Silo.Ticket} {w : ℝ} {a : Year.Cell}

theorem book [Forecast.Ready] [FrontTheory] [Safe] [Reef] [Cap] [Echo]
    (lane : Scenario.lane ≠ .main)
    (hy : y = nowTicket ∨ y = nextTicket) (hw : 0 ≤ w) :
    Booking y w := by
  have hall : y.hall = Scenario.hall := by rcases hy with rfl | rfl <;> rfl
  have power a := Reef.get y a lane hy hw
  refine ⟨hall, ?_, ?_, ?_, ?_⟩
  · rcases hy with rfl | rfl
    · exact Passport.fresh_now
    · exact Passport.fresh_next
  · rw [hall]; exact power
  · rw [hall]
    exact ⟨Echo.holds.position, ⟨_, (power (Net.cell none)).regular⟩, ⟨_, Echo.holds.regular⟩, lane⟩
  · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ Calendar.dw_nonneg) hw
    unfold DVal; eprice []

namespace Booking
omit [Bell] [AlmanacTables] [Early]
variable (b : Booking y w)
include b

theorem receipt (a e) : Reef.Receipt (cost w) (bearing a) y.hall y.slip (sailings y a e) :=
  (b.power a).receipt e

lemma nonneg : 0 ≤ cost w := (b.receipt (Net.cell none) false).ready.nonneg

lemma tiny : Reef.Tiny epsilon := (b.receipt (Net.cell none) false).tiny

theorem rig (a e) : Rig (bearing a) y.slip.odd y.hall epsilon (sailings y a e) := by
  have r := b.receipt a e
  refine ⟨?_, b.rim.belt, fun hu => r.map (hu.trans (by karith)),
    fun hu => r.J (hu.trans (by karith)), congrArg Mount.b r.mount, ?_⟩
  · rw [b.hall]
    exact congrArg K.of (funext fun i =>
      letI : UIdx := Scenario.world
      (Real.rpow_sub d_pos hVal εVal).symm)
  · have h := pow_le_of_le_one r.ready.pos.le (b.tiny.abs.trans (by karith))
        (by decide : (8:ℕ) ≠ 0)
    karith [h, b.tiny.gap, r.ready.pos]

theorem pier (a e) : Pier y.hall.ann y.slip.dial.Hdiam (sailings y a e) :=
  ⟨⟨bearing a, b.rim, fun _ hu => (b.rig a e).port hu⟩, y.slip.H_pos,
    (mul_le_mul_of_nonneg_right (by karith) y.slip.H_pos.le).trans (smallH b.fresh).le⟩

theorem film (g m a e v) :
    Film y.hall.ann y.slip.dial.Hdiam (sailings y a e) (freight y g m a v) (m v) := by
  constructor
  · intro U; change Raft.wallCore _ _ ((boat y a).zone U) = _
    rw [(b.power a).zone e]; rfl
  · intro U; change Raft.lightCore _ _ ((boat y a).zone U) = _
    rw [(b.power a).zone e]; rfl

end Booking

variable {g : Sky → Metric K} {m : Sky → K} {t : Toll}

namespace Cruise
omit [Bell] [AlmanacTables] [Early]
variable (h : Cruise y w g m t)
include h

theorem sails : (fleet y w g m).Sails :=
  ⟨h.nonneg, h.tiny.cut, h.tiny.abs.trans (by karith),
    ⟨_, h.currency, (h.power (Net.cell none)).regular⟩, fun a _ e =>
      have r := h.receipt a e
      ⟨r.len, r.mount, r.map, fun _ => rfl, h.warm a e, _, r.port⟩⟩

lemma charged : Charged y.hall.ann y.slip.dial.Hdiam m (t.charge/2) :=
  h.wall.imp_right fun k => ⟨_, _, h.fresh.regular, h.fresh.seq.W_pos.le,
    y.slip.H_price.inv.price, k⟩

lemma fee : cost w ≤ t.charge/2 := by
  rw [le_div_iff₀' (by karith)]
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) h.nonneg) h.room

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] [Warden.RepairTheory]

theorem travel (a e) :
    Travel (cost w) epsilon (sailings y a e) (freight y g m a) (kit y.slip t a) := by
  have r := h.receipt a e
  have p := h.pier a e
  have f := h.film g m a e
  obtain ⟨l, s⟩ := p.widths (r.width.mono' h.fee) (fun _ _ _ => r.shift') h.move h.charged
    (h.nonneg.trans h.fee) f
  exact ⟨h.warm a e, h.tiny.abs.trans (by karith), h.tiny.cut, _,
    r.pitch.fit r.port (fun v => p.wall r.port (f v)) l s (h.valid a) h.room⟩

variable [Keel] [Relay.Lens.Theory]

theorem arm (a) : Armed (kit y.slip t a) g (oars y g m a) :=
  Cmd.arm (h.travel a) (fun _ _ => rfl) rfl

end Cruise

omit [Bell] [AlmanacTables] [Early] in
theorem Cruise.face [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] [Warden.RepairTheory]
    [Keel] [Relay.Lens.Theory]
    (h : Cruise y w g m t) (a) {u z v v'}
    (time : IntK (u/(2*K.pi))) (az : IntK (y.hall.mz*z/(2*K.pi)))
    (nom : NomMatch (.az u z) Set.univ (g v) (g v')) (wax : m v = m v') :
    Passport.Facing (y.slip.year.pen a 20000) (y.slip.leaflet.ratio a)
      Set.univ (.az u z) false true
      (oars y g m a v) (oars y g m a v') (channel v) (channel v') := by
  refine facing (v := v) (v' := v') (h.travel a) fun e => ?_
  let c := sailings y a e
  let q := (c.out (shift (u / (K.real (√3) * c.len)) (3*z/c.len))).1
  have r := h.receipt a e
  have f := h.film g m a e
  have level := Cmd.level (a := y.hall.ann) h.fresh.regular u z
  have tn := r.pitch.time time
  have zn := r.pitch.az az
  have q0 : q 0 = u / K.real (√3) := by
    change c.len * (u / _) = _; rw [← div_div]; exact mul_div_cancel₀ _ r.len_pos.ne'
  have q1 : q 1 = 3*z := mul_div_cancel₀ _ r.len_pos.ne'
  have q2 : q 2 = 0 := mul_zero _
  refine ⟨_, _, (r.port_shift · u z), nom, ?_, ?_, ?_, ?_⟩
  · intro U; rw [(f v').canvas, (f v).canvas, r.port_shift, level, wax]
  · intro U; rw [(f v').light, (f v).light, r.port_shift, level, wax]
  · intro j
    fin_cases j
    · change IntK (_ * q 0); rw [q0]; exact tn.1
    · change IntK (_ * q 1); rw [q1]; exact zn.1
    · change IntK (_ * q 2); rw [q2, mul_zero]; exact IntK.zero
  · let r := (kit y.slip t a).ratio
    change IntK (r * (q 0 - c.mount.b * q 1) + c.fine ⬝ᵥ q)
    rw [show r * (q 0 - c.mount.b * q 1) + c.fine ⬝ᵥ q =
        (c.fine 0 + r) * q 0 + (c.fine 1 - r*c.mount.b) * q 1 by
        rw [dotProduct, Fin.sum_univ_three, q2]; karith, q0, q1]
    exact tn.2.add zn.2

/-! ## Era application -/

open Silo.Passport

section
omit [Ridge] [Loop] [Net] [Foundry]

abbrev kitty : ℝ := nowTicket.slip.x * c 69

/-- Even for next year's ticket (lagged incoming H-diameter),
the wall fees fit today's purse. -/
lemma dues [Forecast.Ready] (hy : y = nowTicket ∨ y = nextTicket)
    (s : y.slip.Sequence) :
    nowTicket.slip.x ≤ y.slip.x ∧
    2*y.slip.annulusFee + y.slip.dialPrices.W ≤ kitty := by
  unfold kitty
  rcases hy with rfl | rfl
  · exact ⟨le_rfl, (affords s).trans (by eprice [nowTicket.slip.pos])⟩
  · have k : nowTicket.slip.SendsTo nextTicket.slip := Calendar.sendsTo Calendar.today
    refine ⟨k.old.ge.trans s.old_le, le_trans
      (show _ ≤ 2*nextTicket.slip.dialPrices.W by karith [fee_lt_W s]) ?_⟩
    rw [W_later k.age_ne_zero, k.old]
    eprice [nowTicket.slip.pos]

lemma savings [Forecast.Ready] [FrontTheory] [Safe] (lane : Scenario.lane ≠ .main) :
    Calendar.dw * (s 476.7 : ℝ) ≤ kitty := by
  have seq : nowTicket.slip.Sequence := fresh_now.seq
  have h : Calendar.dw * (s 569 : ℝ) ≤ nowTicket.slip.annulusFee := by
    have a := Calendar.annulusFee_gt Calendar.today
    rw [ite_eq_right (show Calendar.lane ≠ .main from lane)] at a; exact a.le
  refine le_trans (mul_le_mul_of_nonneg_left (by eprice []) Calendar.dw_nonneg) (le_trans h ?_)
  refine le_trans ?_ (dues (.inl rfl) seq).2
  karith [nowTicket.slip.annulusFee_pos, seq.W_pos]

end

/-- Disk pens of a year (both surveys) come out of one cruise. -/
structure Log (b : Brochure) (w : ℝ) (t : Toll) : Prop
    extends Cruise b.toTicket w (bed b) (fun _ => 1) t where
  sheet [UIdx] : b.print.hall.lane = b.hall.lane
  balance : Balanced t
  width : UniformZ t.charge (Function.uncurry b.nom)
  health (v x) : Healthy (b.nom v x)
  far (v x) : 6 ≤ Hall.radius x → b.nom v x = keta 4

variable {b : Brochure}

theorem board [Forecast.Ready] [FrontTheory] [Safe] [Reef] [Cap] [Echo]
    [Warden.Entry] [Fill.Entry] [Warden.DriftTheory] [Warden.LowTheory] (h : Quay b t) :
    ∃ w, Log b w t := by
  obtain ⟨w, ⟨hw, valid, cash, _⟩, taut⟩ := h.nom
  have k := book h.lane h.ticket hw
  have ⟨time, hfee⟩ := dues h.ticket k.fresh.seq
  change 1e500 * (w+kitty) ≤ _ at cash
  have nx : 0 ≤ kitty := mul_nonneg nowTicket.slip.pos.le (Nat.cast_nonneg _)
  have rig : Balanced t ∧ ∀ a, (kit b.slip t a).Valid := by
    rcases valid with ⟨_, v|v⟩
    · exact ⟨v.balanced, equipped v time⟩
    · exact ⟨v.balanced, equipped v le_rfl⟩
  have small := (mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ 1e500 by norm_num) (add_nonneg hw nx)).trans cash
  refine ⟨w, {
    toBooking := k
    warm a e := (k.power a).warm e (fun _ => rfl) (k.hall.symm ▸ taut)
    move := Or.inl ⟨1, rfl⟩
    room := ?_
    wall := Or.inr (hfee.trans (by karith [small, hw]))
    valid := rig.2
    sheet := by
      intro i
      rcases h.ticket with e | e
      · rw [e]; exact nowTicket_lane
      · rw [e]; rfl
    balance := rig.1
    width := taut.width.mono' (by karith [small, hw, nx])
    health := ?_
    far v x hr := (taut.fake v x hr).trans (Fill.Entry.holds.mink x ((by karith : (4:K) ≤ 6).trans hr))
  }⟩
  · refine le_trans ?_ cash
    refine mul_le_mul (by norm_num) ?_ k.nonneg (by norm_num)
    exact (add_comm _ w).le.trans (add_le_add le_rfl (savings h.lane))
  · intro v x
    have B := Warden.Entry.budget
    refine (taut.wholesome B.err_tiny v x (B.wholesome x)).healthy (by karith) ?_
    exact port_low.of_abs_le (by kbnd [])

omit [Bell] [AlmanacTables] [Early] in
lemma Booking.compact (b : Booking y w) (a d e) :
    Breeze.Spin.CompactT (wing (sailings y a e) d).chart := by
  have far {x : K4} (hx : ¬ Breeze.Spin.Axis x) : 4 ≤ AxK.srad x :=
    le_of_not_gt fun low =>
      have h := Breeze.price_of_radius (x := x) (low.le.trans (by karith))
      hx ⟨h 0, h 1⟩
  let c := sailings y a e
  let f := c.path d
  have r := b.receipt a e
  constructor
  · intro x hx
    change ∑ i, c.share i x * c.light ops d f (f.back (c.scan i x)) = 0
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (r.share (far hx) i) _
  · intro j x x' t hx hx'
    exact congrArg (c.out ∘ f.back) (r.far (far hx) (far hx') t j)
  · intro j x x' _ hx hx'
    exact (r.share (far hx) j).trans (r.share (far hx') j).symm

namespace Log
omit [Bell] [AlmanacTables] [Early]

abbrev crew (b : Brochure) := oars b.toTicket (bed b) fun _ => 1

variable (h : Log b w t)
include h

lemma lane : b.hall.lane ≠ .main := by rw [h.hall]; exact h.rim.lane

lemma sector (ha : a ∈ Net.cells) : Silo.sector b.hall.lane a = .disk :=
  sector_disk.mpr ⟨by rw [Net.rank ha]; exact le_rfl, h.lane⟩

variable [Engine] [Foundry.Aligned] [D.Geo.Widget] [Relay.Press]
variable {q : Survey}

lemma stave (ha : a ∈ Net.cells) (v) :
    b.stave q a v = crew b a (fun _ => v) := by
  rw [Brochure.stave, Silo.Ticket.stave, h.sector ha]
  exact Foundry.Aligned.staveK ..

omit [D.Geo.Widget] in
lemma band (ha : a ∈ Net.cells) :
    b.band q a = fun _ _ => 1e-12 := by
  funext v x
  rw [Brochure.band, Silo.Ticket.band, h.sector ha]
  exact Foundry.Aligned.bandK ..

lemma kit_eq [Relay.Head] (ha : a ∈ Net.cells) :
    rigging b t q a = kit b.slip t a := by
  change t.gear _ _ _ (b.stave q a 0).port (b.stave q a 0).tiled = _
  rw [h.stave ha]
  rfl

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] [Warden.RepairTheory] [Keel] [Relay.Lens.Theory]

lemma render (ha : a ∈ Net.cells) {v} {r : Hy (Relay.Ledger ℝ)}
    (nom : Models (b.nom v) r.nom) :
    (b.stave q a v).Renders (staveRaw b.print r q a) ∧
    Models (b.band q a v) (bandRaw b.print r q a) := by
  rw [h.stave ha, h.band ha]
  have eq [UIdx] : Silo.sector b.print.hall.lane a = .disk := by
    rw [h.sheet]; exact h.sector ha
  simp only [staveRaw, bandRaw, eq, Foundry.Aligned.stave, Foundry.Aligned.band]
  constructor
  · constructor
    · exact Ev.of_forall rfl
    · exact Reads.one.div ((Reads.ofNat 10).pow 9) (by karith)
    · exact ⟨fun _ _ _ _ => Reads.zero, fun _ _ _ _ => Reads.zero⟩
    · intro e
      have p := (h.power a).render
      have j := h.travel a e
      exact (Relay.Lens.valid ..).render (j.solo (fun _ => v))
        (j.valid.renders _ (p.setup e) (p.load nom Reads.one))
  · intro x _ _ _
    have eq : K.real 1e-12 = 1e-12 := by
      erw [NNRatCast.toOfScientific_def, map_nnratCast]; rfl
    rw [← eq]
    exact Reads.real _

variable [Relay.Head]

theorem rail (ha : a ∈ Net.cells) : Rail b t q a := by
  have e : pen b q a = crew b a := funext fun _ => h.stave ha _
  constructor
  · exact h.band ha
  · rw [e, h.kit_eq ha]
    exact h.arm a
  · rw [e]
    exact fun _ _ => h.compact ..
  · rw [e]
    exact fun v f => (h.travel a f).flies (h.rig a f) v
  · rw [e]
    exact fun v f _ k => ⟨_, _, (h.travel a f).stamp (h.rig a f) (v := v) k⟩
  · intro v f
    rw [h.stave ha]
    exact (h.travel a f).coast (v := fun _ => v) (h.pier a f) (h.film ..)
  · intro v v' u z j k nom
    rw [h.stave ha, h.stave ha, h.band ha]
    exact h.face a (v := fun _ => v) (v' := fun _ => v') j k nom rfl
  · exact h.render ha

theorem tour : Tour b t :=
  ⟨h.balance, h.fresh, h.lane, h.width, h.health, h.far, sector_cells h.lane,
    fun _ _ => h.rail⟩

theorem mission [Pen.Press] (tb : t = .base b.slip.year) :
    Mission b (fleet b.toTicket w (bed b) (fun _ => 1)) := by
  subst t
  refine ⟨h.tour.sweep, h.sails, ?_, fun _ => rfl, ?_, ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ h.nonneg) (h.room.trans ?_)
    · norm_num
    · change b.slip.x * _ ≤ b.slip.x * _
      eprice [b.slip.pos]
  · intro x d
    have k := (h.pier (Net.cell none) false).inlet.quiet
    exact h.rim.reach (le_trans (neg_nonpos.mpr k.le) d.le)
  · intro a ha v x hit hx
    rw [h.stave ha]
    let g := freight b.toTicket (bed b) (fun _ => 1) a v
    refine spotted (h.sails.ships a ha _) hit rfl (g := g) rfl ?_
    intro U hx'
    rw [(h.film _ _ a false v).canvas]
    apply shutter.front_clear b.slip.H_pos
    subst x; exact hx

end Log

end

/-! ## Licenses -/

variable [Engine] [Foundry.Aligned] [Keel] [Relay.Lens.Theory]
  [Forecast.Ready] [FrontTheory] [Safe] [Reef] [Cap] [Echo]
  [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] [Warden.RepairTheory]
  [Warden.Entry] [Fill.Entry] [Warden.DriftTheory] [Warden.LowTheory]

public theorem atlas [ChartTheory] [Tabs.Theory] : Atlas where
  rank ha := Net.rank (Foundry.Aligned.cells ▸ ha)
  guide k := by
    obtain ⟨_, h⟩ := board k
    exact h.tour.guide (fun _ q => let ⟨_, l⟩ := board q; l.tour)
  radius lane _ low :=
    (book lane (.inl rfl) (le_refl 0)).rim.radius low

public theorem bridgehead [Commission] [Pen.Glass.Theory] [Stave.Theory] [KnotFrame.Theory] :
    Bridgehead where
  season harbor := by
    obtain ⟨_, h⟩ := board harbor.here
    obtain ⟨_, k⟩ := board harbor.there
    exact Buoy.season (h.mission rfl) k.tour.sweep harbor

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Disk.Cmd.atlas SmoothBranching.ADS.Ext.T.Disk.Cmd.bridgehead

/-!
# Launching private crossings

Instantiate crossing geometry for private birth; criterion
`Commodore`. This includes the taper deformation and more
economical calibrations.
-/

section
open Ultra ZoomCalc

open Glide Stage Silo Fill Fill.Birth Stage.Scenario Bow Admiralty

/-! ## Sharp warmth

In contrast with late years we have sharp estimates (optics reel)
even for the *nominal* metric directly. -/

section
open Filter ZoomCalc.Cart

section
variable [Zoom]

lemma pd2 {A : Type} [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A]
    {U} {f g : Space K → A} (e : f =ᶠ[nhdsZ U] g) (i j) :
    Bow.pd i (Bow.pd j f) U = Bow.pd i (Bow.pd j g) U :=
  difZ_congr (eventually_eventually_nhdsZ e |>.mono fun _ h => difZ_congr h _) _

lemma mer_open [GenericTheory] {U} (hu : mer U ≤ 3.5) : ∀ᶠ V in nhdsZ U, mer V ≤ 5 :=
  (eventually_mem_set.mpr (disc_mem_nhdsZ 0)).mono fun V h =>
    have lo : ExactPrice 0 (1/2 : K) := by
      simpa only [map_div₀, map_one, map_ofNat] using ExactPrice.real (by karith : (1/2:ℝ) ≠ 0)
    have s := (high_size.mpr (mem_disc.mp h)).abs_lt lo.low
    by
      rw [abs_of_nonneg (by karith : (0:K) ≤ 1/2), abs_lt] at s
      karith [mer_move V U, s.2, hu]
end

variable [Request] [Design] [Block] [GenericTheory]

lemma warmth {m c} {γ γ' : Sky → Metric K} {w ε}
    (r : Reel m c γ') (e : ∀ v {U}, mer U ≤ 5 → γ v U = γ' v U)
    (ready : m.Ready w ε)
    (hw : s 476 ≤ w) (p : ExactPrice (hVal/10000) ε) :
    WarmBounds w ε m γ := by
  have widen {U} (hu : mer U ≤ 3.5) := hu.trans (by karith : (3.5:K) ≤ 3.6)
  have germ {U} (hu : mer U ≤ 3.5) (v) : γ v =ᶠ[nhdsZ U] γ' v := (mer_open hu).mono fun _ => e v
  have val {U} (hu : mer U ≤ 3.5) (v) := e v (hu.trans (by karith))
  have pd {U} (hu : mer U ≤ 3.5) (v i) : Bow.pd i (γ v) U = Bow.pd i (γ' v) U :=
    difZ_congr (germ hu v) _
  refine ⟨ready, ?_, ?_, ?_⟩
  rotate_left
  · intro U hu
    rw [show (γ · U) = (γ' · U) from funext (val hu)]
    exact r.rate (widen hu)
  · intro U hu i
    rw [funext fun v => pd hu v i]
    exact r.rate_deriv (widen hu) i
  have small {a b : K} {x y : ℝ} (pa : Price x a) (pb : ExactPrice y b) (bp : 0 < b) (h : y < x) :
      a ≤ b := le_of_lt <| (le_abs_self _).trans_lt <| ((pa.high h).abs_lt pb.low).trans_eq (abs_of_pos bp)
  have tight {a} (pa : Price (0.62*hVal) a) :=
    small pa (p.pow 5500) (pow_pos ready.pos _) (by rw [Nat.cast_ofNat]; eprice [])
  have loose {a} (pa : Price (-0.36*hVal) a) :=
    small pa (p.pow 4000).inv (inv_pos.mpr (pow_pos ready.pos _)) (by rw [Nat.cast_ofNat]; eprice [])
  have rpos := ready.pos.trans_le ready.small
  intro v
  have k := r.kino v
  constructor
  · intro U hu
    rw [val hu]
    exact tight (price_size.mpr (k.metric (widen hu)))
  · intro U hu i
    rw [pd hu]
    exact tight (price_size.mpr (k.deriv (widen hu) _))
  · intro U hu i j
    rw [pd2 (germ hu v)]
    exact loose (price_size.mpr (k.second (widen hu) _ _))
  · intro U _ hu hy i j
    rw [pd2 (germ hu v)]
    exact tight (price_size.mpr (k.outer (widen hu) (by karith [hy, rpos]) _ _))
  intro h t z
  obtain ⟨f, wide, _, calm⟩ := k.inner h
  have inside {U} (hc : U ∈ m.corridor t z) : mer U ≤ 3.5 :=
    mer_le hc.2.2.1 (hc.2.2.2.trans (by karith [ready.radius] : 0.59 * m.ℓ ≤ 1)) (by karith) (by karith)
  have localize {U} (hc : U ∈ m.corridor t z) :=
    calm U (widen (inside hc)) (by karith [hc.2.2.2, rpos])
  have error {U} (hc : U ∈ m.corridor t z) :
      m.residual (γ v) f =ᶠ[nhdsZ U] m.residual (γ' v) f :=
    (germ (inside hc) v).mono fun x eq => by rw [Mount.residual, Mount.residual, ham, ham, eq]
  refine ⟨f, wide.lifts.mono (Set.subset_univ _), fun _ => (wide.hol _).mono (disc_anti hw),
    fun hc => tight (price_size.mpr (localize hc).shift),
    fun hc _ => tight (price_size.mpr ((localize hc).deriv _)),
    fun hc _ _ => loose (price_size.mpr ((localize hc).second _ _)), ?_, ?_, ?_⟩
  · intro U hc
    rw [of_eventually_nhdsZ (error hc)]
    exact tight (localize hc).error.abs
  · intro U hc i
    rw [Bow.pd, difZ_congr (error hc)]
    exact tight ((localize hc).error_deriv _).abs
  · intro U hc i j
    rw [pd2 (error hc)]
    exact tight ((localize hc).error_second ..).abs

end

/-! ## The two cruises: regular and economy -/

-- Geometry independent of the shutter. General loads to avoid an
-- expensive definitional equality during private recheck.

lemma fixed_geometry [Zoom] (c : Setup K) (d d' : Load K) (h : d.g = d'.g) :
    (wing c d).shine = (wing c d').shine ∧
    (wing c d).chart.pos = (wing c d').chart.pos := by
  rcases d with ⟨g, _, _⟩
  rcases d' with ⟨g', _, _⟩
  change g = g' at h
  subst g'
  exact ⟨rfl, rfl⟩

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [AlmanacTables]
  [Script] [Early] [Ridge] [Loop] [Net] [Foundry]

section
variable [Desk] [Desk.Compact] [Scenario]
attribute [local instance] Scenario.calendar

structure Launch (j : Center) (l : Lamp) (R : KMat 2 2) : Prop where
  home : Home j
  chalice : Chalice j l R
  belt : belt = Belt.base (.disk j)
  cruise (p) : Cruise nowTicket 0 (nom R) (wax p) toll
  thrift (p) : Cruise nowTicket 0 (nom R) (wax p) (cheap p)

variable {j : Center} {l : Lamp} {R : KMat 2 2}

omit [Aperture] [Vista] [Early] [Ridge] [Loop] [Net] [Foundry] in
lemma fees (h : Home j) (p : Birth.Pass) : 10 ^ 210 * cost 0 ≤ (cheap p).charge ∧
    (cheap p).charge ≤ toll.charge := by
  change 10 ^ 210 * cost 0 ≤ (if p = .ca then (s 476.81:ℝ) else today.x * c 69) ∧
    (if p = .ca then (s 476.81:ℝ) else today.x * c 69) ≤ today.x * c 70
  rw [h.x, cost, Reef.cost, Calendar.dw_early h.early, add_zero, one_mul]
  split <;> constructor <;> eprice []

theorem launch [Forecast.Ready] [FrontTheory] [Safe] [Reef] [Cap] [Echo]
    [ArcTheory] [FourierTheory] [GenericTheory] [Loop.Layout] [AxK.Theory]
    [Entry] [Warden.LowTheory] [Warden.RepairTheory]
    (h : Home j) (g : Chalice j l R) (k : Plays l (Belt.base (.disk j)) (nom R)) :
    Launch j l R := by
  have b := book (by rw [h.lane]; nofun) (.inl rfl) (le_refl 0)
  have e : belt = Belt.base (.disk j) := by rw [belt, h.lane, h.mag_eq]
  have sharp : ExactPrice (hVal/10000) epsilon := by
    rw [epsilon, e]
    exact ExactPrice.mon _
  have stout_le : stout ≤ cost 0 := by
    rw [cost, Reef.cost, Calendar.dw_early h.early]
    unfold stout; eprice []
  have width := (g.nominate h).wide.mono' stout_le
  have valid := equipped (s := nowTicket.slip) toll_valid le_rfl
  have warm p a e' :
      WarmInput (cost 0) epsilon (sailings nowTicket a e') (freight nowTicket (nom R) (wax p) a) := by
    have r := b.receipt a e'
    obtain ⟨_, _, reel⟩ := k (bearing a) e nowTicket.slip.odd
    rw [← r.mount] at reel
    exact r.warm (warmth reel (fun _ _ hu => r.metric _ hu) r.ready
      (le_trans (by unfold stout; eprice []) stout_le) sharp)
      width (h.nom_symm R) (fun _ _ => (h.nom_healthy R _ _).price)
  have thrift p : Cruise nowTicket 0 (nom R) (wax p) (cheap p) := by
    have n := (b.receipt (Net.cell none) true).ready.nonneg
    obtain ⟨low, high⟩ := fees h p
    refine ⟨b, warm p, ?_, low, ?_, fun a =>
      economy (valid a) ((mul_nonneg (by norm_num) n).trans low) high⟩
    · cases p
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨1, rfl⟩
    · by_cases c : p = .ca
      · subst p; exact Or.inl fun _ => rfl
      · right
        apply (affords b.fresh.seq).trans
        rw [cheap, ite_eq_right c]
        change today.x ≤ today.x * _ / _
        eprice [today.pos]
  exact ⟨h, g, e, fun p =>
    let a := thrift p
    have le := (fees h p).2
    ⟨b, a.warm, a.move, a.room.trans le, a.wall.imp_right (fun x =>
      x.trans (div_le_div_of_nonneg_right le (by karith))), valid⟩, thrift⟩

/-! ## Commissioning -/

def cutters (R : KMat 2 2) : Camera := fun a =>
  ⟨fun p => oars nowTicket (nom R) (wax p) a, fun _ => channel, fun _ => post 0⟩

abbrev navy (R : KMat 2 2) := fleet nowTicket 0 (nom R) (wax .ca)

namespace Launch

variable (h : Launch j l R)
include h

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory] [Keel]
  [Entry] [Warden.LowTheory] [Warden.RepairTheory] [Relay.Lens.Theory]

lemma equip {p t} (k : Cruise nowTicket 0 (nom R) (wax p) t) (a) :
    Passport.Equipped t (kit today t a) (nom R) ((cutters R).stave p a) channel post :=
  (k.arm a).equipped rfl rfl (h.home.nom_healthy R)
    ((k.warm a true).metric.mono' <| le_trans
      (le_mul_of_one_le_left k.sails.nonneg (by norm_num)) k.room)

lemma lines (a p) : Lines ((navy R).cfg a) (nom R) (cost 0) a (cutters R a) p := by
  have k := h.thrift p
  have eq (e) : glazed ((navy R).cfg a e) (nom R) p =
      freight nowTicket (nom R) (wax p) a := funext fun v =>
    let f := k.film (nom R) (wax p) a e v
    congrArg₂ (Load.mk _) (funext f.canvas).symm (funext f.light).symm
  have s := h.equip k a
  refine ⟨fun e => ?_, s.quality, s.mast, fun _ _ => rfl, fun _ _ => ?_⟩
  · rw [eq]; exact (k.travel a e).fits
  · rw [eq]; rfl

omit [Entry] [Warden.LowTheory] in
lemma harbor (p a v e) :
    Anchorage ann today.dial.Hdiam (wax p v) ((cutters R a).wing p v e) :=
  let k := h.cruise p
  (k.travel a e).anchorage (v := v) (k.pier a e) (k.film ..)

variable [Engine] [Relay.Press] [Foundry.Aligned]

lemma brigade : Brigade j R (cutters R) (navy R) where
  cells := sector_cells (by rw [h.home.lane]; nofun) _
  sails := (h.cruise _).sails
  belt := h.belt
  nom := rfl
  awake _ _ := rfl
  lines _ := h.lines _
  way {a} _ e v :=
    let k := h.cruise .ca
    (k.travel a e).way (v := v) (k.pier a e).inlet

lemma shot (sh : Shimmer j l R (cutters R)) {a} (ha : a ∈ C) :
    (cutters R a).Shot j l R a := by
  have same p v e := fixed_geometry (sailings nowTicket a e)
    (freight nowTicket (nom R) (wax p) a v) (freight nowTicket (nom R) (wax .ca) a v) rfl
  have glint := sh.glint ha
  have d : 10*today.dial.Hdiam ≤ ann.quiet := ((h.cruise .ca).pier a true).room
  have pos := today.H_pos
  exact {
    rank := Net.rank (h.brigade.cells ▸ ha)
    dyedχ := glint.dyedχ
    dyedI := glint.dyedI
    motion := glint.motion
    splice := glint.splice
    facing := by
      intro p v i lat
      have period := h.home.nom_period R v i lat
      obtain ⟨_, _, rfl, j, k⟩ := lat
      exact (h.cruise p).face a (v := v) (v' := v) j k (fun _ _ => period _) rfl
    tiled _ _ := rfl
    twin := glint.twin
    hit p v e := ((h.cruise p).travel a e).hit v
    shine p v e := (same p v e).1
    pos p v e := (same p v e).2
    canvas p v e := let f := (h.cruise p).film (nom R)
                    (f (wax p) a e v).le (f (wax .ca) a e v)
    danger := by
      intro p v e q w x shine canvas taper
      have cv := (h.harbor p a v e).canvas (p := q) shine canvas
      split
      · intro hx
        have lo : -ann.quiet ≤ ann.level x := by karith [h.chalice.depth hx, d, pos]
        subst p
        exact taper (cv (.inr ⟨rfl, lo⟩))
      · exact le_of_not_gt fun high => taper (cv (.inl high.le))
    light _ _ := funext fun _ => zero_mul _
    swoop := by
      intro v e x y s hi lo
      obtain ⟨_, k⟩ := (h.harbor .cb a v e).water s (by karith [lo, d, pos]) (by karith [hi, d, pos])
      exact k.mono
  }

theorem award [Cap] [Echo] [FourierTheory] [Loop.Layout] [AxK.Theory]
    [Forecast.Ready] [DSL.ChartTheory]
    (sh : Shimmer j l R (cutters R)) : (cutters R).Deck j l R := by
  have eq v x (low : x ∈ occ) : ann.gCart x = nom R v x := by
    have d : 1000*today.dial.Hdiam < ann.quiet := smallH (h.cruise .cb).fresh
    change |ann.level x| ≤ 2*today.dial.Hdiam at low
    exact (h.home.nom_quiet (by karith [low, d, today.H_pos]) R v).symm
  have outer p :=
    let k := h.cruise p
    licensed p sh eq k.fresh.leaflet (fun a _ => h.equip k a)
      (fun _ _ => rfl) (h.home.nom_healthy R)
      (fun a _ v e => (k.travel a e).flies (k.rig a e) v)
  exact {
    year _ _ _ := (Foundry.Aligned.staveK ..).symm
    year_band _ _ _ := funext fun _ => (Foundry.Aligned.bandK ..).symm
    start _ := rfl
    start_band _ := rfl
    finish _ := by
      change Raft.stave _ (nom R ![0, 0, 1]) 1 = Raft.stave _ (nom R 0) 1
      rw [nom_hue_zero R, nom_hue_zero R] <;> funext i <;> fin_cases i <;> rfl
    finish_band _ := rfl
    valid p := (outer p).valid
    outer := outer _
    shot := h.shot sh
    sheltered := shelter h.home h.chalice (fun i v => h.harbor .ca i v false)
      (fun i v => ⟨_, ((h.cruise .ca).arm i |>.legal v false).aperture⟩)
    split := sh.split
  }

end Launch
end

public theorem commodore [Relay.Press] [Engine] [Foundry.Aligned]
    [Forecast.Ready] [FrontTheory] [Safe] [Reef] [Cap] [Echo]
    [ArcTheory] [FourierTheory] [GenericTheory] [Loop.Layout] [AxK.Theory]
    [Entry] [Warden.LowTheory] [Warden.RepairTheory]
    [IntegrationTheory] [ElemTheory] [Keel] [Relay.Lens.Theory] [DSL.ChartTheory] :
    Commodore where
  assemble _ _ _ h g k :=
    let d := launch h g k
    ⟨_, _, d.brigade, d.award⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Disk.Cmd.commodore

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Cmd
