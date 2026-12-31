module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Physics.Tracks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Fresnel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Fanfare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather.Rim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Pixel

/-!
# The model in the annual windows

Choice of model for the windows, and its calibration (speed,
schedule, velocity and transport hypotheses, etc.). Here we
also apply the exposure and tilt tests, and get analytic width
for scan shifts through entries. Then we handle the pixel entries
(and their clipped extensions), including covariance under motion.
This concludes the window physics (`fresnel`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith
section
namespace Physics

open ZoomCalc Place T.Glide
variable [Request] [Design] [Forecast] [Zoom]
open scoped FastAdd ZoomCalc.Fast.Table ZoomCalc.Fast
variable {b : Book} {a : Atlas b} {j : Jar b}

open Showtime Pane Anchor
open scoped Matrix Classical ComplexConjugate

/-- Ingredients used here for the window physics. -/
structure Fixture (j : Jar b) where
  rig : LampRig j.a
  occupancy {s : Show j} : s.Sound → s.Grammar
  exit {s : Show j} : s.Sound → s.Exit
  dimmer : Dimmer j.a
  schedule : Schedule j.a
  valid : schedule.Valid
  lid : K → K
  taper : b.Taper lid
  west : j.a.Cell → K
  lifts : Lifts west
  silence : j.g.Range b.f 0
  shift (c) : Shifter j c (west c)

private theorem lift_west (h : Showtime.Rig a) : Lifts (fun c => Weather.west a (a.lensAt c)) :=
  ((LiftsOn.const _).mul (h.view.ratio.pow 2)).div h.view.A
    (fun c _ => (Weather.Lit.unitA (h.lit c)).ne_zero)

section
variable [Size] [Socket] [Factory] [Wire] [ArcTheory]
  [Geo.OrthoTheory] [Geo.MeridianTheory] [Geo.StaffTheory]

private theorem source (g : LampRig j.a) (w : Weather.Dawn j.a) (f : j.Fanfare)
    (radio : j.g.Radio b.f)
    (register : j.g.Register b.f)
    (frame : ∀ p ∈ b.ann.pocketBand,
      j.g.Frame b.f (b.ann.pocketChart p) (Weather.axes b p)) :
    Nonempty (Fixture j) := by
  obtain ⟨d⟩ := exists_dimmer g
  have h := f.usher.geometry
  obtain ⟨s, hs⟩ := h.schedule
  obtain ⟨t, ht⟩ := h.taper
  refine ⟨⟨g, fun i => f.grammar i, fun i => f.exit i, d, s, hs, t, ht, _, lift_west g.toRig,
    .zero register, fun c => ?_⟩⟩
  have l := g.lit c
  exact ⟨panel_law g.toRig c, h.layout, radio, w.axes_az,
    fun hp => frame _ (w.band hp), w.west_price l, fun hp => (w.west_fix l hp).2⟩

variable [Touch.Battery] [FrameTheory] [G.Head.Flute]
  [Elastic.Symbol.Boards] [Elastic.Symbol.Quill] [Elastic.Symbol.Wicket] [Elastic.Ingot]
  [Geo.Camera] [Pen.Press] [G.Heads]

theorem fixture {i z r j} (g : Guide i z r j) (w : Weather.Dawn j.a) (f : j.Fanfare) :
    Nonempty (Fixture j) := by
  obtain ⟨_, _, cred⟩ := g.sprite
  have h := g.credible.receipt
  refine source (lampRig cred) w f ?_ ?_ ?_
  · rw [g.roll]
    exact h.well.radio
  · rw [g.roll]
    exact h.well.register
  · intro p hp
    rw [g.roll]
    have k := h.well.frame p hp
    rw [G.Head.Roll.meridian, h.pitch] at k
    exact k

end

namespace Fixture

variable (k : Fixture j)

def box : ReelBox j :=
  ⟨k.schedule, k.lid, fun c l _ => juice j (k.west c) (echoG l), petalFee b⟩

def note (c : j.a.Cell) (l : Ticket b.page) : ℝ :=
  Classical.epsilon (Whistle j c (echoG l) (rayFreq j (k.west c) (echoG l)))

def model : Fresnel j where
  α := k.west
  box := k.box
  pixel c e q := printPixel (trim j.a c q) (k.dimmer.cut c e q)
  spread c l := if OnRail l then 0.06 * b.d else k.note c l - zeta b

/-! ## Entries within our certified region -/

variable {s : Show j} {d : SeatPoint} {c : j.a.Cell} {job : Job b.page}
  {e : Code b.page K} {y : Slate b.page K} {l : Ticket b.page} {q : KV 4}

theorem nz (u : s.Entry d c job e y) (n : e ≠ 0) : y ≠ 0 :=
  fun g => n (by rw [← u.wire, g, map_zero])

section
include k

theorem root (hs : s.Sound) (u : s.Entry d c job e y) (n : e ≠ 0) :
    Root s d c job e y :=
  ⟨u, hs, n, (k.occupancy hs).cluster u (nz u n) _ (fun _ _ => trivial)⟩

theorem focus [Wire] (m : Anchor j c job e) : Focus j.a c e :=
  let ⟨n, _, hs, _, _, u⟩ := m
  (k.root hs u n).focus k.rig

end

/-! ## Window scene -/

abbrev maxRate (b : Book) := b.d*b.page.v 12.1

/-- Fees spent for virtual and rail rules fit the secular accuracy
gap; on sockets we can work to a smaller fee. -/
structure Limits (b : Book) : Prop where
  pos : 0 < petalFee b
  peg : 1e6 * petalFee b < zeta b
  paid : petalFee b ≤ b.i 32
  price : padq b < b.i 22
  clip : clipFee b ≤ b.i 32
  tiny : 1e12*b.i 32 ≤ b.d
  rail : 0.06*b.d ≤ maxRate b
  roof : roof b ≤ maxRate b
  max : maxRate b ≤ 0.1 * Fq b

theorem prices (b : Book) : Limits b := by
  constructor <;> eprice [b.yr.pos]

private theorem seats_sub : seats j c e ⊆ j.a.Stalls c := by
  unfold seats
  split
  · exact fun _ m => m.1.1
  · exact fun _ m => m.1

private theorem gauge_expansion : Anchor.gauge j c e = vice j.a c e := by
  funext q
  simp only [Anchor.gauge, vice, jaw]
  split
  · rfl
  change Pi.single 0 _ = (momentum j c e q 0)⁻¹ • axle
  funext i
  simp [axle, Pi.single_apply]

theorem refraction : Refraction j.a c l.1 (k.box.scene c l) :=
  ⟨decide_eq_true_iff, rfl, rfl, fun _ => gauge_expansion⟩

private theorem cheap_juice (s) :
    juice j (k.west c) s ≠ 0 ∧ Price 0 (juice j (k.west c) s) := by
  unfold juice
  split
  · rename_i hp
    split
    · rename_i h
      exact (k.shift c).cheap_soft hp h.1 h.2
    · exact ⟨one_ne_zero, .one⟩
  · exact cheap_regular _

theorem fee_rule : (k.box.scene c l).fee =
    if l.1.Single ∧ ¬OnRail l then petalFee b else b.i 32 := rfl

theorem rate_rule : (k.box.scene c l).rate =
    if OnRail l then 0.06*b.d else maxRate b := rfl

theorem fee : 0 < (k.box.scene c l).fee ∧ (k.box.scene c l).fee ≤ b.i 32 := by
  rw [fee_rule]
  have p := (prices b).pos
  have q := (prices b).paid
  split
  · exact ⟨p, q⟩
  · exact ⟨p.trans_le q, le_rfl⟩

theorem rate :
    0 ≤ (k.box.scene c l).rate ∧ (k.box.scene c l).rate ≤ 0.1 * Fq b := by
  rw [rate_rule]
  have p := (prices b).rail
  have r := (prices b).max
  have t : 0 ≤ 0.06*b.d := by karith [gaps b]
  split
  · exact ⟨t, p.trans r⟩
  · exact ⟨t.trans p, r⟩

theorem rail_rule : (k.box.scene c l).rail q =
    if OnRail l then some (k.schedule.rail c l.1.point q) else none := rfl

section
variable [Wire] (g : Flash j.a c l.1)
include g

theorem setpiece : Setpiece j.a c l.1 (k.box.scene c l) where
  toRefraction := k.refraction
  φ := rfl
  speed := Classical.epsilon_spec (p := fun s => ExactPrice (-s) (Anchor.freq j c l.1)) <| by
    obtain ⟨x, p⟩ := exists_exact (g.nonzero k.rig)
    exact ⟨-x, by rw [neg_neg]; exact p⟩
  fee := k.fee.1
  tiny := (mul_le_mul_of_nonneg_left k.fee.2 (by norm_num)).trans (prices b).tiny
  room n := by
    rw [fee_rule, ite_eq_right (mt And.left n)]
    exact (prices b).clip
  rate := k.rate.1
  slow := k.rate.2
  sub := seats_sub
  wide := by
    change ∀ z ∈ seats j c l.1, disc 0 z ⊆ seats j c l.1
    have h := (k.shift c).layout
    unfold seats
    split
    · rename_i t
      exact fun _ m _ r => h.wide _ (g.unit t) m r
    · exact fun _ m _ r => h.seats m r
  rail t z m r er := by
    rw [rail_rule] at er
    split at er <;> cases er
    have eq : (k.box.scene c l).S = j.a.rowSeats c l.1.point := ite_eq_left t
    rw [eq] at m ⊢
    exact (k.valid.ready _ (g.unit t) m).good _ k.fee.1.le
  socket _ _ _ _ := k.cheap_juice _
  taper _ _ := (k.taper.price _).ofK

theorem ready : (plate j c).Ready (k.box.scene c l) :=
  (k.setpiece g).ready k.rig g

theorem speed : |(k.box.window c l).speed - reach b| ≤ b.i 22 := by
  obtain ⟨p, t⟩ := (k.setpiece g).speeds k.rig g
  have u := (prices b).price
  unfold padq at p u
  change |(k.box.scene c l).speed - Fq b| ≤ b.i 22
  rw [abs_le]
  constructor <;> karith [p, t, u, (gaps b).1]

end

/-! ## Calibration of the extra tone in secular windows -/

open G.Head

section

-- Keep the window in all driver applications literally the same
-- (`k.model.box.window c l`) to minimize definitional work.

def κ (c : j.a.Cell) (l : Ticket b.page) : K := rayFreq j (k.model.α c) (echoG l)

variable {k}

local notation "w" => k.model.box.window c l
local notation "u" => k.κ c l
local notation "σ" => k.model.spread c l

private theorem chart : (w).chart = j.a.screen c :=
  congrFun (screen_eq j.a) c

private theorem strip {y} (g : k.model.Annealed c l y)
    (r : j.g.Range b.f (echoG l)) (q) (m : q ∈ (w).S) :
    Hol (fun z => (pulse u z)⁻¹ * ((w).e z)⁻¹ * y ((w).chart z)) (disc σ q) := by
  rw [chart]
  exact g.glaze r m

private theorem mute {y} (g : k.model.Annealed c l y)
    (r : ¬j.g.Range b.f (echoG l)) (q) (m : q ∈ (w).S) :
    y ((w).chart q) = 0 := by
  rw [chart]; exact g.mute r m

private theorem brush {y : MF} (g : ∀ i k', k.model.Annealed c l (fun X => y X i k'))
    (r : j.g.Range b.f (echoG l)) : Painted w y u σ :=
  fun q m i n => strip (g i n) r q m

private theorem echo_zero (e : OnRail l) : echoG l = 0 :=
  sub_eq_zero.mpr e.2

private theorem freq_zero (e : OnRail l) : u = 0 := by
  rw [κ, rayFreq, echo_zero e]
  have p : Score.pegs (0 : G.Head.Score b.page K) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun h hp => ?_
    have hp' : Hard.play (0 : Hard b.page K) = true := Score.mem_pegs.mp hp
    simp [Hard.play_zero] at hp'
  rw [Roll.listen_soft _ (Score.soft_iff.mpr p)]
  change _ * (0 * _) = _
  rw [zero_mul, mul_zero]

private theorem room : (0.06*b.d + 10003*(w).fee) ≤ 0.09*b.d := by
  have f : (w).fee ≤ b.i 32 := (k.fee (c := c)).2
  karith [f, (prices b).tiny, gaps b]

private theorem no_rail (e : ¬OnRail l) : ∀ z ∈ (w).S, (w).rail z = none :=
  fun _ _ => k.rail_rule.trans (ite_eq_right e)

private theorem driver (e : OnRail l) : ∀ z ∈ (w).S,
    ∃ r, (w).rail z = some r ∧ ∀ t, HasDifZ r.curve t 1 (j.a.line c l.1.point).ruling :=
  fun _ _ => ⟨_, k.rail_rule.trans (ite_eq_left e), rail_speed _ _ _ _⟩

private theorem tempered_dark (e : ¬OnRail l) (n : ¬j.g.Range b.f (echoG l))
    (h : (w).Good) : k.model.Tempered c l where
  spread r := (n r).elim
  plane r := (n r).elim
  soft ha := dark_soft h (mute ha n)
  tracks _ _ hy := fun {_} sub _ _ {_} _ => dark h (no_rail e)
    (fun q m => Matrix.ext fun i j => mute (hy i j) n q m) sub

variable [ArcTheory] [ElemTheory]

private theorem tempered_rail [TransferTheory] [FilterTheory] (e : OnRail l)
    (h : Stripe w (j.a.line c l.1.point).ruling (0.09*b.d)) :
    k.model.Tempered c l := by
  have cost : σ = 0.06*b.d := ite_eq_left e
  have time : (w).rate = 0.06*b.d := ite_eq_left e
  have zero : u = 0 := freq_zero e
  have r : j.g.Range b.f (echoG l) := by rw [echo_zero e]; exact k.silence
  have le : σ ≤ (w).rate := cost.trans time.symm |>.le
  have nr : 0 ≤ σ := by rw [cost]; karith [gaps b]
  constructor
  · exact fun _ => cost.ge
  · intro _ q _ v _
    change Hol (fun z => (pulse u z)⁻¹ * _) _
    rw [zero, echo_zero e]
    simp only [pulse, zero_mul, Roll.stream_zero]
    exact .const _
  · exact fun ha => soft_of_strip (strip ha r) (zero.symm ▸ Price.zero) le
  · intro y hy paint _ D sub wide cls p weight
    exact h.tracks_rail (driver e) nr le (cost.symm ▸ room)
      (zero ▸ brush paint r) hy sub
      (fun z m => (disc_anti nr).trans (wide z m)) cls weight

omit [ArcTheory] [ElemTheory] in
private theorem peg (r : j.g.Range b.f (echoG l)) (n : echoG l ≠ 0) :
    ∃ pole, Price 0 (pole - KC.I * ↑u) ∧ ∀ z, (w).socket z = pole⁻¹ := by
  change ∃ pole, _ ∧ ∀ _ : KV 4, juice j (k.model.α c) (echoG l) = pole⁻¹
  unfold juice
  split
  · rename_i hp
    rw [ite_eq_left ⟨soft_plays r n hp, (r.mask _).1⟩]
    exact ⟨KC.I * ↑u, by rw [sub_self]; exact .zero, fun _ => rfl⟩
  exact ⟨1 + KC.I * ↑u, by rw [add_sub_cancel_right]; exact .one, fun _ => rfl⟩

private theorem tempered_peg (sec : l.1.Single) (e : ¬OnRail l)
    (h : Stripe w (j.a.line c l.1.point).ruling (0.09*b.d))
    (r : j.g.Range b.f (echoG l)) : k.model.Tempered c l := by
  have n : echoG l ≠ 0 := fun eq => e ⟨sec, sub_eq_zero.mp eq⟩
  let p := k.note c l
  have a : Whistle j c (echoG l) u p :=
    Classical.epsilon_spec ((k.shift c).whistle r n)
  have cost : σ = p - zeta b := ite_eq_right e
  have time : (w).rate = maxRate b := ite_eq_right e
  have fee : (w).fee = petalFee b := ite_eq_left ⟨sec,e⟩
  have tmp : p ≤ (w).rate := by rw [time]; exact a.bounds.2.trans (prices b).roof
  have pos := (zeta_bounds b).1
  have le : σ ≤ (w).rate := by rw [cost]; exact (sub_le_self _ pos.le).trans tmp
  have lo : 0.06*b.d ≤ σ := by rw [cost]; karith [a.bounds.1, zeta_bounds b]
  have nd : 0 ≤ 0.06*b.d := by karith [gaps b]
  have nr := nd.trans lo
  constructor
  · exact fun _ => lo
  · intro _ q m v
    rw [cost]
    intro lit
    let φ : KC →ₗ[K] KC := ⟨⟨conj, map_add _⟩, fun x y => by
      change conj (x • y) = x • conj y
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      exact congrArg (· * _) (KC.conj_ofK x)⟩
    refine ((a.strips v q (seats_sub m) lit).linear φ).congr fun z _ => ?_
    change conj (_ * _) = _
    rw [map_mul, pulse, KC.conj_phase, KC.phase_neg, starRingEnd_self_apply]
    rfl
  · exact fun ha => soft_of_strip (strip ha r) (a.exact_speed.price.mono (neg_le_neg tmp)) le
  · intro y _ paint _ D sub wide _ _ weight
    have tiny : 10003*(w).fee ≤ zeta b := by rw [fee]; karith [(prices b).pos, (prices b).peg]
    have spend : 10003*(w).fee ≤ 0.09*b.d := (le_add_of_nonneg_left nd).trans room
    have gap : σ + 10003*(w).fee ≤ p := by rw [cost]; karith [tiny]
    obtain ⟨pole, err, val⟩ := peg (k := k) (c := c) r n
    obtain ⟨small, fine⟩ := a.socket pole err
    exact h.tracks_socket (no_rail e) nr spend gap a.exact_speed.price
      (fun z _ => by rw [val]; exact small)
      (fun z _ => by rw [val]; exact fine.mono tiny)
      (brush paint r) sub (fun z m => (disc_anti nr).trans (wide z m)) weight

variable (k)

theorem tempered [Factory] [Wire] [TransferTheory] [FilterTheory]
    (g : Flash j.a c l.1) (sec : l.1.Single) :
    k.model.Tempered c l := by
  have h : Stripe w _ _ := (k.setpiece g).stripe k.rig g sec
  by_cases e : OnRail l
  · exact tempered_rail e h
  by_cases r : j.g.Range b.f (echoG l)
  · exact tempered_peg sec e h r
  · exact tempered_dark e r h.good

end

/-! ## Exposure tests -/

omit [Request] [Design] [Forecast] in
private theorem turn : ExactPrice 0 ((2 * K.pi)⁻¹) := by
  have p : ExactPrice 0 K.pi := .real Real.pi_pos.ne'
  simpa using (Weather.two.mul p).inv

section
include k

theorem test_strand (m : q ∈ Glass.patch) :
    Weather.test b (j.a.lensAt c) q (strand j c e q) =
      (2*K.pi)⁻¹ • j.a.bell c e.1 q := by
  let J := ((plate j c).jac q)ᵀ
  have u : IsUnit J.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose]
    exact (k.shift c).panel.det m
  change J *ᵥ ((2*K.pi)⁻¹ • (J⁻¹ *ᵥ j.a.bell c e.1 q)) = _
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ u, Matrix.one_mulVec]

variable [Wire]

private theorem door (r : Root s d c job e y) (h : b.ann.level d.2.2 ≤ 3*b.dial.Ldiam) :
    ¬e.Pole := by
  apply Wire.law.exclusive
  apply (k.exit r.sound).single r.toEntry r.ne
  have p := ((k.rig.lit_iff _).mp r.lit).2.2.pos (Floor.base_pos b)
  rw [abs_of_pos p]
  apply h.trans
  change 3 * (1e-14*b.δ^2) ≤ 1e-5*b.δ^2
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- A single exposure rate through all entries. -/
theorem focused (m : Anchor j c job e) :
    ∃ u ∈ Set.Icc (0.98 * reach b) (1.02 * reach b),
      ∀ ⦃s : Show j⦄, s.Sound → ∀ ⦃d job y q⦄, s.Entry d c job e y → j.Point c d q →
        Weather.Focused j.a d.2.2 (strand j c e q) u := by
  obtain ⟨n, _, hs, _, _, he⟩ := m
  obtain ⟨_, w⟩ := (k.root hs he n).heading k.rig
  refine ⟨_, w.speed, ?_⟩
  intro _ hs' _ _ _ _ he' point
  have g := point.stalls.1
  have r := k.root hs' he' n
  refine ⟨_, _, k.rig.lit c, g, point.screen, ?_⟩
  rw [k.test_strand g]
  exact r.carrier k.rig w g turn (k.door r)

omit k [Wire] in
private theorem ease {X v} {a a'} (h : Weather.Sharp b X v a) (p : a ≤ a') :
    Weather.Sharp b X v a' :=
  ⟨h.head.mono (neg_le_neg p), h.body.mono (by karith [p]), h.axial.mono (by karith [p]),
   fun g => (h.door g).mono (by karith [p])⟩

theorem tilt (r : Root s d c job e y) (point : j.Point c d q)
    {v : Knobs b.page} (p : Play job y 0 .knot v) :
    ∃ u, Weather.Tilted j.a d.2.2 (strand j c e q)
      (strand j c (Code.shift 0 .knot v e) q - strand j c e q) u (b.i 3) := by
  have m := point.stalls.1
  have dr := k.door r
  obtain ⟨x, w⟩ := r.heading k.rig
  have early (pole : e.Pole) (affects : v job ≠ 0) : job.date < 0 := by
    rcases p.kind affects with h | h
    · cases h
    cases h.2.1.symm.trans (r.star pole)
  refine ⟨Physics.speed b x, _, _, k.rig.lit c, m, point.screen, ?_⟩
  have eq (x y) : Weather.test b (j.a.lensAt c) q (x-y) =
      Weather.test b (j.a.lensAt c) q x - Weather.test b (j.a.lensAt c) q y :=
    Matrix.mulVec_sub ..
  rw [eq, k.test_strand m, k.test_strand m, ← smul_sub]
  have a := r.carrier k.rig w m turn dr
  exact ⟨a.1, a.2, ease (r.slope k.rig w p early m turn.price dr)
    (sub_le_sub_left (by eprice [b.yr.pos]) _)⟩

end

/-! ## The two kinds of scan

The wage-tag scan fits our through-shift clearance lemma:
if it's not trivial then all active nodes are dated no later
than the scan. And likewise for probes: only cut jobs can
be hit by the knot shear, and in their case youngness gives
support at date zero.
-/

abbrev snow (b : Book) := disc (-b.i 3) (0 : K)

structure ScanOK (job : Job b.page) (y : Slate b.page K)
    (τ : Date b.page) (i : Dot) (v : K → Knobs b.page) : Prop where
  hol : Hol v (snow b)
  plays (t) : t ∈ snow b → Play job y τ i (v t)

theorem snow_one (b : Book) : 1 ∈ snow b := by
  change High _ (1 - _)
  rw [sub_zero]
  exact Price.one.high (neg_lt_zero.mpr (gaps3 b).1)

private theorem snow_price {t} (m : t ∈ snow b) : Price (-b.i 3) t := by
  simpa using High.price m

omit [Zoom] in
private theorem root_date {m : Menu} (n : Node m) (h : n.kind ≠ .pair) :
    n.date = n.job.date := by
  rcases n with ⟨_, _, _, route⟩
  cases route
  · rfl
  · exact (h rfl).elim

include k

theorem fuse (r : Root s d c job e y) {f : Fuse b.page} (ready : f.Ready s) :
    ScanOK job y f.date .head f.bump where
  hol := by
    unfold Fuse.bump
    refine hol_pi_iff.mpr fun j => hol_pi_iff.mpr fun γ => ?_
    by_cases h : j = f.job ∧ γ = f.tag
    · simpa only [ite_eq_left h] using Hol.id
    · simp only [ite_eq_right h]
      exact .const _
  plays t m := by
    refine ⟨.inl rfl, ?_, ?_, fun _ => .inl rfl⟩
    · intro γ
      rw [Fuse.bump]
      split
      · exact snow_price m
      · exact .zero
    intro a
    have eq : job = f.job := by
      by_contra ne
      exact a (funext fun γ => ite_eq_right (fun h => ne h.1))
    refine (k.occupancy r.sound).cluster r.toEntry (nz r.toEntry r.ne) _ ?_
    intro p hp
    change p.node.date ≤ _
    have h := r.witness.hit hp
    by_cases pair : p.node.kind = .pair
    · rcases h.allows with star | ⟨_,cut⟩ | early
      · cases pair.symm.trans star
      · cases pair.symm.trans cut
      · exact Nat.le_of_lt_succ (early.trans_le ready.ahead)
    rw [root_date _ pair, h.job, eq]
    exact ready.order

theorem probe (r : Root s d c job e y) (o : s.Open d.2.2) (p : Shear b.page) :
    ScanOK job y 0 .knot p.bump where
  hol := by
    unfold Shear.bump
    refine hol_pi_iff.mpr fun j => hol_pi_iff.mpr fun γ => ?_
    by_cases h : γ = p.tag
    · simp only [ite_eq_left h]
      exact Hol.id.mul (.const _)
    · simp only [ite_eq_right h]; exact .const _
  plays t m := by
    have cut (a : p.bump t job ≠ 0) : ∃ x, job = .cut x := by
      by_contra! z
      apply a
      funext γ
      rw [Shear.bump, p.dir_of_not_cut z, mul_zero, ite_self]
      rfl
    refine ⟨.inr rfl, ?_, ?_, ?_⟩
    · have cheap : Price 0 (p.dir job) := by
        rcases p.dir_mem job with h | h | h <;> rw [h]
        · exact .zero
        · exact .one
        · exact Price.one.neg
      intro γ
      rw [Shear.bump]
      split
      · simpa only [add_zero] using (snow_price m).mul cheap
      · exact .zero
    · intro a
      obtain ⟨x, eq⟩ := cut a
      have g := k.occupancy r.sound
      refine g.cluster r.toEntry (nz r.toEntry r.ne) _ ?_
      intro v hv
      exact le_of_not_gt fun late => hv
        (g.young r.toEntry o v x ((r.witness.hit hv).job.trans eq) late)
    · intro a
      obtain ⟨_, eq⟩ := cut a
      rw [eq]
      exact .inr ⟨rfl, rfl, rfl⟩

theorem scan [Wire] [ArcTheory] [Factory] (r : Root s d c job e y)
    {τ : Date b.page} {i : Dot} {v : K → Knobs b.page}
    (ok : ScanOK job y τ i v) (m : q ∈ Glass.patch) :
    Hol (fun t => k.dimmer.cut c (Code.shift τ i (v t) e) q) (snow b) := by
  obtain ⟨x, z, tune⟩ := (r.focus k.rig).flash.tune
  have base := ok.plays _ mem_disc_self
  intro t arc maps
  have shape (a) (ha : a ∈ delta) := r.shift k.rig (ok.plays _ (maps ha))
  exact (arc_chip k.rig (fun a ha => (shape a ha).flash) (.const q) (fun _ _ => m)
    (arc_paper _ base.src e (ok.hol arc maps))
    (fun _ => base.law.single _ _) (fun _ => base.law.pole _ _)
    (fun _ ha => r.tune k.rig (ok.plays _ (maps ha)) tune)).congr (fun a ha =>
      (k.dimmer.full_chip (shape a ha)).symm)

end Fixture

end Physics
end

/-! ## Pixel arc test -/

section
namespace Fresnel

open ZoomCalc Place

variable [Request] [Design] [Forecast] [Zoom] {b : Book} {j : Jar b}

/-- Arc test for pixel fields under controlled axial swing. -/
def Sways (f : Fresnel j) : Prop :=
  ∀ {c job e}, Anchor j c job e →
  ∀ {q}, Arc q → (∀ t ∈ delta, q t ∈ Glass.patch) →
    (∀ t ∈ delta, Price (Weather.dust b)
      ((j.a.lensAt c).port (q t) 1 - (j.a.lensAt c).port (q 0) 1)) →
      Pixelwise (fun t => f.pixel c e (q t)) Arc

end Fresnel
end

/-! # Pixel fields -/

namespace Physics

open ZoomCalc Place T.Glide
variable [Request] [Design] [Forecast] [Zoom]
open scoped FastAdd ZoomCalc.Fast.Table ZoomCalc.Fast
variable {b : Book} {a : Atlas b} {j : Jar b}

open Pane Anchor
open scoped Matrix Classical

/-! ## Reading out the scalar entries -/

section
omit [Request] [Design] [Forecast]

private theorem arc_print {r : K → Trim} {d : K → Chip} (t : Arc r) (c : Arc d) :
    Pixelwise (fun a => printPixel (r a) (d a)) Arc where
  jac i j := (t.fst.fst.entry i j).ofK
  ijac i j := (t.fst.snd.entry i j).ofK
  scale := t.snd.fst.fst.ofK
  iscale := t.snd.fst.snd.ofK
  m i j := (c.fst.fst.fst.entry i j).ofK
  u i j := (c.fst.fst.snd.entry i j).ofK
  p' i := (c.fst.snd.fst.apply i).ofK
  v i := (c.fst.snd.snd.apply i).ofK
  iq := c.snd.fst.ofK
  h k := (c.snd.snd.snd.apply k).entry
  amp := .const _
  iamp := .const _
  b := .const _
  factor := t.snd.snd.ofK
  n1 := .mul (.const _) c.snd.snd.fst.ofK
  n2 := c.snd.snd.fst.ofK.pow 2

private theorem lift_print {A R : Type} [Reps A R] {r : A → Trim} {d : A → Chip} {U}
    (t : LiftsOn r U) (c : LiftsOn d U) :
    Pixelwise (fun a => printPixel (r a) (d a)) (fun f => LiftsOn f U) where
  jac i j := (t.fst.fst.entry i j).ofK
  ijac i j := (t.fst.snd.entry i j).ofK
  scale := t.snd.fst.fst.ofK
  iscale := t.snd.fst.snd.ofK
  m i j := (c.fst.fst.fst.entry i j).ofK
  u i j := (c.fst.fst.snd.entry i j).ofK
  p' i := (c.fst.snd.fst.apply i).ofK
  v i := (c.fst.snd.snd.apply i).ofK
  iq := c.snd.fst.ofK
  h k := (c.snd.snd.snd.apply k).entry
  amp := .const _
  iamp := .const _
  b := .const _
  factor := t.snd.snd.ofK
  n1 := .mul (.const _) c.snd.snd.fst.ofK
  n2 := c.snd.snd.fst.ofK.pow 2

private theorem price_print {r : Trim} {d : Chip} {p : ℝ} (hp : p ≤ 0)
    (t : Price p r) (d' : Price p d) (sq : Price p (d.freq ^ 2)) {f} (hf : PixelEntry f) :
    Price p (f (printPixel r d)) := by
  have o : Price p (1 : KC) := Price.one.mono hp
  cases hf with
  | jac i j => exact (t.1.1 i j).ofK
  | ijac i j => exact (t.1.2 i j).ofK
  | scale => exact t.2.1.1.ofK
  | iscale => exact t.2.1.2.ofK
  | m i j => exact (d'.1.1.1 i j).ofK
  | u i j => exact (d'.1.1.2 i j).ofK
  | p i => exact (d'.1.2.1 i).ofK
  | v i => exact (d'.1.2.2 i).ofK
  | iq => exact d'.2.1.ofK
  | h k i j => exact d'.2.2.2 k i j
  | amp => exact o
  | iamp => exact o
  | b => exact o.neg
  | factor => exact t.2.2.ofK
  | n1 => exact (ExactPrice.I.price.mul d'.2.2.1.ofK).mono (by rw [zero_add])
  | n2 =>
    change Price p ((d.freq : KC)^2)
    rw [← KC.ofK_pow]
    exact sq.ofK

end

namespace Fixture

variable (k : Fixture j) {c : j.a.Cell} {e : Code b.page K} {q : KV 4}

theorem full (g : Focus j.a c e) :
    k.model.pixel c e q = printPixel (trim j.a c q) (chip j.a c e q) :=
  congrArg (printPixel (trim j.a c q)) (k.dimmer.full_chip g)

variable [Factory]

theorem deck {q'} (m : q ∈ Glass.patch) (m' : q' ∈ Glass.patch)
    (eq : j.a.screen c q = j.a.screen c q') :
    k.model.pixel c e q = k.model.pixel c e q' := by
  have t := trim_deck k.rig.toRig m m' eq
  obtain ⟨_, _, rfl, _⟩ := k.rig.same_screen m m' eq
  simp only [model]
  exact congr (congrArg printPixel t) (k.dimmer.slide k.rig m _ _).symm

variable [Wire]

theorem lift [TransferTheory] [FilterTheory] :
    Pixelwise (fun p : j.a.Cell × Code b.page K × KV 4 => k.model.pixel p.1 p.2.1 p.2.2)
      (fun g => LiftsOn g {p | CartInt p.2.1 ∧ p.2.2 ∈ Glass.patch}) :=
  have p : Panels Prod.fst (fun p => p.2.2)
      {p : j.a.Cell × Code b.page K × KV 4 | CartInt p.2.1 ∧ p.2.2 ∈ Glass.patch} :=
    ⟨LiftsOn.id.fst, LiftsOn.id.snd.snd, fun _ m => m.2⟩
  lift_print (trim_lift k.rig.toRig p) (k.dimmer.lifting p k.rig LiftsOn.id.snd.fst (fun _ m => m.1))

theorem price :
    Pixelwise (k.model.pixel c e) (Raw.PriceOn Glass.patch (-10^3*b.d)) := by
  refine .of_entry fun f hf q m => ?_
  have t := trim_price (c := c) k.rig.toRig m
  have d := k.dimmer.cut_price (c := c) (e := e) k.rig m
  unfold clipFee at d
  refine price_print ?_ (t.mono ?_) (d.mono ?_) ((d.2.2.1.pow 2).mono ?_) hf
  all_goals karith [gaps b]

theorem pixel (g : Focus j.a c e) (l : Ticket b.page) (he : l.1 = e) :
    Set.EqOn (k.model.pixel c e) (k.model.box.window c l).pixel Glass.patch := by
  subst e
  intro q m
  exact (k.full g).trans ((k.refraction (l := l)).pixel k.rig g.flash m).symm

/-! ## Arc properties -/

variable [ArcTheory]

private theorem through (g : Focus j.a c e)
    {q : K → KV 4} (l : Arc q) (m : Set.MapsTo q delta Glass.patch)
    (t : Arc (fun x => trim j.a c (q x))) :
    Pixelwise (fun x => k.model.pixel c e (q x)) Arc := by
  simp only [k.full g]
  exact arc_print t (chip_hol k.rig g.flash l m)

theorem hol (g : Focus j.a c e) :
    Pixelwise (k.model.pixel c e) (fun g => ∀ q ∈ Glass.patch, Hol g (disc 0 q)) :=
  .of_entry fun _ hf _ m _ l n =>
    (k.through g l (fun _ h => patch_disc m (n h)) (trim_hol k.rig.toRig m l n)).entry hf

theorem sways [ElemTheory] (dawn : Weather.Dawn j.a) : k.model.Sways := by
  intro c job e a q l m p
  refine k.through (k.focus a) l (fun t => m t) (trim_arc k.rig.toRig l (fun t => m t) ?_)
  intro t ht
  exact ((p t ht).mul (unit_price k.rig.toRig)).mono (by karith [dawn.roll])

variable {s : Show j} {d : SeatPoint} {job : Job b.page} {y : Slate b.page K}

private theorem twirl (r : Root s d c job e y)
    {τ : Date b.page} {i : Dot} {v : K → Knobs b.page}
    (ok : ScanOK job y τ i v) (m : q ∈ Glass.patch) :
    Pixelwise (fun t => k.model.pixel c (Code.shift τ i (v t) e) q)
      (fun g => Hol g (snow b)) :=
  .of_entry fun _ hf _ l n =>
    (arc_print (.const (trim j.a c q)) (k.scan r ok m l n)).entry hf

theorem turns (r : Root s d c job e y) : k.model.Turn s d c e where
  fuse _ ready _ m := k.twirl r (k.fuse r ready) m
  probe o p :=
    have ok := k.probe r o p
    ⟨fun _ m => k.twirl r ok m, fun _ point => k.tilt r point (ok.plays _ (snow_one b))⟩

end Fixture

/-! ## Sign and rotation

Handle code negation jointly with rotation. On negation,
for virtual waves reverse momentum and gauge, for secular
reverse frequency. Thus even the imaginary inverse factor,
which uses frequency, transforms lawfully. No sign-invariance
of an extension cutoff is needed: we are using through anchors,
and if a code anchors then so does its negation.
-/

open scoped ComplexConjugate

section
omit [Request] [Design] [Forecast]
variable (φ : Rotate.Map) (sec : Prop)

def Trim.rotate (r : Trim) : Trim :=
  ((φ.iso.m * r.1.1, r.1.2 * φ.iso.mᵀ), r.2)

def eps : KC := if sec then 1 else bif φ.star then -1 else 1

def reflectVec (p : KV 4) := if sec then p else bif φ.star then -p else p
def reflectRate (n : K) := if sec then (bif φ.star then -n else n) else n

def Chip.reflect (d : Chip) : Chip :=
  ((d.1.1, reflectVec φ sec d.p, reflectVec φ sec d.v), d.iq, reflectRate φ sec d.freq, d.h)

theorem reflect_eq (d : Chip) :
    d.reflect φ sec = bif φ.star then d.flip sec else d := by
  simp only [Chip.reflect, reflectVec, reflectRate, Chip.flip]
  split <;> cases φ.star <;> rfl

theorem vec_sign (p : KV 4) :
    cv (reflectVec φ sec p) = eps φ sec • (φ.scalar ∘ cv p) := by
  rw [show φ.scalar ∘ cv p = cv p from funext fun _ => φ.scalar_ofK _]
  unfold eps reflectVec
  split
  · rw [one_smul]
  · cases φ.star
    · exact (one_smul ..).symm
    · change cv (-p) = (-1 : KC) • _
      rw [neg_one_smul]
      exact funext fun _ => KC.ofK_neg _

theorem rate_sign (n : K) :
    KC.I * reflectRate φ sec n = eps φ sec * φ.scalar (KC.I * n) := by
  rw [map_mul, φ.scalar_ofK, φ.scalar_apply, KC.conj_I]
  unfold eps reflectRate
  split <;> cases φ.star <;> simp

theorem rate_square (n : K) :
    (reflectRate φ sec n : KC)^2 = φ.scalar ((n : KC)^2) := by
  rw [map_pow, φ.scalar_ofK]
  unfold reflectRate
  split
  · cases φ.star
    · rfl
    · simp
  · rfl

private theorem map_cast (M) : cm M = (cm M).map φ.scalar :=
  Matrix.ext fun _ _ => (φ.scalar_ofK _).symm

theorem spin_print (r : Trim) (d : Chip) (real : ∀ k i j, conj (d.h k i j) = d.h k i j) :
    PixelSpin φ (eps φ sec) (printPixel r d)
      (printPixel (r.rotate φ) (d.reflect φ sec)) where
  jac := by
    change _ = _ * (cm _).map _
    rw [← map_cast]
    exact KC.cmat_mul _ _
  ijac := by
    change _ = (cm _).map _ * _
    rw [← map_cast]
    exact KC.cmat_mul _ _
  scale := (φ.scalar_ofK _).symm
  iscale := (φ.scalar_ofK _).symm
  m := map_cast _ _
  u := map_cast _ _
  p' := vec_sign _ _ _
  v := vec_sign _ _ _
  iq := (φ.scalar_ofK _).symm
  h k := by
    apply Matrix.ext
    intro i j
    change d.h k i j = φ.scalar (d.h k i j)
    rw [φ.scalar_apply, real]
    cases φ.star <;> rfl
  amp := (map_one _).symm
  iamp := (map_one _).symm
  b := by change -1 = φ.scalar (-1); rw [map_neg, map_one]
  factor := (φ.scalar_ofK _).symm
  n1 := rate_sign _ _ _
  n2 := rate_square _ _ _

end

namespace Fixture

variable [Factory] (k : Fixture j) {c : j.a.Cell} {job : Job b.page} {e : Code b.page K} {q : KV 4}

include k in
private theorem axis (m : q ∈ Glass.patch) (t z : K) (φ : Rotate.Map)
    (jac : (plate j c).jac (slide t z q) = φ.iso.m * (plate j c).jac q)
    (det : φ.iso.m.det = 1) :
    trim j.a c (slide t z q) = (trim j.a c q).rotate φ := by
  change (panel j.a c).jac _ = _ * (panel j.a c).jac _ at jac
  simp only [Trim.rotate, trim, jac, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv φ.iso.orth,
    Matrix.det_mul, det, one_mul, vol_slide k.rig.toRig m]

omit [Factory] in
private theorem mirror (a : Anchor j c job e) (s : Bool) :
    Anchor j c job (bif s then -e else e) := by
  cases s
  · exact a
  obtain ⟨n, _, h, _, _, u⟩ := a
  exact ⟨neg_ne_zero.mpr n, _, h, _, _, u.neg⟩

variable [Wire]

theorem spin (a : Anchor j c job e) (m : q ∈ Glass.patch) (t z : K) (φ : Rotate.Map)
    (jac : (plate j c).jac (slide t z q) = φ.iso.m * (plate j c).jac q)
    (det : φ.iso.m.det = 1) :
    PixelSpin φ (eps φ e.Single) (k.model.pixel c e q)
      (k.model.pixel c (bif φ.star then -e else e) (slide t z q)) := by
  have eq : chip j.a c (bif φ.star then -e else e) (slide t z q) =
      (chip j.a c e q).reflect φ e.Single := by
    rw [chip_slide k.rig _ m, reflect_eq]
    cases φ.star
    · rfl
    exact chip_neg ..
  rw [k.full (k.focus a), k.full (k.focus (mirror a _)), k.axis m t z φ jac det, eq]
  exact spin_print _ _ _ _ (chip_real _ _ _ _)

/-! ## Conclusion -/

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]

theorem appears (a : Anchor j c job e) : k.model.Appears c e := by
  have g := k.focus a
  exact {
    ready := by intro l h; subst e; exact k.ready g.flash
    speed := by intro l h; subst e; exact k.speed g.flash
    pixel := k.pixel g
    hol := k.hol g
    price := k.price
    spin := fun _ m => k.spin a m
    focus := k.focused a
    tempered := by intro sec l _ h; subst e; exact k.tempered g.flash sec
  }

theorem success : k.model.Ready where
  west := k.lifts
  soft c h := ((k.shift c).mask h).ne_zero
  schedule := k.valid
  taper := k.taper
  juice _ _ _ := rfl
  fee := rfl
  lifts := k.lift
  deck _ _ _ _ _ := k.deck
  plate _ := ink k.rig.toRig _
  appears _ _ _ := k.appears
  turn _ hs _ _ _ _ _ h n := k.turns (k.root hs h n)

end Fixture

variable [Size] [Socket] [Factory] [Wire] [ArcTheory]
  [ElemTheory] [TransferTheory] [FilterTheory]
  [Geo.OrthoTheory] [Geo.MeridianTheory] [Geo.StaffTheory]
  [Touch.Battery] [FrameTheory] [G.Head.Flute]
  [Elastic.Symbol.Boards] [Elastic.Symbol.Quill] [Elastic.Symbol.Wicket] [Elastic.Ingot]
  [Geo.Camera] [Pen.Press] [G.Heads]

/-- The optics required locally (in windows), assuming the earlier
Guide, weather hypotheses and calendar results. -/
theorem fresnel {i z r j} (g : Guide i z r j) (w : Weather.Dawn j.a) (f : j.Fanfare) :
    ∃ F : Fresnel j, F.Ready ∧ F.Sways :=
  let ⟨k⟩ := fixture g w f
  ⟨k.model, k.success, k.sways w⟩

end Physics

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
