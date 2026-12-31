module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Exit.Issue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.LabTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Receipt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.SpineAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.UriChandelier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GlideTrips
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnAppraiserLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnLaw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.ExitMask
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Posterior
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.UriRegister

/-!
# Day's ledger at a positive step

ADS dann and Geons F.D9 (positive choke steps). Proof of the
receipt, estimating in particular the actual optical payment through
a choke.

From actual pages to shadows and packets (collective description
of the interior chamber solve), and back. Main assembly:
`Day.receipt`.

* Initiate a bank of prices.
* Put the audit argument to work. The `Play` hypothesis from that
  argument has three main ingredients:
  - Effective equations (by replay).
  - Fresh linear agreements/estimates (Spine).
  - Kiln predictions at trial packets.
* Realize commands: setting gauge and paying for debt; combine
  with optical programming. Get both gauge matches for comparison.
* Close: compare prices on the chamber solve, the shadow page and
  the actual page. Last choke also uses Exit here.

After the argument, we collect the components of a working `Day`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
namespace Posterior
open scoped Cash
open ZoomCalc Place Engine Engine.Kiln

open scoped Classical Engine.ArrayFast
attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book}

variable [E.Size] [Socket]

variable {o : Office b} {j : ℕ}

/-! ## Using a positive step -/

section
variable (o : Office b) (z : Slip) (Y₀ : Page b) (j : ℕ)

/-- A working day. -/
structure Day : Prop extends Counting o j where
  gantry : Gantry o z Y₀
  frost : Frost o Y₀
  station : Station o z (late j)
  window : Window o j
  prism : Prism o j
  inside : Interior o j
  thermal : Thermal o (matinee o j) .warm (.mac none)

/-- Actual record ready for this step. -/
structure Open (Y : Page b) : Prop extends Valid o z Y₀ (late j) Y where
  moving : OnBeat b Y
  real : Whole b Y

/-- Retained packet of the shadow. -/
abbrev image (Y : Page b) := face o j (shadow o Y)

/-- What we'll carry forward as we step through the chokes. -/
abbrev Deposit (Y : Page b) := Cache o j (image o j Y)

end

variable {z : Slip} {Y₀ Y Y' : Page b}

section
omit [Socket]
theorem wage_run (s : Shift o.a j) : Running b (late j) :=
  ⟨Age.wage_valid s.pos s.bound _, nofun⟩

theorem within_reverse {D} (h : Within D (Y - Y')) : Within D (Y' - Y) :=
  ⟨fun _ _ i => sub_eq_zero.mpr (sub_eq_zero.mp (h.1 _ _ i)).symm,
    fun _ _ i => sub_eq_zero.mpr (sub_eq_zero.mp (h.2 _ _ i)).symm⟩

theorem beat_empty (b : Book) : OnBeat b 0 :=
  ⟨fun _ _ _ _ _ _ => (map_zero _).symm, fun _ _ _ _ _ _ _ _ _ => (map_zero _).symm⟩

theorem whole_empty (b : Book) : Whole b 0 :=
  ⟨fun _ _ _ _ => star_zero _, fun _ _ _ _ => star_zero _⟩

end

namespace Day
variable (d : Day o z Y₀ j)
include d

section
variable [Axis.Theory] (h : Open o z Y₀ j Y)
include h

theorem gauze : Gauze o j (shadow o Y) :=
  let s := d.station.shadow_stroke h.toLegal
  d.prism.gauze s.legal (s.moves h.moving (beat_empty b)) (s.real h.real (whole_empty b))

theorem warpShadow : Warp o j (shadow o Y) (warp o j (shadow o Y)) :=
  let g := d.gauze h
  ⟨g.legal, through_iff.mpr (d.gantry.bare (wage_run d.toShift) rfl h.toValid),
    g.weft, d.warp_awning⟩

variable [FourierTheory]

/-- Initialize using the precision at the start: paid close
to a colder record (with enough price even after shadowing). -/
theorem initial (e : j = 1) (p : Price (dawnPay b) (Y - Y₀)) :
    Deposit o j Y :=
  have hi : (b.page.v 233.6 : ℝ) ≤ Rung.fee b.page (dusk b) := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < Rung.order by eprice [])
    refine le_trans ?_ (Rung.top_le b.page)
    eprice []
  let g := d.gauze h
  d.frost.cache (total_liftable d.prism.forge g.legal) d.window g
    (((d.station.shadow_price h.toLegal).mono (by step_cash b [hi])).sub_trans p)
    e

theorem incoming (p : Deposit o j Y) (y : Within {X | Age.Admit b j X} (Y - Y₀)) :
    Incoming o j Y (shadow o Y) := by
  have g := d.prism.gauze h.toLegal h.moving h.real
  refine ⟨g, d.gauze h, p,
    within_reverse ((d.station.shadow_early h.toLegal).mono (Set.compl_subset_compl.mpr ?_)),
    (d.station.shadow_price h.toLegal).sub_symm.mono ?_,
    d.frost.icebox (total_liftable d.prism.forge g.legal) d.window g y⟩

  · intro X x
    have t := (d.earlier_gap j (by linarith only [d.plenty])).lt
    exact (x.elim (fun k => (d.on_notch k).2) d.off_zero).trans_left t.le
  · step_cash b [(Rung.fee_strictMono b.page).monotone d.bound, Rung.seed_le b.page j]

end

/-- Setting the gauge. Other launch commands add to this one. -/
theorem token {D : Date b.page} (e : D.val = j) {q} (l : RequestLine o j q) :
    Token o D (q.split.1, 0) := by
  subst j
  have m := d.mean.closed l.cabin
  have p := d.mean.price l.cabin l.price
  have a := d.mean.only l.cabin l.range
  have t := d.mean.patch l.toPatch
  refine {
    cmd := ⟨m.has, fun _ X => m.symm _ (0, X), d.station.zero.wave,
      fun _ X => (p _ (0, X)).mono (by step_cash b [Rung.seed_le b.page D.val]), .zero⟩
    moving := ⟨?_, (beat_empty b).2⟩
    real := ⟨fun v X i k => congrFun (congrFun (congrFun (congrFun t.real v) (0, X)) i) k,
      (whole_empty b).2⟩
    clean := d.station.clean_zero
    within := ⟨fun _ X k => a _ (0, X) k, fun _ _ _ => rfl⟩
  }
  intro _ _ _ j X i
  exact m.move j (rfl : (0 : Clock (Knobs b)) = 0) i

theorem shadow_match (h : Open o z Y₀ j Y) :
    Within (zone o j) (shadow o Y - Y) ∧
      ∃ f, Balance o (late j) ((shadow o Y).1 - Y.1) f := by
  have v := (d.station.shadow_stroke h.toLegal).balance
  rw [Prod.fst_zero, sub_zero] at v
  refine ⟨(d.station.shadow_early h.toLegal).mono ?_, _, v⟩
  intro X i
  exact Fuzzy.of_le ((le_of_not_ge fun k => i (.of_le k)).trans
    (d.earlier_gap _ (by linarith only [d.plenty])).lt.le)

/-- After an edit, the new shadow can be compared either to
the old record or to its shadow: both respect the gauge command
and both increments are supported late in the chamber
(in fact without restricting angles). -/
theorem paired (h : Open o z Y₀ j Y) (h' : Open o z Y₀ j Y')
    (border : Border b (j - 0.13) (Age.α b (j + 0.25)))
    {X : Page b} {q : Packet b.page}
    (c : Command o (late j) X) (w : Within (Frame o j) X)
    (g : X.1 = q.split.1)
    (e : Y' = update o .wall Y X) :
    Match o j Y (shadow o Y') q ∧ Match o j (shadow o Y) (shadow o Y') q := by
  obtain ⟨i, _, p⟩ := d.shadow_match h'
  have u := d.station.wall.stroke .full .full h.toLegal c
  have k := d.station.wall.support h.toLegal c border w
  subst Y'
  have v := i.sub_trans (k.mono d.frame_zone)
  have s := d.station.balance_add p u.balance
  rw [g, ← add_sub_assoc, sub_add_sub_cancel] at s
  refine ⟨⟨v, (d.station.balance_fix s).1⟩, ?_⟩
  obtain ⟨i₀, _, p₀⟩ := d.shadow_match h
  have t := d.station.balance_sub s p₀
  rw [sub_right_comm, sub_sub_sub_cancel_right] at t
  exact ⟨v.sub_trans (within_reverse i₀), (d.station.balance_fix t).1⟩

variable [Axis.Theory] [RawTheory] [GraftTheory] [BoilerTheory] [AfterTheory]

theorem coatLift {l Y} (h : Legal o (late j) Y) :
    Liftable (coat o .wall l Y) :=
  let f := d.station.wall.forge
  (f.paid h l l).wave.has.lifts_uncurry (f.lit l).full.stable

/-- Fresh launch agreement is read on the actual page;
we can afford the change to shadow. -/
theorem prints (h : Open o z Y₀ j Y) {charge : Packet b.page}
    (p : ∀ x l, CartInt l → channel l.1 ∈ Kin.fresh j →
      Packet.seats (coat o .wall .full Y - charge) x l = 0) :
    Prints o j (shadow o Y) charge := by
  refine ⟨_, (d.station.shadow_coat h.toLegal).mono ?_,
    (d.coatLift (d.gauze h).legal).sub (d.coatLift h.toLegal), ?_⟩
  · step_cash b [Rung.seed_le b.page (dusk b)]
  · rwa [sub_sub_sub_cancel_left]

end Day

/-! ## Using fresh grants -/

namespace Day

theorem captain {x} (h : Incumbent o j x) :
    Captain o (late j) x :=
  ⟨⟨h.cabin, h.met, h.tt, h.host⟩, h.off, h.crop, h.price.mono (by step_cash b [])⟩

section
variable {a : Packet b.page} {t : Stars o.a} {esc : Escrow o.a}
variable (l : Kiln.Launch o j a t esc)
include l

theorem primary :
    Skein o j (wakeFee b j) (premiere o j a t esc) :=
  ⟨⟨⟨⟨l.hp.cabin, l.hp.met⟩, l.hp.tt⟩, l.hp_real⟩, l.hp_price.mono (by step_cash b [])⟩

theorem investment :
    Skein o j (rent b j (-0.65)) (invest o j esc) :=
  ⟨⟨⟨⟨l.debt.cabin, l.debt.met⟩, l.debt.tt⟩, l.debt_real⟩,
    l.debt_price.mono (by step_cash b [Rung.seed_le b.page j])⟩

theorem choke : Only {X | Age.Choke o.a j X} (invest o j esc) :=
  fun _ _ i => of_not_not fun n => i (l.debt_choke n)

/-- Pay for the predicted compact debt k by a launch.
It can join the program without disturbing further reserves. -/
theorem interest {D : Date b.page} (e : D.val = j) (sp : Spine o j) :
    let k := invest o j esc
    Token o D (0, debt o k) ∧ (k = 0 → debt o k = 0) ∧
    ∀ p u, CartInt u → Packet.seats (debt o k) p u ≠ 0 →
      channel u.1 ∈ Kin.weak (j + 1) :=
  let h := investment l
  sp.interest e h.toYarn l.debt_next h.real h.price (choke l)

end

variable [Axis.Theory] [RawTheory] [GraftTheory] [BoilerTheory] [AfterTheory]
variable [Geo.PostTheory] [ElemTheory]

/-- With fresh seats accounted for, put together the comparison
ingredients. -/
theorem play (d : Day o z Y₀ j) (sp : Spine o j) (v : Appraisal o)
    (h : Open o z Y₀ j Y) {a t esc}
    (g : Grant o j a t esc)
    (clean : Clean o (o.seed (spark o j t esc)))
    (seats : ∀ p l, CartInt l → channel l.1 ∈ Kin.fresh j →
      Packet.seats (coat o .wall .full Y -
        (o.seed (spark o j t esc) + debt o (invest o j esc))) p l = 0) :
    Play o j (image o j Y) a (premiere o j a t esc) (invest o j esc)
      (gross o j a esc) (feeZ b (bids o j a t)) ∧
    Replay o (shadow o Y) (belt o.a j (coreTime j)) (image o j Y) := by
  have r := d.warpShadow h
  -- Effective equations.
  obtain ⟨f, n⟩ := d.prism.receipt r (sp.smoke r) (d.gauze h) d.toScale d.window d.inside
  -- Fresh spine: use also that face agrees in fresh slots.
  obtain ⟨p, q, s⟩ := sp.fresh g r clean (d.prints h seats)
  have e := d.face_guests r.weft.cabin
  have l := v.launch g
  refine ⟨⟨⟨f, ⟨g.inc, g.erase⟩, primary l, l.hp.kin, l.hp_off,
    (investment l).cut (by step_cash b [Rung.seed_le b.page j]),
    l.debt.kin, l.debt_off, choke l, p, ?_, ?_⟩, ?_⟩, n⟩
  · rw [image, e]
    exact q
  · rw [freshOff, image, e]
    exact s
  -- Kiln predictions.
  intro u w h
  have a := v.predict ⟨g, captain h.clean,
    ⟨h.guest.cabin, h.guest.met, h.guest.tt, h.fresh⟩, h.axial, h.near, h.near_guest⟩
  refine ⟨a.host, a.fresh, fun p hp k => ?_⟩
  have e : feeZ b (ticket o 0) k p = 0 :=
    (feeZ_congr (G := 0) hp (fun _ hp => d.thermal.ticket_nominal hp k)).trans
      (by rw [feeZ_zero]; rfl)
  have w := a.ticket hp k
  rw [feeZ_sub, feeZ_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, e, sub_zero] at w
  exact w

end Day

section
omit [E.Size] [Socket]
/-! ## Coverage of receipts and exit -/

namespace Cover

variable {a : Atlas b} {j : ℕ} (s : Shift a j)
include s

theorem curb : Step.curb b (j + 1) ≤ Exit.startBar b := by
  rw [Exit.bar_near]
  exact (near_gap b (usher_pos b (by linarith only [s.dawn]))
    ((usher_max b s.dusk).trans_lt (by norm_num))).lt.le

theorem sheet {X : K4} (lo : Fuzzy (Exit.startBar b) (b.ann.level X))
    (hi : X ∈ rail a (j - 0.15)) (k : b.dial.Admit b.ann 605 X) :
    X ∈ desk a j true := by
  have x : X ∈ row a (j + 1) (j - 0.15) := by
    rw [s.row_block (by linarith only [s.dawn])]
    refine ⟨lo.trans_left (curb s), hi, k.mono b.yr.nextScale.Δ_pos.le ?_⟩
    rw [← map_ofNat K.real 605]
    exact K.real_strictMono.monotone ((lintel_max b s.dusk).trans (by norm_num))
  exact ⟨s.hall_atrium x.1, s.rail_anti (by linarith only) hi⟩

theorem exit : Exit.bar b ⊆ afterCut a j := by
  have e := s.near_day (b := b) (by norm_num : (0 : ℝ) < 11) s.plenty
  rw [← Exit.outer_near] at e
  intro X k
  have r : X ∈ rail a (j + 1) := k.2.1.trans_right e.lt.le
  exact ⟨sheet s k.1 (s.rail_anti (by linarith only) r) k.2.2,
    s.fade (lt_add_one _) s.plenty r⟩

end Cover

/-- Receipt region: in the desk, and up to the exit balcony it's
where we have a good shadow comparison. -/
theorem Cover.draw {a : Atlas b} {d : Date b.page} (s : Shift a d.val)
    {p} (k : draw a d p) :
    Walk b p ∧ b.ann.pocketChart p ∈ desk a d.val true ∧
      (b.ann.pocketChart p ∈ earlier b ∨ (d.val = dusk b ∧ Exit.balcony b p)) := by
  have g := s.earlier_gap (d.val + 1.04) (by
    have : (d.val : ℝ) ≤ dusk b := Nat.cast_le.mpr s.bound
    change _ < (dusk b : ℝ) + 2
    linarith only [this])
  have a₀ : Exit.startLane b ≤ Step.trimLine a d := by
    unfold Step.trimLine
    split
    · exact ((Exit.lane_porch b).trans ((Exit.porch_end b).trans g)).lt.le
    rfl
  have lo := k.1.trans_left a₀
  have m := Band.span (Exit.bar_lane b).right (s.floor_day
    (by change _ < dayMax b; linarith only [s.plenty])).right lo k.2.1
  have hi := m.earn.price
  have e := s.chart_level hi
  refine ⟨⟨k.2.2.mono b.yr.nextScale.Δ_pos.le (by norm_num), m.cost.price⟩,
    sheet s (e.symm ▸ lo.trans_left (Exit.bar_lane b).lt.le) ?_ ?_, ?_⟩
  · unfold rail; rw [Set.mem_ofPred, e]; exact k.2.1
  · exact (Dial.admit_pocket s.regular (s.pocket hi)).mpr
      (k.2.2.mono b.yr.nextScale.Δ_pos.le (by norm_num))
  unfold earlier
  rw [Set.mem_ofPred, e]
  rcases le_total (10 * b.dial.Odiam) (p 2) with l | l
  · exact .inl (.of_le l)
  · refine .inr ⟨?_, lo, .of_le l, k.2.2⟩
    apply le_antisymm s.bound
    by_contra! h
    have k := k.1
    rw [trimLine, ite_eq_left h] at k
    exact g.disjoint k (.of_le l)

end

/-! ## From replay to receipt -/

theorem thread_kindling {x} (h : Thread o j x) : Kindling b (Room o j) x :=
  ⟨h.met, h.price.mono (by step_cash b [])⟩

namespace Day
variable [Axis.Theory] [BoilerTheory] (d : Day o z Y₀ j)
variable {x : Packet b.page} (m : Thread o j x)
include d m

theorem seen {D} (h : Legal o (late j) Y)
    (r : Replay o Y D x) {p} (hp : Walk b p) (i : b.ann.pocketChart p ∈ D) (a) :
    Price (rent b j 0.33) (axis o .bare Y a p - sight b (bake o.rig x).J a p) := by
  let q := d.thermal.quiver
  let l := d.thermal.lit
  have f : Tuned b (out o .bare Y).J := by
    rw [as_finish (.mac none)]
    exact q.tune l.warm (d.prism.forge.done h .bare)
  have t : Tuned b (bake o.rig x).J := by
    change Tuned b ((o.rig.furnace (.mac none)).solve .bare (shard o x)).J
    rw [Furnace.solve_finish]
    exact q.tune l.warm (l.solve_done (d.prism.logs m))
  exact (q.lip f t hp (fun z hz e => (r.cone a z hz (e.symm ▸ i)).sub_symm)).mono
    (by step_cash b [(Rung.fee_strictMono b.page).monotone d.bound, Rung.seed_le b.page j])

/-- Given control on the axial variation *caused* by shadowing,
convert the collection on a chamber replay into an actual receipt. -/
theorem billed [IntegrationTheory] [GenericTheory] (h : Open o z Y₀ j Y)
    (r : Replay o (shadow o Y) (belt o.a j (coreTime j)) x)
    {bill} (c : Collection o j x bill)
    {w} (f : Fletch b w (axis o .full Y)) (g : Pan b (axis o .full Y))
    {p} (hp : Walk b p) (i : b.ann.pocketChart p ∈ desk o.a j true)
    (toll : ∀ a k,
      let Δ := axis o .full Y - axis o .bare (shadow o Y)
      Price (rent b j 0.33) (Δ (a + Pi.single 1 k) p - Δ a p))
    (v) :
    Price (rent b j 0.33) (beam o .full Y v p - bill v p) := by
  have a := thread_kindling m
  have e := d.seen m (d.gauze h).legal r hp (Shift.desk_core i)
  refine (price_feeZ_restJet_sub f (d.thermal.pour a).fletch g (d.thermal.pan a m.cabin.move)
    hp ?_ v).sub_trans (c.cone hp (d.desk_lobby i) v)
  intro a k
  let v := a + Pi.single 1 k
  have t := (toll a k).add ((e v).sub (e a))
  simp only [Pi.sub_apply] at t
  rwa [← add_sub_add_comm, sub_add_sub_cancel, sub_add_sub_cancel] at t

end Day

/-! ## Closing a collection -/

namespace Day

omit [Socket] in
theorem peak_bound (h : Fees o z) : backlog b ≤ peak z := by
  have w : 0 ≤ o.oracle.w := by rw [h.width]; exact mul_nonneg (d_pos b).le (Nat.cast_nonneg _)
  obtain ⟨a, b', c, d, _⟩ := h.chart
  linarith only [w, a, b', c, d, h.backlog_le]

/-- Prices suffice also for Exit. -/
theorem exit (d : Day o z Y₀ j) (h : Open o z Y₀ j Y) {x bill}
    (g : Fired o j x) (r : Replay o (shadow o Y) (belt o.a j (coreTime j)) x)
    (c : Collection o j x bill) (e : j = dusk b) :
    Exit.Input o Y x := by
  subst j
  have host := d.cleared g.toYarn c.harvest
  refine ⟨h.toLegal, g.cabin, g.met, d.yarn_ret g.toYarn,
    g.price.mono (by step_cash b []),
    fun i => host.weaken ?_ _ (Cover.exit d.toShift i),
    fun i => c.harvest.total.weaken ?_ _ (Cover.exit d.toShift i),
    fun i => r.fit.weaken ?_ _ (Shift.desk_core (Cover.exit d.toShift i).1)⟩
  all_goals step_cash b [Rung.seed_le b.page (dusk b)]

variable [Axis.Theory] [BoilerTheory] [IntegrationTheory] [GenericTheory]

/-- On the receipt region: good payment, using the exit
comparison too on the last step. -/
theorem collected {D : Date b.page} (d : Day o z Y₀ D.val) (h : Open o z Y₀ D.val Y)
    {x bill}
    (g : Fired o D.val x)
    (r : Replay o (shadow o Y) (belt o.a D.val (coreTime D.val)) x)
    (c : Collection o D.val x bill)
    (f : Fees o z) (l : Launch o z Y₀)
    (sonar : ∀ {e}, Running b e → Sonar o e)
    (pass : D.val = dusk b → Exit.Pass z o Y)
    {p} (k : draw o.a D p) (v) :
    Price (rent b D.val 0.318)
      ((beam o .full Y - beam o .full Y₀) v p - bill v p) := by
  obtain ⟨hp, i, t⟩ := Cover.draw d.toShift k
  have a := sonar opening_cut
  have s := sonar (wage_run d.toShift)
  have h₀ := (d.gantry.valid opening_cut.1 rfl).toLegal
  have lo : rent b D.val 0.33 ≤ backlog b := by
    step_cash b [(Rung.fee_strictMono b.page).monotone d.bound, Rung.seed_le b.page D.val]
  have fund : b.ann.pocketChart p ∈ fund o.a :=
    d.wrap_fund (d.awning_wrap (d.core_awning (d.belt_span (Shift.desk_core i))))
  -- Fee on the baseline itself is negligible here.
  have base : Price (rent b D.val 0.33) (beam o .full Y₀ v p) :=
    (price_feeZ_restJet (a.fletch _ h₀) (a.pan _ h₀ d.gantry.moves) hp (l.point hp fund _)).mono
      (lo.trans (peak_bound f))
  have y : Thread o D.val x := g.toSkein.cut (by step_cash b [])
  rw [Pi.sub_apply, Pi.sub_apply, sub_right_comm]
  refine ((d.billed y h r c (s.fletch _ h.toLegal) (s.pan _ h.toLegal h.moving)
    hp i ?_ v).sub base).mono (by step_cash b [Rung.seed_le b.page D.val])
  intro u w
  rcases t with k | ⟨e, k⟩
  · have z := s.shadow h.toLegal _ hp k
    exact ((z _).sub (z _)).mono lo
  · refine ((pass e).toll _ k u w).mono ?_
    rw [e]
    step_cash b [Rung.seed_le b.page (dusk b)]

variable [Charter] [LabTheory] [Exit.Theory] [Geo.PostTheory] [ElemTheory]
variable {i : G.Issue} {o : Office (volume i)} {D : Date (volume i).page} {s bat k}

theorem close (d : Day o z (plate o k) D.val)
    (m : Mooring i z o s bat k) {Y} (h : Open o z (plate o k) D.val Y)
    (g : Fired o D.val (image o D.val Y))
    (r : Replay o (shadow o Y) (belt o.a D.val (coreTime D.val)) (image o D.val Y))
    {bill} (c : Collection o D.val (image o D.val Y) bill) :
    (∀ D', later D = some D' → Deposit o D'.val Y) ∧
    (later D = none → Ark.Porch z o (total Y)) ∧
    ∀ p, draw o.a D p → ∀ v,
      Price (rent (volume i) D.val 0.318)
        ((beam o .full Y - beam o .full (plate o k)) v p - bill v p) := by
  have pass := fun e => Exit.leave m.toBadge (d.exit h g r c e)
  refine ⟨?_, fun e => (pass (dated_last e)).entry,
    fun _ => d.collected h g r c m.yard.fees m.launch m.sonar pass⟩
  intro D' e
  rw [later_val e]
  have s : Shift o.a (D.val + 1) := ⟨d.toShelter, Nat.succ_pos _, later_val e ▸ date_le D'⟩
  exact d.refresh (s.outfit d.frames) g.toYarn c.harvest

end Day

/-! ## Receipt -/

namespace Day

theorem sum {D : Date b.page} (d : Day o z Y₀ D.val)
    {X Y} (h : Token o D X) (k : Token o D Y) : Token o D (X + Y) :=
  ⟨h.cmd.add k.cmd d.station.wall.forge, h.moving.add k.moving, h.real.add k.real,
    h.clean.add k.clean, h.within.add k.within⟩

variable [Charter] [LabTheory] {i : G.Issue} {o : Office (volume i)} {s bat k}
variable (m : Mooring i z o s bat k)
include m

theorem opens (d : Day o z (plate o k) j)
    {Y} (h : Valid o z (plate o k) (Age.dawn j) Y)
    (b : OnBeat _ Y) (w : Whole _ Y) : Open o z (plate o k) j Y :=
  have r : Running _ (Age.dawn j) := ⟨Age.dawn_valid d.pos (Nat.le_succ_of_le d.bound), nofun⟩
  ⟨h.enlarge ((m.daily r).widens (Age.dawn_wage _ _) (wage_run d.toShift) (.inl rfl)), b, w⟩

variable [Axis.Theory] [RawTheory] [GraftTheory] [BoilerTheory] [AfterTheory]
variable [FourierTheory] [Geo.PostTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable [Exit.Theory] [ChandelierTheory]

/-- Making the step. We can exhibit a command that can be
supplemented for optical programming, with a receipt for what
will be achieved by the full edit. -/
theorem receipt (v : Appraisal o)
    (days : ∀ D : Date (volume i).page, 0 < D.val →
      Day o z (plate o k) D.val ∧ Spine o D.val) :
    Vaulted o s z (plate o k) (fun D => Deposit o D.val) := by
  constructor
  · intro D Y e y b w p
    have d := (days D (by rw [e]; decide)).1
    rw [← e] at y
    exact d.initial (d.opens m y b w) e p

  -- Old record.
  intro D Y A pos y b w touch cache ready price fresh
  obtain ⟨d, sp⟩ := days D pos
  have h := d.opens m y b w
  have n := d.incoming h cache touch
  have full := d.inheritance n

  -- Given also the incoming fresh launch specification,
  -- get one play (with no transactions).
  obtain ⟨B, c⟩ := ChandelierTheory.create m.toBadge m.stable pos
    full.toIncumbent full.erase ready price fresh
  obtain ⟨t, grant, clean, p⟩ := c.old
  obtain ⟨_, _, k₀, r₀⟩ := v.empty pos d.bound full.toIncumbent
  have e₀ := (interest (D := D) (v.launch grant) rfl sp).2.1 k₀
  obtain ⟨play, _⟩ := d.play sp v h grant clean (by rw [e₀, add_zero]; exact p)
  rw [r₀] at play

  -- Thus we can get the offer, and prepare our command.
  -- Three terms: gauge; debt; ignition.
  obtain ⟨q, esc, offer⟩ := d.offer n rfl play
  obtain ⟨debit, _, dest⟩ :=
    interest (D := D) (v.launch { grant with cleared := offer.cleared }) rfl sp
  have base := d.sum (d.token (D := D) rfl offer.request) (d.sum debit (c.token offer.cleared))
  simp only [Prod.mk_add_mk, zero_add, add_zero] at base
  refine ⟨_, _, base, c.fair, ?_⟩

  -- Supplement this command (with candles). Conditional on
  -- validity, compare the resulting record to the old one.
  intro F G hf hg X' Y' token y b w
  have h' : Open o _ _ D.val Y' := ⟨y, b, w⟩
  obtain ⟨e, e'⟩ := d.paired h h' (wedge_border D) token.cmd token.within
    (show X'.1 = q.split.1 from add_zero _) rfl
  obtain ⟨next, t, grant, clean, p, pay⟩ := c.update (y := Y') offer.cleared hf hg dest
    (d.station.wall.stroke .full .full h.toLegal token.cmd).clad
  -- With a new play we can settle the offer.
  obtain ⟨play, r⟩ := d.play sp v h' grant clean p
  obtain ⟨bank, exit, price⟩ := d.close m h' play.actual r
    (offer.promise (d.gauze h') e e' play)
  refine ⟨fun _ l => ⟨bank _ l, next _ l⟩, exit, fun u p hp => ?_⟩
  rw [← pay u p hp]
  exact price p hp u

end Day

/-! ## Setting up the day -/

/-! ## Normal gauge respects violation projection on means -/

omit [E.Size] [Socket] [Request] [Design] [Forecast] in
theorem drift {w} {f : Air → MF} (h : UniformZ w (Function.uncurry f)) (a v : Air) :
    ∃ w', UniformZ w' (Function.uncurry fun t : K => f (a + t • v)) := by
  obtain ⟨p, cost⟩ := exists_price v
  let F (z : K × K4) := (a + z.1 • v, z.2)
  have l : Lifts F :=
    ((LiftsOn.const a).add (LiftsOn.id.fst.smul (.const v))).pair LiftsOn.id.snd
  refine ⟨max w (w - p), l.post h.lifts, fun z => (h.hol (F z)).comp (f := F)
    (((Hol.const a).add (Hol.id.fst.smul (.const v))).pair Hol.id.snd) ?_⟩
  intro y hy
  obtain ⟨q, k, r⟩ := hy
  obtain ⟨u, t⟩ := max_lt_iff.mp k
  change High w (a + y.1 • v - (a + z.1 • v), _)
  rw [add_sub_add_left_eq_sub, ← sub_smul]
  exact ((r.fst.smul cost).high (sub_lt_iff_lt_add.mp t)).pair (r.snd.high u)

theorem azimuth (m : Mill o j) {u} (h : InCabin o j u) (a) :
    (tone o 0 u).split.1 a =
      fun X => fourierCoeffZ (fun t : K =>
        u.split.1 (a + t • Pi.single 1 (2 * K.pi / b.mz)) X) 0 := by
  funext X
  have c : channel (0 : Code b.page K) = .base := ite_eq_left rfl
  have e := m.latch.clock_tone h .zero a .zero X
  have k : channel (0 : Code b.page K) ∈ Kin.ret := .inl c
  rw [eh_zero, ite_eq_left k, coin, c, zero_div, add_zero] at e
  simp only [Clock.mode_DC] at e
  simp only [← Pi.single_smul, smul_eq_mul]
  simp_rw [mul_comm _ (2 * K.pi / b.mz)]
  exact e

theorem Loom.compass [RawTheory] (m : Loom o j)
    (r : Radial o (late j)) (k : Stiff o (late j)) :
    Compass o j := by
  have subset : bay o j ⊆ fund o.a := Shift.hall_fund m.core_hours.1
  constructor
  · intro f g h e a X i
    exact (h a X (subset i)).congr (Filter.eventually_of_mem
      (disc_mem_nhdsZ _) fun _ v => (e _ _ (m.hall_wide m.core_hours.1 _ i v)).symm)
  have w {u} (h : InCabin o j u) :
      UniformZ o.oracle.w (Function.uncurry u.split.1) :=
    (r.met.mp (m.mean.closed h).has).1
  intro u h n a X i
  have x := subset i
  rw [off, m.yarn_ret h.toYarn]
  have t := (m.latch.tone_law .zero).closed h.cabin
  rw [show (u - tone o 0 u).split.1 a = u.split.1 a - (tone o 0 u).split.1 a from
    Clock.mean_sub _ _]
  apply k.normal_sub x ⟨_, ((w h.cabin).freeze a).hol X⟩ ⟨_, ((w t).freeze a).hol X⟩ (n _ _ i)
  change Pin.Normal _ ((tone o 0 u).split.1 a) X
  rw [azimuth m.toMill h.cabin]
  obtain ⟨_, l⟩ := drift (w h.cabin) a (Pi.single 1 (2 * K.pi / b.mz))
  exact k.normal_mean x l (fun _ => n _ _ i)

/-! ## Using the thaw -/

theorem frost {z Y₀} (h : Yard o z) (g : Gantry o z Y₀) (t : Thaw o Y₀) :
    Frost o Y₀ := by
  have lo : dawnPay b ≤ meltCost b := by step_cash b []
  refine {
    lifts := total_liftable (h.wall opening_cut).forge (g.valid opening_cut.1 rfl).toLegal
    cold := fun i a θ c => (t.core a c θ i).mono lo
    exact := fun i k a θ c => by
      change Price _ (Seats Y₀ (_, _, _) 0 - Seats Y₀ _ 0)
      rw [t.exact a c θ i k, sub_self]
      exact .zero
    ray := ?_
    venue := ?_
  }
  · intro d l i k
    rcases k.1 with c | ⟨r, e, n⟩
    · exact (Set.disjoint_left.mp Slots.rays_core k.2 c).elim
    obtain ⟨_, s, rfl⟩ := channel_ray e
    exact (t.ray d i s (Nat.lt_one_iff.mp n)).mono lo
  · intro _ i a c
    have x := Pin.fund_home h.shelter i
    exact ((h.radial opening_cut).venue _ x).trans ((h.radial opening_cut).venue _ x).symm

/-! ## Installing the bridge -/

namespace Install

theorem floor {x} (h : Thread o j x) : Floorboard o j x :=
  ⟨⟨h.cabin, h.met⟩, h.price.mono (by step_cash b [])⟩

theorem plank {x} (h : Thread o j x) : Plank o j x := (floor h).toPlank

omit [Socket] in
theorem byCart {m : Menu} {x y : Packet m} {D r X}
    (w : Broad D r) (e : Agrees D x y) (i : X ∈ D) : ByCart X x y :=
  Filter.eventually_of_mem (disc_mem_nhdsZ r) fun _ h _ _ => e _ _ (w X i h)

omit [E.Size] [Socket] in
theorem budget (b : Book) (p q : ℝ) :
    p + q - dot b ≤ min (max p q) q + max p q - b.tiny := by
  rw [min_eq_right (le_max_right ..), add_comm p q]
  exact sub_le_sub (add_le_add_right (le_max_left ..) _) (by step_cash b [])

theorem interior (g : Bridge o j) : Interior o j := by
  intro _ _ f u d h
  refine g.paid.rear (floor f) (floor u) h.1 ?_
  refine Filter.eventually_of_mem (disc_mem_nhdsZ o.wide) fun _ i => h.2 _ ?_
  change High _ _
  exact High.pair mem_disc_self (.pair mem_disc_self i)

theorem taylor {R : Type} [AddCommGroup R] [Module KC R] [Prices R]
    {P L} (g : LevelLaw (R := R) o j P L)
    {a x y p q} (a₁ : Thread o j a) (x₁ : Thread o j x) (y₁ : Thread o j y)
    (hi : Price p y) (co : Price q y) (lo : Price q (x - a)) :
    Price (p + q - dot b) (P (x + y) - P x - L a y) := by
  have h : Price (max p q) y := (max_choice p q).elim (·.symm ▸ hi) (·.symm ▸ co)
  exact (g.first (floor x₁) (floor y₁) (floor a₁) h lo).mono (budget b p q)

theorem scale (w : Window o j) (g : Bridge o j) : Scale o j where
  toLoom := w.toLoom
  pressure_closed x := g.paid.cabin (floor x)
  force_closed x y := g.paid.cabinL (floor x) (plank y)
  taylor := taylor g.paid.toLevelLaw
  pressure_germ x y r e _ _ i := g.paid.germ (floor x) (floor y) (byCart r e i) _ _
  force_germ a x y r e _ _ i := g.paid.germL (floor a) (floor a) (plank x) (plank y)
    (byCart r (.refl _) i) (byCart r e i) _ _
  pressure_home x e := (g.parity (floor x) e).past
  force_zero a := by
    have h := g.paid.add (floor a) (plank w.skeinZero) (plank w.skeinZero)
    rw [zero_add] at h
    exact add_eq_left.mp h.symm
  force_host a y e := (g.parity (floor a) e).pastL (plank y)
  force_fresh a y e := (g.parity (floor a) e).newL (plank y)
  force_owes y := (g.calm (plank y)).off
  fresh_gap := w.gap

theorem clockwork (w : Window o j) (g : Bridge o j) : Clockwork o j where
  toScale := scale w g
  force_add a x y := g.paid.add (floor a) (plank x) (plank y)
  force_price a x p := (g.paid.price (floor a) (plank x) p).mono (by step_cash b [])
  force_lip a v x p q :=
    (g.paid.lipL (floor a) (floor v) (plank x) q p).mono (by step_cash b [])
  force_tt a x := w.latch.tt_pay (g.raw.cabinL (floor a) (plank x))
  force_real a x := g.paid.realL (floor a) (plank x) a.real x.real
  jet_germ x y r e u i := g.germ u (floor x) (floor y) (byCart r e i)
  jet_lip x y p u a := ((g.bill u a).lip (floor x) (floor y) p).mono (by step_cash b [])
  jet_guest v e x h l r q lo u a := by
    have t := taylor (g.bill u a) v x h r q lo
    rwa [(g.parity (floor v) e).bill (plank h) l u, sub_zero] at t

open Elastic Elastic.Symbol G.Head

omit [Socket] in
theorem venue {i : G.Issue} {o : Office (volume i)}
    (l : Campaign.Legacy i z o.oracle) : (volume i).Flowing o.oracle.venue := by
  intro a a' φ h X _
  have p := l.venue_dance (show Campaign.Dance i a a' φ from
    ⟨a - a', (sub_add_cancel ..).symm, by cases h with
      | beat u e => exact .inl ⟨u, e⟩
      | rest u e => exact .inr ⟨u, e⟩⟩)
  refine ((φ.pull_eq_iff ..).mp p.symm X).trans ?_
  rw [Rotate.Map.mat_apply]
  exact congrArg φ.mat (Matrix.ext fun _ _ => (Rotate.Map.scalar_apply ⟨φ, false⟩ _).symm)

omit [Socket] [E.Size] in
theorem small (b : Book) :
    10000 * (b.d * c 13.55) ≤ b.tiny ∧
    10 ^ 5 * (b.d * c 13.55) ≤ dot b := by
  constructor <;> eprice [b.yr.pos]

variable [Touch.Battery] [FrameTheory] [Boards] [Quill] [Wicket] [Ingot] [Flute]
variable [Charter] [Binder] [LabTheory] [Geo.PostTheory] [ElemTheory]
variable {i : G.Issue} {o : Office (volume i)}

theorem window [AuroraTheory] (h : Badge i z o) (s : Shift o.a j) (l : Latch o (late j)) :
    Window o j := by
  have g := h.honest.guide
  obtain ⟨_, _, _, a⟩ := g.aurora
  have y := h.daily (wage_run s)
  exact { latch := l
          handle := by rw [handle, g.width]; exact (small (volume i)).1
          toOutfit := s.outfit (frames_of_aperture a.lens.geometry.aperture)
          mask_cabin := fun m => (m.fits y).cabin
          mask_met := fun m => (m.fits y).packet_met
          theater := a.lens.geometry
          sound := y.valid.sound
          admission := a.admission y.valid.sound }

omit [Geo.PostTheory] [ElemTheory] in
theorem prism [World] [TourTheory] [ClockTheory] [GraftTheory] [Axis.Theory] [VentTheory]
    (h : Badge i z o) (w : Window o j) (g : Bridge o j)
    (t : Thermal o (matinee o j) .warm (.mac none)) :
    Prism o j := by
  have r := wage_run w.toShift
  have y := h.daily r
  have l := h.honest.guide.legacy
  refine {
    toLoom := w.toLoom
    forge := h.yard.mac r
    candle := Office.candle h.honest.hot h.honest.tour y.valid Season.warm_valid
      (h.honest.shunt y.valid Season.warm_valid)
    mask_wave := fun m => (m.fits y).wave
    logs := fun x => t.paid (thread_kindling x)
    stress_closed := fun x => g.raw.cabin (floor x)
    venue_move := venue l
    venue_real := l.venue_real
    mask_move := fun m => m.moving
    toll := by rw [h.yard.fees.width]; exact (small (volume i)).2
    vacancy := ?_
    venue_met := ?_
  }
  · intro X f a θ
    have m := w.fund_mark f
    change Price _ ((pour o.rig (.mac none) 0).F a _)
    rw [t.nominal.F_vac]
    · exact .zero
    · rw [abs_of_pos m.pos]
      exact .of_le (by linarith only [m.pos, m.le_H])
  · have m := (t.paid (thread_kindling w.skeinZero)).metric.1
    rwa [Packet.spill, Packet.split_zero, Prod.fst_zero, add_zero] at m

variable [AuroraTheory] [World] [TourTheory] [ClockTheory] [GraftTheory] [Axis.Theory]
variable [VentTheory] [RawTheory] [Archery] [ClaspTheory] [KilnLaw] [Zeal]

theorem day {s bat k} (m : Mooring i z o s bat k) (a : Shift o.a j)
    (sp : Spine o j) : Day o z (plate o k) j :=
  let r := wage_run a
  let h := m.honest
  let w := window m.toBadge a (h.clasp.latch r.1 rfl)
  let g := h.span.bridge a.pos a.bound
  let t : Thermal o (matinee o j) .warm (.mac none) :=
    h.thermal (m.daily r).valid Season.warm_valid nofun
  { toClockwork := clockwork w g
    zeal := Zeal.zealous h
    compass := w.compass (m.radial r) (m.stiff r)
    host := fun x => sp.host x.toYarn
    gantry := m.gantry
    frost := frost m.yard m.gantry m.thaw
    station := m.station r
    window := w
    prism := prism m.toBadge w g t
    inside := interior g
    thermal := t }

end Install

end Posterior
end

section

open Posterior ZoomCalc Place Engine Engine.Kiln Elastic Elastic.Symbol G.Head

variable [Request] [Design] [Forecast] [E.Size] [Socket]
variable [Touch.Battery] [FrameTheory] [Boards] [Quill] [Wicket] [Ingot] [Flute]
variable [Charter] [Binder] [LabTheory] [Geo.PostTheory] [ElemTheory]
variable [AuroraTheory] [World] [TourTheory] [ClockTheory] [GraftTheory] [Axis.Theory]
variable [VentTheory] [RawTheory] [Archery] [ClaspTheory] [KilnLaw] [Zeal]
variable [BoilerTheory] [AfterTheory] [FourierTheory] [IntegrationTheory] [GenericTheory]
variable [Exit.Theory] [ChandelierTheory] [SpineTheory]

public theorem receiptProvider [Arcadia] : ReceiptTheory where
  supply m := ⟨_, Day.receipt m m.honest.appraisal (fun D pos =>
    have a := (⟨m.shelter, pos, date_le D⟩ : Shift _ D.val)
    have sp := SpineTheory.spine m.toBadge a
    ⟨Install.day m a sp, sp⟩)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Band.Step.receiptProvider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step
