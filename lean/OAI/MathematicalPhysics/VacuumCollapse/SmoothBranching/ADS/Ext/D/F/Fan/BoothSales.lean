module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.BoothConsole
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.BoothPrint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.SoftDoors
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Linear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Raw.Divergence

/-!
# Booking the slate solve

Part of ADS demit (final splitting). Present the whole production for
booking: the nonzero axial source returned satisfies Sales; thus we
receive a qualified choice of launches, paying the seals. In particular
the residual carries a full recovery certificate on the roi.

It closes with the provider for `BoothTheory`.
This file includes the recovery step, using the ledger and sector solvers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc T.Glide E.Place Pict
open scoped Matrix Classical ComplexConjugate

variable [Zoom] [Request] [Design] [Forecast]

namespace SetUp
open scoped XPay

variable {p : SetUp}

/-- Preparing sources for console work. -/
public structure Recorder (p : SetUp) (r : Braid → Braid) : Prop where
  write {A f} : p.Uses A f → Fresh p.scene f → Symm f → Pict.Sync p.scene f →
    (∃ b, Price b f) → p.Concert A (r f)
  price {f b} : Fresh p.scene f → Price b f → Price b (r f)
  pair {f g} : Pict.Pair f g → Pict.Pair (r f) (r g)
  site {c ξ η z} : p.Site c ξ η z → ∀ f k,
    r f k ((p.stagePlate c).chart z) = f k ((p.stagePlate c).chart z)
  roi {f X} : Fresh p.scene f → X ∈ p.b.roi → ∀ k, r f k X = f k X

namespace Booking

open SetUp.Desk

variable {c : p.Console} {r : Braid → Braid}
  (t : c.Tuned) (w : p.Recorder r) {d : p.Deg}

structure Enter (p : SetUp) : Prop where
  invoice : p.production.Invoice
  cast : p.production.Cast

def play (c : p.Console) (r : Braid → Braid) (a : p.Order) : p.production.Solver :=
  fun d f => c.solve (r f) (a d)

section
include w

theorem zero : r 0 = 0 :=
  zero_of_price fun _ => w.price .zero .zero

theorem spin {f} (u : p.production.FreshLine 1.5 p.s.w d f) :
    p.Concert (p.badge d) (r f) :=
  w.write u.taped u.fresh u.symm u.sync ⟨_, u.price⟩

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [HullTheory] [FourierTheory]
include t

theorem accept {a} (b : p.Well a) : p.production.Accept (play c r a) := by
  have g : p.tariff ≤ 0.5 * p.s.fee := by rw [t.ok.charge]; xpay p.t.y.pos []
  intro f u
  constructor
  · intro d l
    have m := u.line l
    have x := spin w m
    have y := b.launched l
    have k := t.concert x y (fun _ => b.badge l)
    have q := t.price x y (w.price m.fresh m.price) (b.price l)
    refine ⟨q.mono (by linarith only [g]), k.symm, k.width t.ok, k.sync, k.fresh, k.uses, fun n => ?_⟩
    dsimp only [play]
    rw [b.null l n, m.null n, zero w, t.solve_zero]
  · intro d l
    have l' := (t.ok.mint.size_flip _).trans_le l
    dsimp only [play]
    rw [b.flip l]
    exact t.pair (spin w (u.line l)) (spin w (u.line l')) (b.launched l) (w.pair (u.real l))

end

/-! ## The bare pages -/

abbrev Score (p : SetUp) := Panel p.s p.Stub Feed

def music (g : Score p) : p.Deg → Braid :=
  fun d => if d.size ≤ p.s.cap then p.production.base d + g d else 0

theorem page_silent {e k I} (le : e ≤ p.page k I) (nz : e ≠ 0) :
    p.production.base e = 0 := by
  refine (p.sheet _).other nz ?_ ?_
  · change e ≠ MI.basis p.flag
    rintro rfl; simpa using le p.flag
  · change ∀ _ : Unit, e ≠ MI.basis p.mailed
    rintro _ rfl; simpa using le p.mailed

theorem quiet_page (h : p.OK) {I} (pos : I.Nonempty) (n : I ≠ Finset.univ) (k) :
    (0 : p.S.Letter) ∉ p.badge (p.page k I) := by
  intro z
  obtain ⟨t, _, a, -⟩ := h.badge_page pos n z
  simp at a

variable (en : Enter p)

section
include en
variable {g : Score p}

theorem head (inc : p.production.Increment g) : music g 0 = Pict.venue p.s := by
  simp [music, inc.zero, en.cast.head]

theorem format [RawTheory] (inc : p.production.Increment g) (d) :
    Symm (music g d) ∧ Width p.t.F75 (music g d) := by
  unfold music
  split
  case isTrue l =>
    exact ⟨(en.cast.symm l).add (inc.line l).symm, (en.cast.width l).add (inc.line l).width⟩
  exact ⟨.zero, .zero⟩

theorem bare (inc : p.production.Increment g) {k I} (l : (p.page k I).size ≤ p.s.cap) :
    p.production.eff g (p.page k I) = p.densOf (music g) (p.page k I) := by
  rw [en.invoice.bare inc l (p.stamps_page ..)]
  funext a
  rw [Studio.Take.bare_apply, densOf]
  have m (e) (le : e ≤ p.page k I) :
      (p.production.take g a).meter e = p.meter (music g) a e := by
    rw [Studio.Take.meter_apply]
    change _ = inert (music g e a)
    rw [music, ite_eq_left ((MI.size_mono le).trans l)]
    rfl
  rw [Logic.dens_causal _ m]

omit en in
theorem bare_silent {k I} (pos : I.Nonempty) (l : (p.page k I).size ≤ p.s.cap)
    (z : ∀ e ≤ p.page k I, e ≠ 0 → g e = 0) :
    p.densOf (music g) (p.page k I) = 0 := by
  have nz : p.page k I ≠ 0 := MI.size_pos.mp (by simpa using pos.card_pos)
  have s : Logic.Span (p.page k I) (· = 0) := ⟨rfl, fun _ h u => by rw [h, u, add_zero]⟩
  funext a
  have m : Logic.Holds (p.page k I) (· = 0) (p.meter (music g) a) := by
    intro e le ne
    change inert (music g e a) = _
    rw [music, ite_eq_left ((MI.size_mono le).trans l), page_silent le ne, z e le ne, add_zero]
    rfl
  rw [densOf, s.dens m _ _ le_rfl nz]
  rfl

variable [RawTheory] (h : p.OK)
include h

theorem source_page (inc : p.production.Increment g) (k) {I} (pos : I.Nonempty) :
    p.production.S g (p.page k I) =
      p.densOf (music (g.truncate (p.page k I).size)) (p.page k I) := by
  have l := h.cap_page k I
  rw [Slate.S, Slate.Q, ite_eq_left (p.page_billed pos),
    bare en (en.cast.truncate inc _) l, bare en en.invoice.start l,
    bare_silent pos l (g := 0) (fun _ _ _ => rfl)]
  have z : Pict.stub p.scene (0 : Braid) = 0 :=
    funext fun _ => funext fun _ => smul_zero _
  rw [z, sub_zero]

theorem source_single (inc : p.production.Increment g) (k i) :
    p.production.S g (p.page k {i}) = 0 := by
  rw [source_page en h inc k (Finset.singleton_nonempty _)]
  exact bare_silent (Finset.singleton_nonempty _) (h.cap_page ..) fun e _ ne =>
    ite_eq_right (by rw [size_page]; simpa using MI.size_pos.mpr ne)

end

/-! ## Making the supply -/

abbrev Script (p : SetUp) := p.Order → Score p

def feed (r : Braid → Braid) (g : Script p) (a : p.Order) (d : p.Deg) : Braid :=
  r (p.production.S (g a) d)

def supply (r : Braid → Braid) (g : Script p) : p.Supply :=
  fun a d => loud (feed r g a d)

/-- A solve for each qualified order. -/
structure Book (c : p.Console) (r : Braid → Braid) (g : Script p) : Prop where
  tune : c.Tuned
  recorder : p.Recorder r
  enter : Enter p
  solves {a} : p.Well a → p.production.Solves (play c r a) (g a)

theorem book [ArcTheory] [ElemTheory] [IntegrationTheory] [HullTheory] [FourierTheory]
    (t : c.Tuned) (w : p.Recorder r) (en : Enter p) :
    ∃ g, Book c r g := by
  have s : ∀ a, ∃ j, p.Well a → p.production.Solves (play c r a) j := by
    intro a
    by_cases b : p.Well a
    · obtain ⟨j, z⟩ := p.production.solve en.invoice (accept t w b)
      exact ⟨j, fun _ => z⟩
    · exact ⟨0, fun h => (b h).elim⟩
  choose g z using s
  exact ⟨g, t, w, en, z _⟩

namespace Book

variable {g : Script p} (s : Book c r g) {a : p.Order}
include s

theorem ok : p.OK := s.tune.ok

theorem source (b : p.Well a) : p.production.Source (p.production.S (g a)) :=
  s.enter.invoice.source (s.solves b).1

theorem tape (b : p.Well a) (l : d.size ≤ p.s.cap) :
    p.Concert (p.badge d) (feed r g a d) :=
  spin s.recorder ((s.source b).line l)

theorem solve (b : p.Well a) (l : d.size ≤ p.s.cap) :
    g a d = c.solve (feed r g a d) (a d) :=
  (s.solves b).2 l

theorem strict {a'} (b : p.Well a) (b' : p.Well a') (l : d.size ≤ p.s.cap)
    (same : ∀ e < d, a e = a' e) :
    supply r g a d = supply r g a' d := by
  refine congrArg loud (congrArg r (funext fun _ =>
    s.enter.invoice.causal (s.solves b).1 (s.solves b').1 l rfl
      (fun _ _ => rfl) (fun e lt => ?_)))

  rw [p.production.solves_unique s.enter.invoice (s.solves b) (s.solves b')
    ((MI.size_mono lt.le).trans l) (fun n le => by unfold play; rw [same n (le.trans_lt lt)])]

variable [FourierTheory]

theorem site {k ξ η z} (u : p.Site k ξ η z) {j} (i : IntK j) (nz : j ≠ 0) (τ v f) :
    orbit (supply r g a d) τ v f j ((p.stagePlate k).chart z) =
      orbit (p.production.S (g a) d) τ v f j ((p.stagePlate k).chart z) := by
  rw [supply, loud, orbit_sub, (low_still _).orbit τ v 0 _ i, ite_eq_right nz, sub_zero]
  simp only [orbit, feed, s.recorder.site u]

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [HullTheory] [RawTheory]

theorem sales : p.Sales c.x (supply r g) where
  hard b l := (s.tape b l).louder_ax s.ok
  badge b l := (((s.tune.lib.law .source).targets ((s.tape b l).louder_ax s.ok))).mpr
    ((s.tape b l).louder s.ok).uses
  price b l :=
    let m := (s.source b).line l
    let q := s.recorder.price m.fresh m.price
    q.sub (lower_price (s.tape b l).lifts q)
  pair b l :=
    let u := s.recorder.pair ((s.source b).real l)
    u.sub (low_pair u)
  causal := s.strict
  single b k i := by
    rw [supply, feed, source_single s.enter s.ok (s.solves b).1, zero s.recorder, loud_zero]
  sale {a} b k {I} pos := by
    let f := (g a).truncate (p.page k I).size
    have m : p.production.Increment f := s.enter.cast.truncate (s.solves b).1 _

    have z (J) (e : J.Nonempty) : music f (p.page k J) = f (p.page k J) := by
      rw [music, ite_eq_left (s.ok.cap_page ..), p.page_base _ k e, zero_add]
    refine ⟨music f, head s.enter m, ?_, ?_, format s.enter m, ?_⟩
    · rw [z I pos]; exact ite_eq_right (lt_irrefl _)
    · intro J ne lt
      have l := s.ok.cap_page k J
      have a₀ := quiet_page s.ok ne (lt.trans_le (Finset.subset_univ _)).ne k
      rw [z J ne]
      have e : f (p.page k J) = g a (p.page k J) := ite_eq_left (by simpa using Finset.card_lt_card lt)
      rw [e,
        s.solve b l, s.tune.empty (s.tape b l) a₀]
      rfl
    · intro _ _ _ _ u _ i nz τ v r'
      rw [s.site u i nz, source_page s.enter s.ok (s.solves b).1 k pos]

theorem validated (b : p.Well a) :
    ∃ f, c.Valid f (p.totalSeal c.x (supply r g) a) ∧
      ∀ k, p.b.roi.EqOn (f k) (p.production.R (g a) k) := by
  refine ⟨∑ d ∈ MI.cap p.s.cap, (feed r g a d + p.L (g a d)), s.tune.sum (fun d m => ?_), ?_⟩
  · have l := MI.mem_cap.mp m
    rw [s.solve b l]
    exact s.tune.valid (s.tape b l) (b.launched l)
  · intro k X u
    unfold Slate.R Panel.eval
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun d m => ?_
    have l := MI.mem_cap.mp m
    have n := (s.solves b).1
    have i := n.line l
    rw [s.enter.invoice.diagonal n l, add_comm (lin _ _), Pi.add_apply, Pi.add_apply,
      Pi.add_apply, Pi.add_apply, feed, s.recorder.roi ((s.source b).line l).fresh u,
      s.ok.L_eq_lin (i.width.mono s.ok.width_le) ⟨_, i.price⟩ i.fresh]

end Book
end Booking

theorem validate [ArcTheory] [ElemTheory] [IntegrationTheory] [HullTheory] [FourierTheory]
    [RawTheory] [Block] [Paid] {c : p.Console} {r}
    (t : c.Tuned) (w : p.Recorder r)
    (i : p.production.Invoice) (a : p.production.Cast) :
    ∃ g, p.production.Increment g ∧
      ∃ f s, Price (p.goal p.steps) s ∧ c.Valid f s ∧
        ∀ k, p.b.roi.EqOn (f k) (p.production.R g k) := by
  obtain ⟨g, m⟩ := Booking.book t w ⟨i, a⟩
  obtain ⟨x, b, u⟩ := Paid.pay m.ok t.ax m.sales
  obtain ⟨f, v, e⟩ := m.validated b
  exact ⟨g x, (m.solves b).1, f, _, u, v, e⟩

/-! ## Recovery via sector tests -/

/-- Top criterion for a target region. -/
@[expose] public def Upper (p : SetUp) (U : Set K4) : Prop :=
  Soft.Top p.scene {q | p.scene.workX (q 2) ∧ p.t.b.pocketChart q ∈ U}

namespace Hearing

open SetUp.Desk Filter

variable {X : K4}

omit [Request] [Design] [Forecast] in
theorem div_congr {g g' : MF} (h : g =ᶠ[nhdsZ X] g') (f : MF) :
    Raw.div g f X = Raw.div g' f X := by
  have e : EE.Spot.dm g X = EE.Spot.dm g' X := by
    funext i j k
    simp only [EE.Spot.dm_apply, Cal.D_zoom]
    exact difZ_congr (h.mono (fun _ a => by rw [a])) _
  have u : g X = g' X := (mem_nhdsZ.mp h).mem
  simp only [Raw.div, EE.Spot.divDen, EE.Spot.christ, e, u]

section
variable (h : p.OK)
include h

theorem roi (u : X ∈ p.b.roi) : p.b.roi ∈ nhdsZ X :=
  mem_of_superset (disc_mem_nhdsZ _) (h.lawful.valid.door_wide h.lawful.goal_at.1 X u)

theorem arena (u : X ∈ p.b.roi) (a) :
    p.s.venue a =ᶠ[nhdsZ X] Soft.venue p.scene :=
  mem_of_superset (roi h u)
    (fun _ b => h.lawful.venue_carriage (h.lawful.roi_carriage b) a)

theorem clear (x : X ∈ p.b.outside) : X ∉ p.field := by
  rintro ⟨q, (v : p.Core q), rfl⟩
  apply x.2
  rw [Purse.inAp, h.lawful.dial]
  apply (Dial.admit_pocket h.regular (h.shelf_pocket v.shelf)).mpr
  exact Dial.Ap.mono v.2.2 p.t.Δ_pos.le (by norm_num)

end

/-- Price and improved-divergence price, at a point. -/
structure Level (p : SetUp) (q : ℝ) (X : K4) (f : Braid) : Prop where
  price (k) : Price q (f k X)
  div (k) : Price (q+100*p.b.tax) (Raw.div p.house (f k) X)

variable {f g : Braid} {q : ℝ}

theorem transfer (h : p.OK) (e : ∀ k, p.b.roi.EqOn (f k) (g k)) (u : X ∈ p.b.roi)
    (m : ∀ k, Price q (g k X)) (d : ∀ k, Price (q+100*p.b.tax)
      (Raw.div (p.s.venue (sky k)) (g k) X)) : Level p q X f where
  price k := by rw [e k u]; exact m k
  div k := by
    have v := (arena h u 0).trans (arena h u (sky k)).symm
    rw [house, div_congr v, Raw.div_congr_at _
      (show f k =ᶠ[nhdsZ X] g k from mem_of_superset (roi h u) (fun _ j => e k j))]
    exact d k

variable [ArcTheory] [RawTheory]

theorem Level.sub (m : Level p q X f) (n : Level p q X g) {w}
    (u : Width w f) (v : Width w g) : Level p q X (f-g) where
  price k := (m.price k).sub (n.price k)
  div k := by
    rw [Pi.sub_apply, Raw.div_sub_at _ ⟨_, (u.freeze k).hol _⟩ ⟨_, (v.freeze k).hol _⟩]
    exact (m.div k).sub (n.div k)

variable [ElemTheory] [IntegrationTheory] [HullTheory] [FourierTheory] [ClockTheory]

theorem Level.split (m : Level p q X f) (h : p.OK) (t : p.Concert Set.univ f) :
    Level p q X (calm f) ∧ Level p q X (tolling f) ∧ Level p q X (loud f) := by
  have z := t.width h
  have t' := t.lower h
  have z' := t'.width h
  have j : Level p q X (low f) :=
    ⟨fun _ => orbit_price_at t.lifts m.price _ _ _ _, fun _ => orbit_div z m.div _ _ _ _⟩
  have k : Level p q X (calm f) :=
    ⟨fun _ => zmode_price_at t'.lifts j.price _ _, fun _ => zmode_div z' j.div _ _⟩
  exact ⟨k, j.sub k z' ((t.calmer h).width h), m.sub j z z'⟩

variable {c : p.Console} (t : c.Tuned) (soft : Soft.Recover p.scene)
  {s : p.Seal} (v : c.Valid f s) {U : Set K4}

include t soft v

theorem lull (u : U ⊆ p.b.roi) (z : p.Upper U)
    (m : ∀ X ∈ U, Level p q X f) (k) (x : X ∈ U) :
    Price (q + Soft.gain p.scene) (calm f k X) := by
  have h := t.ok
  have a := v.tape.calmer h
  have l (Y) (y : Y ∈ U) := ((m Y y).split h v.tape).1
  by_cases w : X ∈ p.scene.work
  · obtain ⟨r, j, rfl⟩ := h.on_work w
    refine soft (a.fits h (calm_still _) (dusk_flat _) k) z
      (fun _ y => (l _ y.2).price k) ?_ ?_ r ⟨j, x⟩
    · intro r' y
      rw [v.calm k r' y.1 (Soft.Top.pos z y)]
      exact .zero
    · intro r' y
      rw [← div_congr (arena h (u y.2) 0)]
      exact ((l _ y.2).div k).mono (le_add_of_nonneg_right (by xpay p.t.y.pos []))
  · rw [a.fresh.out k w]; exact .zero

omit soft in
theorem hard (choice : U = p.b.outside ∨ (U = p.b.roi ∧ Price (q+100*p.b.tax) s))
    (m : ∀ X ∈ U, Level p q X f) (k) (x : X ∈ U) :
    Price (q+p.b.tax) (loud f k X + tolling f k X) := by
  rcases choice with rfl|⟨rfl, n⟩
  · have e := clear t.ok x
    rw [(v.tape.louder_ax t.ok).off e, (v.tape.tolls_clock t.ok).off e, zero_add]
    exact .zero
  · have g (Y) (y : Y ∈ p.b.roi) := ((m Y y).split t.ok v.tape).2
    exact (t.ax.recover v.ax (fun i Y y => (g Y y).2.div i) n k X x).add
      (t.clock.recover v.clock (fun i Y y => (g Y y).1.div i) k X x)

/-- Use the ledger on one of the two regions. -/
theorem earn {target : ℝ} (up : p.Upper U) (e : ∀ k, p.b.roi.EqOn (f k) (g k))
    (n : Price (p.goal p.steps) s) (gain : p.b.Gain .fan U target g) (init : Price 0 g)
    (choice : U = p.b.outside ∨ (U = p.b.roi ∧ target + 100*p.b.tax ≤ p.goal p.steps)) :
    ∀ k, Raw.PriceOn U target (g k) := by
  refine gain.recover le_rfl (fun k X _ => init k X) ?_
  have u : U ⊆ p.b.roi := choice.elim (by rintro rfl; exact fun _ y => y.1)
    (fun h => h.1.subset)
  intro q lt _ m d
  have level (X) (x : X ∈ U) := transfer t.ok e (u x) (fun i => m i X x) (fun i => d i X x)
  have a {X} := hard (X := X) t v (choice.imp_right (fun h => ⟨h.1, n.mono
    ((add_le_add_left lt.le _).trans h.2)⟩)) level
  have b {X} := lull (X := X) t soft v u up level
  refine ⟨min (q+p.b.tax) (q+Soft.gain p.scene),
    lt_min (lt_add_of_pos_right _ (by xpay p.t.y.pos [])) (lt_add_of_pos_right _ ?_),
    fun k X x => ?_⟩
  · change 0 < (2*p.t.db-p.t.db*1.99)/10
    xpay p.t.y.pos []
  · rw [← e k (u x), ← mix f]
    exact ((a k x).mono (min_le_left ..)).add ((b k x).mono (min_le_right ..))

theorem complete {m : Braid} (up : p.Upper p.b.roi) (outside : p.Upper p.b.outside)
    (e : ∀ k, p.b.roi.EqOn (f k) (g k)) (n : Price (p.goal p.steps) s)
    (cash : p.b.Cash .fan 0.58 0.64 m 0 g) (bed : p.b.Bed .fan m)
    (init : Price 0 g) :
    p.b.Storm p.b.goal 0.58 30 .entered (Pict.wind p.s m 0 0) := by
  refine cash.storm t.ok.lawful bed .zero (fun _ => rfl) (by norm_num) (fun i X x => ?_)
  rw [Purse.tier]
  split
  · refine earn t soft v up e n cash.gain init (.inr ⟨rfl, ?_⟩) _ _ x
    refine le_trans ?_ t.ok.endowment
    simp only [House.u, Year.p, Fin.val_zero, pow_zero]
    xpay p.t.y.pos [t.ok.menu, t.ok.x]
  · rename_i h
    exact earn t soft v outside e n cash.gain_outside init (.inl rfl) _ _ ⟨x, h⟩

end Hearing

/-! ## Product of the whole slate solve -/

/-- The wind is obtained by specialization in passive clocks. -/
public abbrev atRest (p : SetUp) (f : Braid) : Wind p.s := Pict.wind p.s f 0 0

/-- Field after the solve, with tape reading. -/
public structure After (p : SetUp) (f : Braid) : Prop where
  bed : p.b.Bed .fan f
  storm : p.b.Storm p.b.goal 0.58 30 .entered (p.atRest f)
  rear (v X) : 2e-10*p.b.z.dial.Ldiam ≤ p.b.h.level X ∨
      p.b.h.level X ≤ -0.5*p.b.z.dial.Ldiam →
    (p.atRest f).g v X = (p.w 0).g v X
  ga (a X) : X ∈ frameShelf p.b.c →
    Price (p.t.f*p.t.m.v 233) ((p.atRest f).metric a X - p.b.ga X)
  tape : p.Uses (p.short (toll p.t.chance)) f
  paid (i j) : p.choir.Paid p.t.chance (fun z => (p.atRest f).metric z.1 z.2 i j)

namespace Souvenir

variable {g} (h : p.OK) (i : p.production.Increment g)
  (b : p.b.Plan .fan p.input p.production)
  (s : p.b.Receipt .fan p.input p.production g)

include h i

theorem price : Price (p.t.f*p.t.m.v 233) g.eval := by
  refine i.eval_price (fun _ _ a => le_trans (show _ ≤ p.floorCost by xpay p.t.y.pos []) ?_)
  exact (p.billed_cost a).trans (le_add_of_nonneg_right
    (show 0 ≤ 1*p.s.fee by rw [h.charge]; xpay p.t.y.pos []))

include s in
theorem ga (a X) (x : X ∈ frameShelf p.b.c) :
    Price (p.t.f*p.t.m.v 233) ((p.atRest (p.production.g g)).metric a X - p.b.ga X) := by
  have l : -1e-4*p.scene.L ≤ p.scene.depth X := x.1
  erw [atRest, s.bed.metric, s.eval, Pi.add_apply, Pi.add_apply, House.clean,
    add_assoc, add_sub_cancel_left]
  refine Price.add ?_ (price h i _ X)
  by_cases u : p.scene.depth X ≤ 0
  · have e := p.scene.trimX_zero ((mul_le_mul_of_nonneg_right
      (by norm_num) p.scene.L_pos.le).trans l)
      (u.trans (mul_nonneg (by norm_num) p.scene.width_pos.le))
    rw [show (p.b.frame .fan).trim X = 0 from e, zero_smul]
    exact .zero
  · rw [← zero_add (p.t.f*_)]
    refine Price.smul (p.scene.trimX_price _) (Price.mono
      (h.coat.close _ _ _ (le_of_not_ge u) ?_) ?_)
    · rw [h.lawful.dial]
      exact x.2.trans (mul_le_mul_of_nonneg_right (by norm_num) p.scene.L_pos.le)
    · rw [h.fee]; change _ ≤ p.t.f*p.t.m.v 233.38; xpay p.t.y.pos []

include s in
theorem rear (v X) (x : 2e-10*p.b.z.dial.Ldiam ≤ p.b.h.level X ∨
      p.b.h.level X ≤ -0.5*p.b.z.dial.Ldiam) :
    (p.atRest (p.production.g g)).g v X = (p.w 0).g v X := by
  have n : ¬ p.scene.workX (p.scene.depth X) := by
    rw [h.lawful.dial] at x
    intro w
    have z := p.scene.L_pos
    obtain ⟨l, r⟩ := p.scene.workX_iff.mp w
    have a := l.coeff (mul_nonneg (by norm_num) z.le) (show 1 < 3/2 by norm_num)
    have c := r.coeff p.scene.width_pos.le (show 1 < 3/2 by norm_num)
    simp only [map_div₀, map_ofNat] at a c
    rcases x with x|x
    · change 2e-10*p.scene.L ≤ p.scene.depth X at x
      linarith only [x, c, z, p.scene.width_le]
    · change p.scene.depth X ≤ -0.5*p.scene.L at x
      linarith only [x, a, z]
  erw [← Wind.metric_rest, atRest, s.bed.metric, s.eval, Pi.add_apply, Pi.add_apply,
    i.eval_fresh.out _ n, add_zero, House.clean]
  rw [show (p.b.frame .fan).trim X = 1 from p.scene.trimX_off n, one_smul, add_sub_cancel]
  exact congrFun ((p.w 0).metric_rest v) X

include b

theorem tape [ArcTheory] [IntegrationTheory] [HullTheory] :
    p.Uses (p.short (toll p.t.chance)) (p.production.g g) := by
  rw [Slate.g_eval, ← Panel.eval_add]
  unfold Panel.eval
  refine Finset.sum_induction _ _ (fun _ _ => Uses.add) Uses.zero (fun _ m => ?_)
  have l := MI.mem_cap.mp m
  exact (Uses.add (p := p) (b.ready.taped l) (i.line l).taped).mono (h.ticket l)

omit h i b

/-- Number of expensive tags. -/
def spend (d : p.Deg) : ℕ := MI.weight (fun i => if i = p.flag then 0 else 1) d

theorem yard (d : p.Deg) :
    spend d ≤ d.size ∧
    p.floorCost * spend d ≤ p.cost d ∧
    ∀ i, p.count d i ≤ spend d := by
  unfold spend
  induction d using MI.induction with
  | zero => simp
  | step d j ih =>
    rw [MI.weight_add, MI.weight_basis, MI.size_add, MI.size_basis, cost_add, cost_basis,
      Nat.cast_add, mul_add]
    simp only [count_add]
    refine ⟨Nat.add_le_add ih.1 (by split <;> simp), add_le_add ih.2.1 ?_,
      fun i => Nat.add_le_add (ih.2.2 i) ?_⟩
    · split
      · simpa using p.low_pos.le.trans (p.low_price j).1
      · simpa using (p.low_price j).2 ‹_›
    · split
      · subst j
        rcases legs i with rfl|⟨_, rfl⟩ <;> simp [MI.basis_apply, flag, leg, top]
      · simpa using p.count_le (MI.basis j) i

variable {d : p.Deg}

theorem length {c} (m : Stage.Letter.ink c ∈ p.badge d) :
    Small (p.S.key c) (2*spend d) := by
  obtain ⟨_, n, w, _, e, _⟩ := m
  have r i := (w i).trans ((yard d).2.2 i)
  rw [show p.S.key c = trim n from e, two_mul]
  exact fun i => (Int.natAbs_sub_le ..).trans (Nat.add_le_add (r i) (r mark))

include h

theorem reserve [FourierTheory] {f : Thread} (l : d.size ≤ p.s.cap)
    (t : p.Trail (p.badge d) f) (pr : d ≠ 0 → Price (p.cost d) f) :
    p.choir.Paid p.t.chance (solo f) := by
  intro m v nz u y a i
  by_cases z : axial (solo f) (m * (p.choir.front i).freq)
      (a, p.t.b.pocketChart u) = 0
  · rw [z]; exact .zero
  obtain ⟨_, _, _, k, r⟩ := Return.spectrum h (t.shine h) (fun _ => length)
    y (Return.freq h i m) (Return.nz h i nz) z
  have bound : 2*spend d ≤ p.t.m.v 241.5 :=
    (Nat.mul_le_mul_left _ (((yard d).1.trans l).trans h.limit)).trans (by eprice [])
  obtain ⟨_, rfl⟩ := Return.unique h (v.trans (by eprice [])) (k.trans bound) nz r
  have g := pr (fun e => by subst d; simp [spend, nz] at k)
  have save : (p.t.f*p.t.m.v 233)*m.natAbs ≤ p.cost d := by
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr k)
      (by xpay p.t.y.pos [])).trans (le_trans ?_ (yard d).2.1)
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by xpay p.t.y.pos []) (by positivity)
  apply Price.mono _ save
  unfold axial solo; refine price_fourierCoeffZ ?_ ?_ _; swap; exact fun _ _ => g _
  refine ((lifts_key (.const _) (LiftsOn.const _ |>.add ?_)).pair (.const _)).post t.lifts
  apply LiftsOn.pi
  intro j
  simp only [Pi.single_apply]
  split
  · exact (LiftsOn.const _).mul .id
  · exact .const _

include i b s

theorem paid [ArcTheory] [IntegrationTheory] [HullTheory] [FourierTheory] (j k) :
    p.choir.Paid p.t.chance
      (fun z => (p.atRest (p.production.g g)).metric z.1 z.2 j k) := by
  suffices a : p.choir.Paid p.t.chance (solo (entry (p.production.g g) j k)) by
    refine (show (fun z => _) = _ from funext fun z => ?_) ▸ a
    erw [atRest, s.bed.metric]; rfl
  rw [Slate.g_eval, ← Panel.eval_add]
  unfold Panel.eval
  refine Finset.sum_induction _ (fun r => p.choir.Paid p.t.chance (solo (entry r j k))) ?_ ?_ ?_
  · intro f f' a a' m v z u y l n
    erw [axial, fourierCoeffZ_add]
    exact (a m v z u y l n).add (a' m v z u y l n)
  · intro m v z u y l n
    erw [axial, fourierCoeffZ_zero]; exact .zero
  · intro d mem
    have l := MI.mem_cap.mp mem
    have u : p.Uses (p.badge d) (p.production.base d+g d) :=
      Uses.add (b.ready.taped l) (i.line l).taped
    refine reserve h l (u j k) (fun nz x => ?_)
    have nn : 0 ≤ p.s.fee := by rw [h.charge]; xpay p.t.y.pos []
    exact ((b.ready.price l nz x.1 x.2 j k).mono (le_add_of_nonneg_right (by positivity))).add
      (((i.line l).price x.1 x.2 j k).mono (le_add_of_nonneg_right (by positivity)))

end Souvenir

public theorem OK.after [ArcTheory] [ElemTheory] [IntegrationTheory] [HullTheory] [FourierTheory]
    [RawTheory] [ClockTheory] [Block] [Soft.Hand] [Pict.Ledger] [Roll]
    [EchoTheory] [CodecTheory] [Paid] (h : p.OK) {r}
    (b : p.b.Plan .fan p.input p.production)
    (w : p.Recorder r)
    (up : p.Upper p.b.roi)
    (out : p.Upper p.b.outside) :
    ∃ f, p.After f := by
  obtain ⟨⟨x, ax⟩, y, clock⟩ := Roll.run h
  let c : p.Console := ⟨Soft.sub p.scene p.s.Λ, x, y⟩
  have re : conj p.s.Λ = p.s.Λ := by
    change conj p.b.active.Λ = _
    erw [h.lawful.lam]; simp
  have price : Price (-(geo p.scene.y)) p.s.Λ := by
    erw [h.lawful.lam]
    exact (h.lawful.lam_price.ofK).mono (by xpay p.scene.y.pos [])
  have t : c.Tuned := ⟨h, EchoTheory.radio h, CodecTheory.book h,
    Soft.works h.valid re price, ax, clock⟩
  have m : p.b.SlateRules p.Stub Feed := (Pict.Ledger.account h.lawful).slate
  obtain ⟨g, i, _, _, n, v, e⟩ := validate t w (m.invoice b.ready) (m.cast b.ready)
  have s := m.receipt b i
  exact ⟨_, s.bed,
    Hearing.complete t (Soft.recover h.valid) v up out e n (m.fan_cash b i) s.bed s.price,
    Souvenir.rear h i s, Souvenir.ga h i s, Souvenir.tape h i b, Souvenir.paid h i b s⟩

/-! ## Recorder by radial taper -/

namespace Recording

def cut (χ : K4 → K) (f : Braid) : Braid := fun k X => χ X • f k X

structure Ramp (p : SetUp) (χ : K4 → K) : Prop where
  ok : p.OK
  lifts : Lifts χ
  cut (q : K4) : p.scene.workX (q 2) →
    χ (p.t.b.pocketChart q) = p.scene.ramp (q 2) (q 3)

variable {χ : K4 → K} {f : Braid} {A : p.Badge} {q X : K4} (r : Ramp p χ)
include r

section

variable (w : Fresh p.scene f)
include w

theorem price {b} (g : Price b f) : Price b (cut χ f) := by
  intro k X
  by_cases m : X ∈ p.scene.work
  · obtain ⟨q, y, rfl⟩ := r.ok.on_work m
    rw [cut, r.cut _ y]
    simpa only [zero_add] using (p.scene.ramp_price ..).smul (g k (p.t.b.pocketChart q))
  rw [cut, w.out _ m, smul_zero]
  exact .zero

omit w in
theorem turn (a : Sky) (m : X ∈ p.scene.work) : χ (a.turn.pos X) = χ X := by
  obtain ⟨q, y, rfl⟩ := r.ok.on_work m
  have b := r.ok.valid.halo_band (p.scene.workX_halo y)
  obtain ⟨t, z, e⟩ := Geo.Spring.exists_wheel r.ok.regular (a 0) (a 1)
  rw [Sky.turn, e, ← Geo.Spring.slide_chart r.ok.regular b, r.cut q y, r.cut]
  · simp [slide]
  · simpa [slide]

theorem sync (s : Sync p.scene f) : Sync p.scene (cut χ f) where
  turn u a b := funext fun X => by
    have e := congrFun (s.turn u a b) X
    dsimp only [Rotate.Iso.pull, cut, Rotate.Iso.unmat] at *
    rw [Matrix.mul_smul, Matrix.smul_mul, ← e]
    by_cases m : X ∈ p.scene.work
    · rw [turn r a m]
    · rw [w.out _ m, smul_zero, smul_zero]
  beat i u b := funext fun X => by rw [cut, cut, s.beat i]

theorem scale {n : Spot} (s : p.Shelf n.q) (i j l) :
    p.color (entry (cut χ f) i j) l n =
    p.scene.ramp (n.q 2) (n.q 3) * p.color (entry f i j) l n := by
  rw [color, color, ← smul_eq_mul, ← fourierCoeffZ_smul]
  apply congrArg (fun g : K → KC => fourierCoeffZ g l)
  funext a
  simp only [entry, cut, Matrix.smul_apply]
  by_cases m : p.t.b.pocketChart n.q ∈ p.scene.work
  · rw [r.cut _ ((r.ok.work s).mp m)]
    exact Algebra.smul_def ..
  · rw [w.out _ m]
    simp

theorem tape [ArcTheory] [ElemTheory] (t : p.Uses A f) :
    p.Uses A (cut χ f) := by
  intro i j
  have e := t i j
  refine ⟨(LiftsOn.id.snd.post r.lifts).smul e.lifts,
    fun {q} s a u _ d => congrArg (χ (p.t.b.pocketChart q) • ·) (e.period s a u d),
    fun {q} s _ b u a => congrArg (χ (p.t.b.pocketChart q) • ·) (e.beat s b u a),
    fun {q} s o a u v => congrArg (χ (p.t.b.pocketChart q) • ·) (e.outer s o a u v), ?_, ?_⟩
  · intro n l s i nz
    rw [scale r w s] at nz
    exact e.allowed s i (right_ne_zero_of_mul nz)
  · intro n a s l
    have R : Hol (fun m : Spot => p.scene.ramp (m.q 2) (m.q 3)) (p.cone n) :=
      fun _ a b => p.scene.ramp_arc r.ok.valid (a.snd.snd.apply 2) (a.snd.snd.apply 3)
        (r.ok.neg_low n.q) (fun _ i => boxAt_x (b i)) (fun _ i => boxAt_y (b i))
    exact (R.smul (e.hol s l)).congr fun _ d => by
      beta_reduce
      rw [Algebra.smul_def, strip, strip, scale r w (r.ok.cone_shelf s d), mul_left_comm]
      rfl

theorem floor (o : X ∉ p.StageFloor) (k) : cut χ f k X = 0 := by
  by_cases m : X ∈ p.scene.work
  · obtain ⟨q, y, rfl⟩ := r.ok.on_work m
    rw [cut, r.cut q y, p.scene.ramp_zero r.ok.valid, zero_smul]
    exact le_of_not_ge fun g => o ⟨q, shelf_of_work y (r.ok.wake_neg g), rfl⟩
  · rw [cut, w.out _ m, smul_zero]

theorem roi (x : X ∈ p.b.roi) (k) : cut χ f k X = f k X := by
  by_cases m : X ∈ p.scene.work
  · obtain ⟨q, y, rfl⟩ := r.ok.on_work m
    rw [cut, r.cut q y, p.scene.ramp_one r.ok.valid, one_smul]
    have d := (r.ok.lawful.roi_top .fan).pos ⟨y, x⟩
    exact (neg_nonpos.mpr (half_pos (p.scene.neg_pos r.ok.valid _)).le).trans d
  · rw [cut, w.out _ m, smul_zero]

end

theorem one {c ξ η} (a : p.t.At c ξ η q) (m : p.scene.workX (q 2)) :
    χ (p.t.b.pocketChart q) = 1 := by
  rw [r.cut _ m]
  apply p.scene.ramp_one r.ok.valid
  rw [Frame.neg, p.scene.floor_inner r.ok.valid
    ((r.ok.porch a).mono p.t.Δ_pos.le (by norm_num))]
  have g := r.ok.ready.ruling
  change -(1e-8*p.t.L/2) ≤ _
  linarith only [g.live_depth a, g.depth_small, p.t.L_pos]

theorem recorder [ArcTheory] [ElemTheory] : p.Recorder (cut χ) where
  write t w s y b :=
    ⟨tape r w t, .of_out (by intros; rw [cut, w.out _ ‹_›, smul_zero]),
     floor r w, fun k x => (s k x).smul _, sync r w y, b.imp fun _ => price r w⟩
  price w g := price r w g
  pair e k X i j := by
    simp [cut, Algebra.smul_def, e k X i j]
  site a f k := by
    erw [cut, one r (r.ok.site_at a) (r.ok.site_core a).1, one_smul]
  roi := roi r

end Recording

end SetUp
end

/-! ## Through the booth -/

section

open ZoomCalc T.Glide

public theorem booths [Request] [Design] [Forecast]
    [ArcTheory] [ElemTheory] [IntegrationTheory] [HullTheory] [FourierTheory]
    [RawTheory] [ClockTheory] [Block] [Soft.Hand] [Pict.Ledger] [Roll]
    [EchoTheory] [CodecTheory] [Paid]
    [GenericTheory] [Geo.Locate] [Geo.OrthoTheory] [PocketTheory] :
    BoothTheory where
  rise {_ p} h := by
    obtain ⟨χ, l, e⟩ := p.scene.taper h.valid
    have w := EchoTheory.radio h
    obtain ⟨f, k⟩ := h.after (h.booked w)
      (SetUp.Recording.recorder ⟨h, l, e⟩)
      (h.lawful.roi_top _) (h.lawful.outside_top _)
    refine ⟨⟨p.choir, p.atRest f, p.stubs⟩,
      ⟨h.ready.out.external, rfl, h.owns w k.bed k.tape, h.stubs_ingress, k.paid, k.ga⟩,
      k.storm, ?_, h.issue, k.rear⟩
    exact fun _ _ _ _ _ m => h.ready.out.pitch m

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Fan.booths

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan
