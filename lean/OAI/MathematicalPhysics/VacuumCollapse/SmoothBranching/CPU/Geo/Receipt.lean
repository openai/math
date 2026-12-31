module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Chime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo.Album
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Pin receipts and nominated negatives

Cj/Vd, at pinned passages.

* Five hits earn medals at the inner three (incoming
  and outgoing sharpness by through invoices using
  neighboring hits, hence centering cost by their window);
  imprint at high end frequency. Thus `SparkAPI`.
* Gate framing for license endpoints occurring at gate
  copies, to the required phase and direction accuracy:
  propagate windows from pins through the interior
  marked cuts.
* The shots at endpoints of licensed travel are launched,
  using train label propagation (also allowing shots not
  open, i.e. on the central leaf). Thus generic scene
  tracing applies, and we have the noncentrality
  guarantee for the album inputs. Gate framing applies
  per scene marks since the actual echo is alive.
* Reduce the whole album to a task for one exposed cluster
  (`NegativePlate`).
* For this task extract a `Slipway`, with cut at the
  final arc, lit, traced and with incoming sharpness;
  can substitute another cut across the cluster when
  titles match.
* For a negative plate, all exposures have slipways
  ending at the designated ticket. Our sample set
  consists of final seam points in such slipways.
  On these, a single endpoint-image map applies: correct
  limiting film and convergence from local geometry;
  image at the sample focuses to sufficient cost via
  short travel. (`Ticket.film`, `Slipway.focus`.)
* If not faded out on this seam, we are central
  (scalar zero), hence transverse unstable limit coordinate
  nonzero. Samples with close enough terminal scalars
  read the same incoming title and can substitute,
  hence the same partial passage describes such neighbors.
  Partial flare data thus develop all these samples,
  and combining slope with incoming sharpness yields
  stationarity residual.
* Thus `AlbumAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.LocalTools Ultra.UPar
open Ultra Param Code _root_.Set _root_.Filter Geometry Bichar Pass
open Hb hiding Phase
open Stab (Venue Bench Stock Scope Display generic factory)

local notation "ly" => Budget.level YY

open scoped Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

attribute [local instance] makeBadges
open scoped CabinActual Marquee Orrery

variable {τ : Hy Trial} {a v s t l r : Hy ℝ} {f : Hy Track} {x y : Hy Coupon}
  {n m : Hy Node} {X P Y : Hy Spark} {b b' : Hy Beam} {W : Hy Logbook}

/-! ## Ringing at the pin -/

section
variable [Cal.Device] [Annual] [Drum] [Scale]

structure Express (τ : Hy Trial) (a s t : Hy ℝ) (f : Hy Track) : Prop where
  journey : Journey τ s t f
  cost : Flash a
  fast : FastBeat g₀ a s t f

lemma Express.part [Cal.DeviceOK] (h : Express τ a s t f) (p : Ev (s ≤ l))
    (q : Ev (l ≤ r)) (z : Ev (r ≤ t)) :
    Express τ a l r f :=
  ⟨h.journey.part p q z, h.cost, h.fast.mono p z⟩

end

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

lemma Snap.slots (h : Snap τ f P) (k : Ev P.Eligible) :
    Slotted τ P.link.src ∧ Slotted τ P.link.dst :=
  have w := (h.valid.badge h.era).1 k
  ⟨w, w.bank (filter_all _ =>
    (circuit.reaches_link ¡(h.valid)).1.bank ¡circuit_valid)⟩

namespace Express
variable (h : Express τ a s t f)
include h

lemma whistle (d : Long s t)
    (x' : Board .stable n s f x) (y' : Board .unstable m t f y)
    (k : Slotted τ n ∨ Slotted τ m) :
    ∃ z, Whistle τ a s t f x y z :=
  have ⟨_, p⟩ := h.journey.coach d x' y' k
  ⟨_, p, h.cost, h.fast⟩

lemma bell
    (p : Ev (s ≤ X.time))
    (d : Long X.time P.time)
    (e : Long P.time Y.time)
    (q : Ev (Y.time ≤ t))
    (x : Hits f X) (z : Hits f P) (y : Hits f Y)
    (k : Ev P.Eligible) :
    Bell τ a f P :=
  have l := h.part p d.le (ev_chain e.le q)
  have r := h.part (ev_chain p d.le) e.le q
  have L := l.journey.snap l.journey.ride.left x
  have M := l.journey.snap l.journey.ride.right z
  have R := r.journey.snap r.journey.ride.right y
  have slot := M.slots k
  have ⟨_, u⟩ := l.whistle d L.board_right M.board_left (.inr slot.1)
  have ⟨_, w⟩ := r.whistle e M.board_right R.board_left (.inl slot.2)
  ⟨h.cost, M.valid, M.era, u.right, w.left⟩

lemma medal
    (x : Gold f X) (z : Gold f P) (y : Gold f Y)
    (p : Ev (s ≤ X.time))
    (d : Ev (Separated X.time P.time))
    (e : Ev (Separated P.time Y.time))
    (q : Ev (Y.time ≤ t)) :
    Medal f P :=
  have k : Shutter (0.95 * σpin) := ⟨by upar, by upar, by upar⟩
  ⟨z, (h.bell p (separated_long h.cost.ok d) (separated_long h.cost.ok e)
    q x.1 z.1 y.1 z.2.1).centered k z.2.2⟩

end Express

omit [Scale] in
theorem makeSparkAPI : SparkAPI where
  exclusive := exclusive
  receipt a ride fast five x y := by
    have h : Express _ _ _ _ _ :=
      ⟨⟨era a, ride⟩, flash a.ok 0.32 (by norm_num) le_rfl, fast⟩
    simp only [Five, ev_and] at five
    obtain ⟨_, _, _, _, p, q, r, u, v, A, B, C, D, E, F⟩ := five
    have l := (separated_long a.ok A).le
    have w := (separated_long a.ok F).le
    have i := ev_chain l (separated_long a.ok B).le
    have j := ev_chain (separated_long a.ok E).le w
    refine record a ride fast x y ?_ C D ?_
      (h.medal p q r l B C (ev_chain (separated_long a.ok D).le j))
      (h.medal q r u i C D j)
      (h.medal r u v (ev_chain i (separated_long a.ok C).le) D E w)
    · exact filter_all _ => (¡B).trans (sub_le_sub_left ¡l _)
    · exact filter_all _ => (¡E).trans (sub_le_sub_right ¡w _)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeSparkAPI

end

/-! ## To a gate -/

lemma shutter_pin : Shutter (0.7*σpin) := ⟨by upar, by upar, by upar⟩

lemma axis_trans {d : Dust} {x y z : Hy (V 4)}
    (h : d.Has (axisErr x y)) (k : d.Has (axisErr y z)) :
    d.Has (axisErr x z) :=
  (h.add k).of_le (.of_forall (axisErr_nonneg ..)) (.of_forall (axisErr_triangle ..))

lemma Rings.frame [Scale] {α : Hy Face} (h : Rings a b' α) (c : Flash a)
    (w : Window (0.7*σpin) b' α)
    (g : Glint c.dust b b') :
    Framed b.x b.k α := by
  obtain ⟨_, q⟩ := h
  have p := g.pos.fine.trans q.near
  refine ⟨p, ?_, Slope.size q.sharp p, ?_⟩
  · have e := Slope.phase q.sharp p g.pos
    simpa using Budget.Bound.add (Charge.mono e.real c.ok (shutter_pin.allows c)) w
  · have k := Like.of_close q.size.2 (Slope.close q.sharp q.near g.pos.symm)
    exact Charge.mono (axis_trans g.axis
      (axis_trans (c.pay q.dir).axisErr k.dirErr.axisErr)) c.ok c.low

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Drum] [Ribbons] [Annual] [Scale]

lemma Entry.window (h : Entry τ a v W) :
    Window (0.7*σpin) (W.f.beam g₀ W.p.time) W.p.face := by
  simpa only [show (0.70:ℝ) = 0.7 by norm_num] using! h.pin.read

lemma Entry.express (h : Entry τ a v W) :
    Express τ a W.s W.t W.f :=
  ⟨h.journey, h.flash, h.fast⟩

namespace Entry
variable [Cal.DeviceOK] (h : Entry τ a v W)
include h

lemma pout : Express τ a W.p.time W.t W.f :=
  h.express.part h.p_mem.left h.p_mem.right (ev_refl _)

lemma pinward : Express τ a W.s W.p.time W.f :=
  h.express.part (ev_refl _) h.p_mem.left h.p_mem.right

end Entry
end

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

namespace Entry
variable (h : Entry τ a v W)
include h

lemma bell : Bell τ a W.f W.p :=
  h.express.bell h.pin.sx.le h.pin.xp h.pin.py h.pin.yt.le
    h.pin.prev h.pin.hit h.pin.next h.pin.eligible

lemma src : Slotted τ W.p.link.src := (h.snap.slots h.pin.eligible).1
lemma dst : Slotted τ W.p.link.dst := (h.snap.slots h.pin.eligible).2

lemma incoming (k : Board .unstable n W.t W.f x)
    (g : OnBeam a b (W.f.beam g₀ W.t)) :
    Framed b.x b.k x.face :=
  have ⟨_, z⟩ := h.pout.whistle h.pin.pt h.snap.board_right k (.inl h.dst)
  z.right.frame h.flash ((z.relay shutter_pin).mp h.window) g.2

lemma outgoing (k : Board .stable n W.s W.f x)
    (g : OnBeam a b (W.f.beam g₀ W.s)) :
    Framed b.x b.k x.face :=
  have ⟨_, z⟩ := h.pinward.whistle h.pin.sp k h.snap.board_left (.inr h.src)
  z.left.frame h.flash
    ((z.relay shutter_pin).mpr ((h.bell.relay shutter_pin).mpr h.window)) g.2

end Entry

namespace Backed

lemma incoming (k : Backed .unstable n x) (m : Flash a)
    (c : Era b.time τ) (p : Fire a v b)
    (z : Slide x.echo x.sight b) :
    Framed b.x b.k x.face :=
  have ⟨_, h, g⟩ := fire_log c m p
  h.incoming ⟨k, (h.journey.right.view_iff h.journey.ride.ok_right).mpr
    (z.hit (to_glint g m.ok m.low).symm)⟩ g

lemma outgoing (k : Backed .stable n x)
    (c : Era b.time τ) (p : Catch 0.001 v b)
    (z : Slide x.echo x.sight b) :
    Framed b.x b.k x.face :=
  have m := openingFlash c.ok
  have ⟨_, h, g⟩ := catch_log c m p
  h.outgoing ⟨k, (h.journey.left.view_iff h.journey.ride.ok_left).mpr
    (z.hit (to_glint g m.ok m.low).symm)⟩ g

end Backed
end

/-! ## Licensed endpoint shots are launched -/

open Generic

variable {e : End} {i j : Hy ℤ} {w : Hy Sight} {p : Hy Still}

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Scope] [Stone] [Scale]

lemma Ticket.launch (h : Ticket τ n e p)
    (k : Opened p → Ev (Tagged e e p)) :
    Ev (sky.Launched e p.shot) :=
  have q : Ev (p.shot.wing.1 ≠ 0 → Tagged e e p) := ev_imp.mpr k
  filter_all _ => ⟨¡(h.peels), ¡q⟩

end

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

lemma find_seat (d : Brief (cal.time i) b.time) (c : Era t τ) (ok : Ev (f.Ok t))
    (g : Glint .fine b (f.beam g₀ t))
    (z : Tag e t f (some n)) :
    ∃ r : Hy Shot, Seat τ n t f e ⟨i, r⟩ ∧ Slide i ⟨r.time, sky.dir e r⟩ b :=
  have ⟨_, x⟩ := exists_view ok (d.trans g.time.brief).lim
  have ⟨r, k, a⟩ := c.cabin.peel i x.std (x.ok ok) ((x.tag e).eq z)
  have v : View t f i ⟨r.time, sky.dir e r⟩ :=
    x.swap (eq_ev _) (filter_all _ => by rw [(¡a).1, (¡a).2])
  ⟨r, ⟨k, v⟩, ((c.view_iff ok).mp v).hit g⟩

namespace Entry
variable (h : Entry τ a v W)
include h

lemma exit_launch (k : Seat τ n W.t W.f .unstable p) :
    Ev (sky.Launched .unstable p.shot) :=
  have ⟨_, z⟩ := h.pout.journey.train h.pin.pt h.snap.head
  have ⟨_, q, o, whole⟩ := h.snap.board_right.seat h.snap.era
  k.1.launch (z.forward (z.main_start q h.dst) (z.enter q) o whole
    (ev_refl _) _ (z.leave k))

lemma enter_launch (k : Seat τ n W.s W.f .stable p) :
    Ev (sky.Launched .stable p.shot) :=
  have ⟨_, z⟩ := h.pinward.journey.train h.pin.sp k.tag
  have ⟨_, q, o, whole⟩ := h.snap.board_left.seat h.snap.era
  k.1.launch (z.backward (z.main_stop q h.src) (z.leave q) o whole
    (ev_zero_le _) _ (z.enter k))

end Entry
end

/-! ## Nomination of a target -/

variable {u : Hy ℝ} {z : Hy (Option Node)}

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] [Annual] [Scale] [Drum] [Ribbons]

structure Nominee (u : Hy ℝ) (b : Hy Beam)
    (i : Hy ℤ) (w : Hy Sight) (z : Hy (Option Node)) : Prop where
  slide : Slide i w b
  std : Std YY z
  target : Ev (sky.Target w.t w.e z)
  red : Horizon b ↔ Ev (z = none)
  price : Ev (∀ n, z = some n → u ≤ layout.after volts n)
  high (g : Ev (z ≠ none)) : Catch 0.001 u b

end

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

lemma nominate (c : Era b.time τ) (g : Horizon b ∨ Catch 0.001 u b) :
    ∃ i w z, Nominee u b i w z := by
  by_cases h : Horizon b
  · obtain ⟨_, _, s, k⟩ := horizon_slide h
    exact ⟨_, _, none, s, .const _, (read_red k).mono fun e => ⟨_, e.symm⟩,
      iff_of_true h (eq_ev _), .of_forall (by simp),
      fun e => (ev_not.mp e (eq_ev _)).elim⟩
  have p := g.resolve_left h
  obtain ⟨_, e, k⟩ := catch_log c (openingFlash c.ok) p
  obtain ⟨n, m⟩ := e.head k h
  obtain ⟨_, q, s⟩ := find_seat (cycle_brief b.time) e.journey.left e.journey.ride.ok_left
    (to_glint k e.flash.ok e.flash.low) m
  refine ⟨_, _, some n, s, q.1.std_node.map _, ?_, ?_, ?_, fun _ => p⟩
  · exact filter_all _ => ⟨_, ¡(e.enter_launch q), ¡(q.1.node), rfl, rfl⟩
  · exact iff_of_false h (ev_not.mp (.of_forall (by simp)))
  · simpa using e.head_price m

end

/-! ## Inputs at the nomination -/

section
variable [Built] [UIdx]

lemma prior_tail {x : Link} {t : Terminal} {k : ℕ} (h : x ∈ circuit.links)
    (e : x.dst = .tail t (k+1)) :
    x = tailLink t k := by
  obtain ⟨_, _, i, _, rfl⟩ := (circuit.mem_links_of_zero layout.shortcuts_eq_zero).mp h
  obtain ⟨rfl, g⟩ := circuit.node_eq_tail.mp e
  rw [← Nat.add_assoc] at g
  rw [Nat.add_right_cancel g, circuit.link_tail]

lemma one_link {n : Node} (h : layout.before volts n < volts.aG) : OneLink n := by
  cases n with
  | head | body => exact (lt_irrefl _ h).elim
  | tail t k =>
    cases k with
    | zero => simp [Layout.before, Layout.voltage_zero] at h
    | succ => exact fun _ k e _ l f => (prior_tail k e).trans (prior_tail l f).symm

end

/-- Eligible scene input. -/
def NegativeShot (d : Scene) (w : Sight) (z : Option Node) (p : Shot) :=
  d.Launched .unstable p ∧ p.time = w.t ∧ (d.dir .unstable p).1 = w.e.1 ∧
    directionCov d p ≠ 0 ∧
    ∀ n, z = some n → ¬ d.c.Reaches p.node n

lemma singleton_wing {d : Scene} {w : Sight} {z : Option Node} {p : Shot}
    (k : d.NoCenter) (t : d.Target w.t w.e z)
    (h : NegativeShot d w z p) :
    p.wing ≠ 0 :=
  k (I := {0}) (x := fun _ => p)
    ⟨by simp, t, fun _ _ => h.1, fun _ _ => h.2.1, fun _ _ => h.2.2.1,
      fun _ _ => h.2.2.2.2, fun _ _ _ _ _ => rfl⟩ 0 (by simp)

structure Range [Scale] (a : Hy ℝ) : Prop where
  cost : Flash a
  std : Std YY a
  low : Ev (0.09 ≤ a)

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone]

lemma Slide.nz (s : Slide i w b) : Ev (cov sky.g w.t w.e ≠ 0) :=
  s.ok.mono fun k => cov_ne _ _ k.ne

lemma Slide.brief (s : Slide i w b) : Brief (cal.time i) b.time :=
  s.time.limit.limit s.time.std

variable [Scope] [Annual] [Scale]

/-- The single endpoint shot at which we need a common
film. `OneLink` enables identification of the final cut when
it's marked, and wing nonzero will enable the partial passage
estimates. -/
structure NegativePlate (τ : Hy Trial) (a : Hy ℝ) (b : Hy Beam)
    (n : Hy Node) (p : Hy Still) : Prop where
  range : Range a
  era : Era b.time τ
  ticket : Ticket τ n .unstable p
  slide : Slide p.anchor (p.sight .unstable) b
  wing : Ev (p.shot.wing ≠ 0)
  one : Ev (OneLink n)

end

variable {ξ : Hy (V 4)}

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

omit [Cal.Program] [Scope] [Colors] [Orrery] in
lemma Nominee.unreached (h : Nominee u b i w z) (k : Ev (layout.before volts n < u)) :
    Ev (∀ m, z = some m → ¬ circuit.Reaches n m) := by
  filter_upwards [h.price, k, volts_valid] with _ p k valid m e reached
  exact k.not_ge (((p _ e).trans (layout.after_le valid _)).trans
    (layout.before_reaches valid reached))

lemma Nominee.input (h : Nominee u b i w z) (c : Era b.time τ) (r : Range a)
    (p : Exposed b.x a u ξ) :
    ∃ n q, NegativePlate τ a ⟨b.x, ξ⟩ n q ∧ Ev (NegativeShot sky w z q.shot) := by
  obtain ⟨v, fire, low⟩ := p
  obtain ⟨_, e, k⟩ := fire_log (b := ⟨b.x, ξ⟩) c r.cost fire
  obtain ⟨n, m⟩ := e.tail
  obtain ⟨p, t, s⟩ := find_seat (b := ⟨b.x, ξ⟩) h.slide.brief e.journey.right e.journey.ride.ok_right
    (to_glint k c.ok r.cost.low) m
  have unreached := h.unreached (filter_all _ => (¡(e.tail_price m)).trans_lt (¡low).2)
  have neg : Ev (NegativeShot sky w z p) :=
    filter_all _ => ⟨¡(e.exit_launch t), ¡(Bud.equal s.time h.slide.time (eq_ev _)),
      ¡(Bud.equal s.place h.slide.place (eq_ev _)), ¡(s.nz), by
        change ∀ _, _ → ¬ circuit.Reaches p.node _
        rw [¡(t.1.node)]
        exact ¡unreached⟩
  refine ⟨n, _, ⟨r, c, t.1, s, ?_, ?_⟩, neg⟩
  · exact filter_all _ => singleton_wing ¡ClearDay.off ¡(h.target) ¡neg
  · have g : Ev (0.6*Splan < volts.aG) := by upar
    exact filter_all _ => one_link (((¡(e.tail_price m)).trans (¡low).1).trans_lt ¡g)

lemma NegativePlate.expose (h : NegativePlate τ a b n p)
    (x : Exposed b.x a u ξ) (g : axisErr ξ (directionCov sky p.shot) ≺[ly] 1) :
    ∃ v W, Entry τ a v W ∧ OnBeam a ⟨b.x, ξ⟩ (W.f.beam g₀ W.t) ∧
      Seat τ n W.t W.f .unstable p :=
  have ⟨_, y, _⟩ := x
  have z : Slide p.anchor (p.sight .unstable) ⟨b.x, ξ⟩ :=
    ⟨h.slide.std, h.slide.ok, .mk h.slide.glint.pos g⟩
  have ⟨_, e, k⟩ := fire_log (b := ⟨b.x, ξ⟩) h.era h.range.cost y
  ⟨_, _, e, k, h.ticket,
    (e.journey.right.view_iff e.journey.ride.ok_right).mpr
      (z.hit (to_glint k e.flash.ok e.flash.low).symm)⟩

end

/-! ## Gate conclusion -/

variable {G : Hy Gate}

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

namespace Nominee
variable (h : Nominee u b i w z)
include h

lemma stamp (c : Era b.time τ) (g : Ev (G ∈ circuit.gates))
    (t : Ev (w.t = sky.p.gateTime G + j*cal.P)) :
    Stamp G (i+j) := by
  have std : Std YY G :=
    (Sky.std.map fun d => (d.c.gates : Set Gate)).of_mem_finite
      (.of_forall (Finset.finite_toSet _)) g
  have d : Brief (cal.time (i+j)) b.time := by
    apply Close.limit (y := sky.p.gateTime G) (d := .fine) _ (by ustd [Sky.std, std])
    refine Close.of_real (h.slide.time.limit.real.congr ?_)
    filter_upwards [t] with _ t
    rw [t, Calendar.time, Int.cast_add]
    ring
  exact ⟨g, c.cycle (d.symm.near c.ok)⟩

lemma align (k : Backed e n x) (a : AliveCycle x.echo)
    (t : Ev (w.t = x.sight.t + j*cal.P)) (echo : Ev (x.echo=i+j))
    (p : Ev (x.sight.e.1 = w.e.1))
    (g : axisErr ξ (cov sky.g w.t x.sight.e) ≺[ly] 1) :
    Slide x.echo x.sight ⟨b.x, ξ⟩ :=
  have s := k.slide (k.cycle_iff.mp a)
  ⟨s.std, s.ok, .mk (h.slide.glint.pos.trans (.of_eq (filter_all _ => by
    simp only [castBeam, ¡p, ¡t, ¡echo, Int.cast_add, add_mul]
    rw [add_assoc, add_comm (↑j * cal.P) _]))) (Dust.Has.congr g (by
      filter_upwards [t, Sky.firm] with _ t f
      simp only [castBeam]
      rw [← Echo.cov_eq (P := cal.P) f.per.metric _ _ j, t, add_sub_cancel_right]))⟩

lemma out_frame (c : Era b.time τ)
    (t : Ev (w.t = sky.p.gateTime G + j*cal.P))
    (p : Stamp G (i+j))
    (e : Ev (G.Emits ∧ z ≠ none ∧ w.e = sky.p.ray (.arm (.away G)))) :
    Framed b.x b.k (outFace G (i+j)) := by
  have k := away ((p.mem.and e.left).mono circuit.mem_emitters.mpr) (i+j)
  have r : Ev ((output G (i+j)).sight.e = w.e) := eq_ev_symm e.right.right
  apply k.outgoing c (h.high e.right.left)
  apply h.align k p.alive t (eq_ev _) (r.mono (congrArg Prod.fst))
  exact Dust.Has.congr (d := .fine) h.slide.axis (r.mono fun e => by rw [e])

lemma in_frame (T : Hy Terminal) (c : Era b.time τ) (r : Range a)
    (t : Ev (w.t = sky.p.gateTime T.gate + j*cal.P))
    (p : Stamp T.gate (i+j))
    (x : Exposed b.x a u ξ) :
    let q : Hy Phase := sky.p.ray (.arm (.into T))
    Ev (q.1 = w.e.1) → axisErr ξ (cov sky.g w.t q) ≺[ly] 1 →
      Framed b.x ξ (inFace T.gate (i+j) T.slot) :=
  have ⟨_, y, _⟩ := x
  have k := gates_in T p
  fun pos g => k.incoming r.cost (b := ⟨b.x, ξ⟩) c y
    (h.align k p.alive t (eq_ev _) pos g)

end Nominee
end

/-! ## Album reduction -/

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery]

/-- Remaining task, film and partial-passage estimates for
one cluster. -/
def PlateTask :=
  ∀ [Scale] {τ a b n p}, NegativePlate τ a b n p →
    ∀ u : Hy ℝ, Exposed b.x a u b.k → ∃ F W, Lantern b.x a u sky p.shot F W

lemma Nominee.album [Scale] (h : Nominee u b i w z)
    (c : Era b.time τ) (r : Range a) (task : PlateTask) :
    Album b.x b.k a u sky w.t w.e z := by
  refine ⟨by ustd [Sky.std, h.slide.std, h.std], ClearDay.clear,
    h.target.and h.slide.nz, h.slide.axis, h.red, ?_, ?_⟩
  · intro ξ x
    obtain ⟨_, _, q, y⟩ := h.input c r x
    exact ⟨_, q.ticket.std, y, q.slide.axis, task q u x⟩
  · intro g j x
    have p := h.stamp c x.left x.right
    exact ⟨_, p, h.out_frame c x.right p, fun k _ => h.in_frame ⟨g, k⟩ c r x.right p⟩

theorem album_reduction (task : PlateTask) : AlbumAPI where
  in_price := by
    intro _ g _ i _ _
    exact in_price ⟨g, i⟩
  out_nonred := out_nonred
  view := by
    intro _ x k a u c std m g
    have r : Range a := ⟨⟨c.ok, ev_chain (by upar) m.left, m.right⟩, std, m.left⟩
    obtain ⟨_, _, _, h⟩ := nominate (b := ⟨x, k⟩) (era c) g
    exact ⟨_, _, _, _, h.album (era c) r task⟩

end

/-! ## Clean invoice at the final cut -/

variable {α β : Hy Foil} {c c' : Hy Arc} {z' : Hy Train}

section
open scoped Ultra.LocalTactic
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

lemma Runs.booth (h : Runs τ l r f z') (q : Booth τ n l f .stable α) :
    ∃ γ : Hy Foil, Train.lBooth z' τ f z'.n γ :=
  scan_up h.path.std (fun k => ∃ γ : Hy Foil, Train.lBooth z' τ f k γ)
    (by show_local)
    ⟨_, q.swap (h.start q.seat) (eq_ev_symm h.path.left)⟩
    (fun _ j _ => ⟨_, h.outArc j⟩)
    (ev_refl _)

lemma Express.rings (h : Express τ a l r f) (d : Long l r)
    (x : Booth τ n l f .stable α) (y : Booth τ m r f .unstable β) :
    Rings a (f.beam g₀ r) β.clean := by
  obtain ⟨p, g⟩ := h.journey.train d x.seat.tag
  have i := ev_refl p.n
  obtain ⟨γ, q⟩ := g.booth x
  have w : Leg _ _ _ _ _ _ _ :=
    ⟨g.trip i, (g.path.mid i).long, q, y.swap (g.stop y.seat) (eq_ev_symm g.path.right)⟩
  obtain ⟨u, -, k⟩ := w.tones h.cost (h.fast.mono (g.path.fst i).left (g.path.snd i).right)
  refine ⟨u, ?_⟩
  uswap k
  exact g.path.right.mono (congrArg _)

end

/-! ## Extracting the final cut -/

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue]
  [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Scale]

/-- Lit arc over the last bridge. -/
structure Canal (τ : Hy Trial) (n : Hy Node) (c : Hy Arc) : Prop where
  arcade : Arcade τ c
  fired : Ev c.Fired
  dst : Ev (c.dst=n)

/-- Fast journey including a cut (a lit arc, with
incoming momentum accurate to cost), ending at a ticket
through that bridge. Can reissue through another cut with the
same title. -/
structure Slipway (τ : Hy Trial) (a : Hy ℝ) (n : Hy Node) (p : Hy Still)
    (l r : Hy ℝ) (f : Hy Track) (c : Hy Arc) : Prop where
  express : Express τ a l r f
  from_ : ∃ (m : Hy Node) (α : Hy Foil), Booth τ m l f .stable α
  to_ : Seat τ n r f .unstable p
  canal : Canal τ n c
  lit : Illumed f c
  within : Within l r c.time

end

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

namespace Entry
variable (h : Entry τ a v W)
include h

lemma distinct (k : Tail W.t W.f (some n)) :
    Ev (W.p.link.dst ≠ n) := by
  have y := h.pout.journey
  have p := h.pin.py.le.and h.pin.yt.le
  have q := y.snap p h.pin.next
  have a := (y.init p).reaches h.pin.py h.snap.head q.tail
  have b := (y.last p).reaches h.pin.yt q.head k
  filter_upwards [a, b, q.valid] with _ a b y e
  rw [e] at a
  obtain ⟨g, d⟩ := circuit.reaches_link y
  exact d (g.antisymm (b.trans a))

lemma slipway (k : Seat τ n W.t W.f .unstable p) :
    ∃ c, Slipway τ a n p W.p.time W.t W.f c := by
  obtain ⟨z, g⟩ := h.pout.journey.train h.pin.pt h.snap.head
  have b := h.snap.board_right
  obtain ⟨_, y⟩ := b.golden h.snap.era
  have q := b.booth y
  have i : Ev (z.n-1+1=z.n) := by
    filter_upwards [g.start q.seat, g.stop k, h.distinct k.tag] with _ u v d
    rw [u, v] at d
    have h := ne_of_apply_ne _ d
    omega
  have j := i.mono le_of_eq
  refine ⟨_, h.pout, ⟨_, _, q⟩, k,
    ⟨g.arcade j, g.fired (g.main_start q.seat h.dst) (g.enter q.seat) q.opened y.whole j, ?_⟩,
    g.see j, (g.path.within j).brief (.of_eq (eq_ev_symm (g.time j)))⟩
  exact filter_all _ => by rw [¡(g.dst j), ¡i, ¡(g.stop k)]

end Entry

omit [Cal.Program] [Annual] [Drum] [Orrery] in
lemma Canal.seal (d : Canal τ n c) : Seal .stable τ n c.r.page := by
  uswap d.arcade.right.sealed
  exact d.dst

namespace Slipway
variable (h : Slipway τ a n p l r f c)
include h

lemma last : Express τ a c.time r f :=
  h.express.part h.within.1.le h.within.2.le (ev_refl _)

lemma passage : Passage τ n c.time r f c.right p :=
  ⟨h.canal.seal.ticket, h.to_.1, h.lit, h.to_.2, h.last.journey.clean, h.within.2⟩

lemma turn : Sprocket (c.r.clean.diff c.l.clean) :=
  h.canal.arcade.turn h.last.journey.left.live h.canal.fired

lemma rings : Rings a (f.beam g₀ c.time) c.l.clean :=
  have ⟨_, _, q⟩ := h.from_
  (h.express.part (ev_refl _) h.within.1.le h.within.2.le).rings h.within.1 q
    ⟨h.canal.arcade.left, h.canal.arcade.show_left h.lit⟩

lemma stage : Stage (f.beam g₀ c.time) c.r.clean :=
  have ⟨_, q⟩ := h.rings
  have k := h.canal.arcade.pair
  ⟨h.canal.seal.read.sharp, q.near.trans (.of_eq k.right.right.left), eq_ev_symm k.right.left⟩

lemma peer (k : Canal τ n c') (g : Ev (OneLink n))
    (t : Close .fine (c'.right.title .stable) (c.right.title .stable)) :
    Slipway τ a n p l r f c' :=
  have ⟨d, s, _⟩ := h.express.journey.floats.peer h.canal.arcade k.arcade h.canal.fired k.fired
    (filter_all _ => by simpa [¡(h.canal.dst), ¡(k.dst)] using ¡g) t h.within h.lit
  ⟨h.express, h.from_, h.to_, k, s, h.within.brief d⟩

end Slipway
end

/-! ## Projecting from a seam -/

/-- Position and covector from a box point. -/
def project (C : Cell) (g : Met) (s t : ℝ) (w : BP) : V 3 × V 4 :=
  let q := pRay g s (C.dir w) t
  (q.1, cov g t q)

lemma Tilt.project_eq {C : Cell} {P s t : ℝ} {g w : Met} {z : BP} (h : Tilt P g w)
    (d : Through g (tube 0.1327) s (C.dir z) t) :
    project C g s t z = project C w s t z := by
  simp only [project, pRay, h.same d]
  rw [h.cov_eq]; exact d.mem _ right_mem_uIcc

lemma project_tends {α : Type} {l : Filter α}
    {C : Cell} {g : Met} {s t : ℝ} {w : BP} {C' : α → Cell} {g' m' : α → Met} {P s' t' : α → ℝ}
    (lite : Lite l g' g (tube 0.1327)) (metric : TendsCOn 12 l g' g (tube 0.1327))
    (tilt : ∀ᶠ i in l, Tilt (P i) (g' i) (m' i))
    (dir : TendsCAt 3 l (fun i => (C' i).dir) C.dir w)
    (hs : Tendsto s' l (𝓝 s)) (ht : Tendsto t' l (𝓝 t))
    (d : Through g (tube 0.1327) s (C.dir w) t) :
    TendsCAt 3 l (fun i => project (C' i) (m' i) (s' i) (t' i)) (project C g s t) w := by
  have x := (tendsCAt_const hs).prodMk (dir.prodMk (tendsCAt_const ht))
  have p := x.andThen (d.lives.tends (by decide) (by decide)
    (fun _ e => (metric _ (d.mem _ e)).of_le (by decide))
    (fun _ e => lite.eventually_regular _ (d.mem _ e))).1
  have q := p.andThen (cd_normed d.lives.finish.2).tendsCAt
  have f := q.andThen contDiffAt_fst.tendsCAt
  have z := ((tendsCAt_const ht).prodMk f).andThen (txCLE 3).contDiff.contDiffAt.tendsCAt
  have k := d.mem _ right_mem_uIcc
  have X := (z.andThen ((metric _ k).of_le (by decide))).prodMk
    (q.andThen contDiffAt_snd.tendsCAt)
  have G := f.prodMk (X.andThen
    (cd_wav (lite.regular _ k).sliced d.lives.p_finish.2).tendsCAt)
  refine G.congr ?_ (.of_forall fun _ => rfl)
  filter_upwards [tendsto_fst.eventually tilt,
    (tendsto_fst.prodMk x.tendsto).eventually (lite.eventually_through d)] with i h a
  exact h.project_eq a

/-- Focusing aperture. -/
def Focal (C : Cell) (g : Met) (s t : ℝ) (w : BP) : Prop :=
  ‖w‖ < C.win.outer ∧ Through g (tube 0.1327) s (C.dir w) t

lemma Focal.stable {C : Cell} {g : Met} {s t : ℝ} {w : BP} (h : Focal C g s t w)
    (k : ContinuousAt C.dir w) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball w r, Focal C g s t z := by
  have a := continuous_norm.continuousAt.tendsto.eventually (gt_mem_nhds h.1)
  have b := (tendsto_const_nhds.prodMk_nhds (k.tendsto.prodMk_nhds tendsto_const_nhds)).eventually
    ((isOpen_throughSet g (open_tube _)).eventually_mem h.2)
  exact Metric.eventually_nhds_iff_ball.mp (a.and b)

lemma Echo.project_eq {P s t : ℝ} {g : Met} (h : Bichar.shift P g = g)
    (C : Cell) (i : ℤ) :
    project C g (s-i*P) (t-i*P) = project C g s t := by
  funext
  simp only [project, pRay, Echo.ray_eq h, Echo.cov_eq h]

section
variable [Cal.Device] [Built] [Bench] [Stock] [Venue] [Stone] [Scope]

def play [UIdx] (τ : Trial) (n : Node) (p : Still) (t : ℝ) :=
  project (reel τ n).cell (wind τ) (cal.time p.shot.a.i) (t-p.anchor*cal.P)

variable [Scale] [CellAPI] [Cal.DeviceOK] [Sky]

lemma Ticket.focal (h : Ticket τ n .unstable p) (q : Shows .unstable p r f)
    (g : Floats l r f) (w : Raw (reel τ n))
    (hi : Ev (cal.time p.idx ∈ Icc l r)) :
    Ev (Focal (sky.cell n) sky.g (cal.time p.shot.a.i) p.shot.time (photo p.shot.wing)) := by
  have d := (g.seam g.follows.right q (h.std.map fun z => z.a.i) hi).2
  let v : Hy Sight := ⟨cal.time p.shot.a.i, (sky.cell n).dir (photo p.shot.wing)⟩
  have k : View (cal.time p.idx) f p.anchor v := by
    refine ⟨by unfold v; ustd [std_cal_time, Sky.std, h.std_node, h.std], ?_, d.trans (.of_eq ?_)⟩
    · simp only [speck, Still.idx, v, Calendar.time, Int.cast_add, add_mul,
        add_sub_cancel_left, sub_self]
      exact Dust.fine.zero
    · filter_upwards [h.stays, h.node, w.base_valid] with _ s e b
      change pRay sky.g _ (p.shot.a.direction ..) _ = _
      rw [e]
      exact (b.facts.good s.good).seam
  filter_upwards [h.stays, w.base_valid, g.join hi g.follows.right k q] with _ s b z
  refine ⟨?_, z.through.mono shell_sub⟩
  change ‖End.unstable.embed _‖ < _
  rw [End.norm_embed]
  exact s.good.1.trans b.chart.larger

variable [Cal.Program]

lemma Ticket.film (h : Ticket τ n .unstable p) (k : Cabin τ)
    (s : Slide p.anchor (p.sight .unstable) b)
    (d : Ev (Focal (sky.cell n) sky.g (cal.time p.shot.a.i) p.shot.time (photo p.shot.wing))) :
    let F : Hy (BP → V 3 × V 4) := play τ n p b.time
    ∃ (F₀ : Hy (BP → V 3 × V 4)) (r : Hy ℝ), Std YY F₀ ∧ Std YY r ∧ Ev (0 < r) ∧
      Ev (F₀ ∘ photo = sky.film p.shot) ∧
      Ev (TendsCOn 3 (onFiber YY) @F F₀ (Metric.ball (photo p.shot.wing) r)) := by
  have w := k.raw h.mem
  have box := filter_all _ => (¡(w.box)).convergence ¡(w.base_valid)
  have ex := filter_all _ => (¡d).stable (((¡box).dir (¡d).1.le).contDiffAt.continuousAt)
  change Ev _ at box ex
  rw [Std.ev_exists (k := YY) (by ustd [Sky.std, std_cal_time, h.std_node, h.std])] at ex
  obtain ⟨r, sr, hr⟩ := ex
  refine ⟨project (sky.cell n) sky.g (cal.time p.shot.a.i) p.shot.time, r,
    by ustd [Sky.std, std_cal_time, h.std_node, h.std], sr, hr.left, ?_, ?_⟩
  · exact h.node.mono fun e => by dsimp only; rw [← e]; rfl
  · have st : Std YY (cal.time p.shot.a.i) := by ustd [std_cal_time, h.std]
    filter_upwards [box, hr, k.lite, k.metric, k.tilt.fiber YY,
      (Close.refl (d := .fine) _).fiber st, s.time.fiber] with _ box hr j k tilt x y z hz
    have q := hr.2 _ hz
    exact project_tends j k tilt ((box.dir q.1.le).of_le (by decide)) x y q.2

end

lemma Step.to_surface [Scale] {d : Dust} {o : Hy ℝ} {m : Hy Met} {M : Medium o m}
    (h : Step M d s (f s) t (f t)) (q : Close d t r) :
    Glint d (f.beam m t) (onRay m r (pRay m s (f.dir s) r)) := by
  have k := (Alike.refl h.left).ray M h.start h.lim (.refl s) q
  refine ((h.endpoint.symm.trans k).glint M h.finish q).trans ?_
  simp only [Track.dir, pRay_normed]
  exact Glint.to_dir (f := fun _ => ray m s (f s) r) k.right _

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

lemma Express.fast_clean (h : Express τ a l r f) :
    FastBeat (wind τ) a l r f :=
  (h.journey.left.fast h.cost h.journey.ride h.fast).fast

namespace Slipway
variable (h : Slipway τ a n p l r f c)
include h

lemma cabin : Cabin τ := h.last.journey.left.cabin
lemma raw : Raw (reel τ n) := h.cabin.raw h.to_.1.mem

lemma focal :
    Ev (Focal (sky.cell n) sky.g (cal.time p.shot.a.i) p.shot.time (photo p.shot.wing)) :=
  h.to_.1.focal h.to_.2 h.last.journey.floats h.raw h.passage.r_mem

lemma decoded :
    Ev ((reel τ n).cell.dir ((reel τ n).sample f p.idx) = f.dir (cal.time p.idx)) := by
  obtain ⟨_, k, x, y⟩ := h.passage.left.both h.to_.1
  have z := h.passage.spell h.cabin k.1 x y
  exact filter_all _ => ((¡(z.samples)) _ (right_mem_Icc.mpr
    (cal.time_strictMono.le_iff_le.mp ¡(h.passage.between.le)))).2

lemma focus (g : OnBeam a b (f.beam g₀ r)) :
    let y : Hy (V 3 × V 4) := play τ n p b.time ((reel τ n).sample f p.idx)
    ‖y.1 - sp b.x‖ ≲[sub] hh ^ a ∧ axisErr b.k y.2 ≲[sub] hh ^ a := by
  have u := h.last
  have z : Glint u.cost.dust b (f.beam g₀ r) := g.2
  have k := u.journey.left.fast u.cost u.journey.ride u.fast
  have w := k.step h.passage.r_mem k.right (h.to_.1.brief h.to_.2).symm
  let y : Hy (V 3 × V 4) := play τ n p b.time ((reel τ n).sample f p.idx)
  have j : Glint u.cost.dust b ⟨tx b.time y.1, y.2⟩ := by
    refine z.trans (((u.journey.left.meet u.cost).glint k.finish w.right).trans
      ((w.to_surface z.time.symm).trans (.of_eq ?_)))
    filter_upwards [h.cabin.tilt, h.decoded] with _ t d
    have e : cal.time p.shot.a.i = cal.time p.idx-p.anchor*cal.P := by
      simp [Still.idx, Calendar.time, add_mul]
    rw [← d]
    simp only [y, play, e, Echo.project_eq t.medium_periodic]
    rfl
  have pos : Close u.cost.dust y.1 (sp b.x) := by simpa only [sp_tx] using j.pos.sp.symm
  exact ⟨pos, j.axis⟩

end Slipway

/-- Our set of seam samples. -/
def Catchment (τ : Hy Trial) (a : Hy ℝ) (n : Hy Node) (p : Hy Still) (w : Hy BP) :=
  ∃ (l r : Hy ℝ) (f : Hy Track) (c : Hy Arc),
    Slipway τ a n p l r f c ∧ @w = (fun [UIdx] => (reel τ n).sample f p.idx)

lemma NegativePlate.lantern {u : Hy ℝ} (h : NegativePlate τ a b n p)
    (e : Exposed b.x a u b.k)
    (neg : Negative a p.shot.wing.2 (Catchment τ a n p)) :
    Lantern b.x a u sky p.shot (play τ n p b.time) (Catchment τ a n p) where
  film := by
    obtain ⟨_, _, k, -, p⟩ := h.expose e h.slide.axis
    obtain ⟨_, z⟩ := k.slipway p
    exact p.1.film z.cabin h.slide z.focal
  sample ξ x g := by
    obtain ⟨_, _, k, y, p⟩ := h.expose x g
    obtain ⟨_, z⟩ := k.slipway p
    exact ⟨_, ⟨_, _, _, _, z, rfl⟩, z.focus y⟩
  near w hw := by
    obtain ⟨_, _, _, _, z, E⟩ := hw
    change @w = _ at E
    subst w
    exact z.passage.r_sample z.cabin
  negative := neg

end

/-! ## Terminal seam

Between a slipway's arc (last cut) and final ticket,
consider the seams at the bends: the seams specified
by the arc's right sash peeler and by the terminal ticket.
-/

section
variable [Scale]

lemma Range.range (h : Range a) : Ev (0.09 ≤ a ∧ a ≤ 0.32) :=
  h.low.and h.cost.high

namespace Raw
variable {w : Hy Reel} (h : Raw w) {i j : Hy ℤ}
include h

lemma one_le_rate : Ev (1 ≤ w.rate) := ev_chain (by upar) h.rate.left

lemma fade (d : Long (w.seam i) (w.seam j)) : w.fade i j ≺[ly] 1 := by
  have k := d.huge.mono (filter_all _ => le_mul_of_one_le_left
    (sub_nonneg.mpr ¡(d.le)) ¡(h.one_le_rate))
  simp only [Reel.fade, neg_mul, Real.exp_neg]
  ugrow [k.exp.one_strict, le_trans (Budget.level_le_poly _ _) k.exp.poly_log_le]

lemma fade_open (d : SpanTime (w.seam i) (w.seam j)) (m : Flash a) :
    Ev (w.fade i j < hh ^ (a - 0.01)) := by
  have g := (d.lower h.ok (show Std YY (Param.t/2) by upar) (by upar)).pos
  have r : Ev (1 ≤ Param.t * w.rate) := ev_chain (by upar) h.cost.left
  filter_upwards [h.ok.pos, g, h.ok.L_pos, m.high, r, h.one_le_rate] with _ p g l a' r c
  rw [Reel.fade, Real.rpow_def_of_pos p, Real.exp_lt_exp,
    show Real.log hh = -L by simp [L]]
  linarith only [mul_pos (zero_lt_one.trans_le c) g, mul_le_mul_of_nonneg_right r l.le,
    mul_le_mul_of_nonneg_right a' l.le, l]
end Raw
end

abbrev Arc.sash (c : Arc) := c.r.page.sash
abbrev Arc.start (c : Arc) : Address := ⟨c.right.idx, c.r.page.addr.x⟩
abbrev Arc.mismatch (c : Arc) := c.r.clean.diff c.l.clean

lemma Close.embed {d : Dust} {x y : Hy Wing} (e : End) (h : Close d x y) :
    Close d (e.embed x) (e.embed y) := by
  cases e
  · exact (h.fst.pair h.snd).pair (.refl _)
  · exact (h.fst.pair (.refl _)).pair h.snd

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

namespace Slipway
variable (h : Slipway τ a n p l r f c)
include h

omit [Cal.Program] [Orrery] in
lemma open_left : Opened c.right := h.canal.seal.opened

lemma inbound : Inbound (reel τ n) c.right.idx p.idx f :=
  h.passage.inbound h.cabin h.open_left

lemma issued :
    Close .fine ((reel τ n).tap .stable p.idx f)
      ((reel τ n).unit * c.right.title .stable) :=
  .of_real (h.passage.issued h.cabin h.open_left)

lemma short (hi : Ev (hh ^ (a - 0.01) ≤ (reel τ n).fade c.right.idx p.idx)) :
    Ev (p.shot.wing.1 = 0) := by
  by_contra m
  have q := h.passage
  have d := q.matched h.cabin h.open_left (ev_not.mpr m)
  have len := d.duration h.cabin q.right.mem (q.left.dated q.showsL) (q.right.dated q.showsR)
  have k := len.move (q.left.brief q.showsL) (q.right.brief q.showsR)
  exact ev_not.mp ((h.raw.fade_open k h.express.cost).mono not_le.mpr) hi

lemma cheap (m : Range a)
    (lo : Ev ((reel τ n).fade c.right.idx p.idx ≤ hh ^ (a - 0.01))) :
    Charge (a - 0.011) ‖((reel τ n).sample f p.idx).1.2‖ :=
  h.inbound.faded m.std m.range
    (h.last.fast_clean.mono h.passage.l_idx h.passage.r_idx) lo

/-! ## Neighboring samples share this cut

The `factor` tolerance at the final seam suffices for identifying
the incoming title. Thus the two cuts are peers; the second
slipway can substitute the first cut. -/

lemma collateral {l' r' : Hy ℝ} {g : Hy Track} {c' : Hy Arc}
    (k : Slipway τ a n p l' r' g c')
    (one : Ev (OneLink n))
    (near : ((reel τ n).sample g p.idx).1.1 - ((reel τ n).sample f p.idx).1.1 ≲[ly]
      (reel τ n).fade c.right.idx p.idx ^ (0.001 : ℝ)) :
    Slipway τ a n p l' r' g c := by
  have z : Close .fine ((reel τ n).tap .stable p.idx g) ((reel τ n).tap .stable p.idx f) :=
    .of_real (h.inbound.factor _ near)
  have q := (h.issued.symm.trans (z.symm.trans k.issued)).real.tiny
  simp only [← mul_sub] at q
  refine k.peer h.canal one (.of_real ?_)
  change _ - _ ≺[ly] 1
  ugrow [q, h.raw.unit]

omit [Cal.Program] [Orrery] in
lemma peel : Peeler (reel τ n) .stable c.sash c.start := by
  uswap h.canal.seal.read
  exact h.canal.seal.index.mono (fun e => congrArg (Address.mk · _) e)

omit [Cal.Program] [Orrery] in
lemma time : Ev (c.time = c.sash.time) :=
  eq_ev_symm h.canal.arcade.pair.right.left

lemma final (z : Ev (p.shot.wing.1 = 0)) :
    Close .fine ((reel τ n).sample f p.idx) (bp 0 0 p.shot.wing.2) :=
  (h.passage.r_sample h.cabin).trans (.of_eq (z.mono fun e => by rw [← e]; rfl))

lemma snapshot (z : Ev (p.shot.wing.1 = 0)) {ρ : Hy ℝ} (s : Std YY ρ)
    (x : Ev (‖c.right.shot.wing‖ < ρ)) (y : Ev (‖p.shot.wing‖ < ρ)) :
    Snapshot (reel τ n) ρ a p.idx c.sash c.start p.shot.wing.2 f :=
  have q := h.passage
  have l := h.time.mono le_of_eq
  ⟨q.spell h.cabin s x y, q.travel.mono l
    (ev_chain (h.time.mono ge_of_eq) q.r_mem.left) q.r_idx,
    h.last.fast_clean.mono l q.r_idx,
    (q.l_sample h.cabin).trans (h.canal.seal.echo.symm.embed _),
    h.final z⟩

lemma hatch : Stage (f.beam g₀ c.sash.time) c.sash.face :=
  ⟨h.stage.sharp, (Close.of_eq (h.time.mono (fun e => by rw [e]))).trans h.stage.near, eq_ev _⟩

lemma toll : Rings a (f.beam g₀ c.sash.time) c.l.clean := by
  obtain ⟨u,v⟩ := h.rings
  refine ⟨u, ?_⟩
  uswap v
  exact h.time.mono (congrArg _)

end Slipway
end

lemma Fades.lim {E : Hy ℝ} {q q₀ : Hy Side} {F : Hy Flare} {z : Hy (V 3)}
    (h : Fades E q₀ F) (small : Ev (0 ≤ E ∧ E ≤ 1)) (d : Dim z)
    (near : Close .fine q q₀) :
    Lim ‖F.d (z,q)‖ :=
  (h.chart z q d.norm near).2.2.1.val.trans (.of_le
    (small.mono (fun p => Real.rpow_nonneg p.1 _))
    (filter_all _ => Real.rpow_le_one (¡small).1 (¡small).2 ¡(show Ev (0 ≤ 1-haze) by upar)))

/-- Stationarity fit, at a specific sample. -/
def Impression [Scale] (a : Hy ℝ) (F : Hy Flare) (Ψ : Hy (V 3 → ℝ)) (w : Hy BP) :=
  ∃ z : Hy (V 3), ‖z‖ ≺[ly] 1 ∧ Develops a F w z ∧
    ‖gradY Ψ z - gear Ψ z • F.d (z, w.2)‖ ≲[sub] hh ^ a

section
variable [Cal.Device] [Cal.Program] [Built] [Bench] [Stock] [Venue]
    [Scope] [Stone] [Colors] [Annual] [Drum] [Ribbons] [Orrery] [Scale]

lemma Slipway.impression {E : Hy ℝ} {F : Hy Flare} (h : Slipway τ a n p l r f c)
    (j : Fades E p.shot.wing.2 F) (small : Ev (0 ≤ E ∧ E ≤ 1))
    (k : Focused (reel τ n) a p.idx c.sash F f) :
    Impression a F c.mismatch ((reel τ n).sample f p.idx) :=
  have d : Dim (c.sash.window f) := h.hatch.dim
  have w := j.lim small d (h.passage.r_sample h.cabin).snd
  have ⟨_, tone⟩ := h.toll
  ⟨_, d.norm, k.1, (h.hatch.stationary tone h.turn w k.2).2⟩

/-! ## Conclusion -/

lemma NegativePlate.negative (k : NegativePlate τ a b n p) :
    Negative a p.shot.wing.2 (Catchment τ a n p) := by
  intro w hw
  obtain ⟨_, _, f, c, h, e⟩ := hw
  change @w = _ at e
  subst w
  let E : Hy ℝ := (reel τ n).fade c.right.idx p.idx
  by_cases hi : Ev (hh ^ (a - 0.01) ≤ E)
  · right
    have z := h.short hi
    obtain ⟨ρ, ⟨s, -, box⟩, x, y⟩ := h.passage.left.both k.ticket
    have nz : Ev (p.shot.wing.2 ≠ 0) :=
      filter_all _ => fun e => (¡(k.wing)) (Prod.ext ¡z e)
    obtain ⟨F, j, g⟩ := box.flare (j := p.idx) (a := c.start)
      k.range.std k.range.range hi h.peel
      (k.ticket.std.map (fun y => y.wing.2)) nz (h.snapshot z s x y)
    have tiny : E ≺[ly] 1 := h.raw.fade h.passage.between
    refine ⟨E, F, c.mismatch, hi, tiny, j, h.turn, ?_⟩
    have m := Budget.infinitesimal_level_iff.mp tiny 1 (.const 1) (.of_forall one_pos)
    have small : Ev (0 ≤ E ∧ E ≤ 1) :=
      m.mono fun y => ⟨(Real.exp_pos _).le, (abs_lt.mp y).2.le⟩
    intro w hw
    obtain ⟨_, _, _, _, v, e⟩ := hw
    change @w = _ at e
    subst w
    intro near
    have i := h.collateral v k.one near
    exact i.impression j small (g _ (i.snapshot z s x y))
  · exact .inl (h.cheap k.range ((ev_not.mpr hi).mono le_of_not_ge))

omit [Scale] in
theorem makeAlbumAPI : AlbumAPI :=
  album_reduction (fun h _ e => ⟨_, _, h.lantern e h.negative⟩)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Geo.makeAlbumAPI

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo
