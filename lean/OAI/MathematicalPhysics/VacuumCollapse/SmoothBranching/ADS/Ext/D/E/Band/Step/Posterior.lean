module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Audit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Office
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnPacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal.Seam

/-!
# The chamber window, and placing a transaction

ADS dann and F.D9 (positive choke steps).

Seats at one oscillator fibre can detect exact absence and price.
We use this at a positive day

* to carry in initial estimates from a cooler starting record;
* at every step to recognize axial purity in the chamber at the
  angular side of the edit;
* to see the earliest date a fresh equation is needed.

In particular, though the starting record may not even be a valid
retained extension anymore, we can still compare to it. We work by
reading a seat of our current record. Where it belongs to the core
we need only check the seat with empty label.

We check the actual bare record against the chamber solve, by
comparing the fuels in suitable regions and extending prior to
any price comparison (`Prism.temporary`). The rear is special:
though only the fresh equations are needed, they are needed even
where the incoming extension is screened. Here we reason through
one oscillator fibre. See `Prism.receipt`.

Finally, in `Counting.offer`, we explain how to place the transaction
at a choke, with a promise to settle all bills as required in the
aperture. This part is independent of the window calculations per
se: it completes the audit calculation in `Audit`, with a few
specifics on using the choke transaction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Posterior

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Cash
open ZoomCalc Place Engine Engine.Kiln Engine.Aurora
open scoped Classical Engine.ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [E.Size] [Socket] [Zoom]

variable {b : Book}

abbrev Liftable {m : Menu} (x : Packet m) :=
  Lifts (Function.uncurry x)

section
variable (o : Office b) (j : ℕ)

abbrev matinee := (late j).showing o.toJar

structure Window : Prop extends Loom o j where
  theater : o.toJar.Geometry
  sound : (matinee o j).Sound
  admission : (matinee o j).Admission

end

variable {o : Office b} {j : ℕ}
variable {p : ℝ} {X : K4} {f : Packet b.page}

/-- Empty seat almost invariant about the axis. -/
def Chill {m : Menu} (X : K4) (p : ℝ) (f : Packet m) : Prop :=
  ∀ a θ t, Price p (f.seats (north (a, θ, X) t) 0 - f.seats (a, θ, X) 0)

theorem matrix {e} (h : (o.hearth e).Has f) :
    ((e.showing o.toJar).canvas).HasMatrix (Function.uncurry f) :=
  fun i j => (h i j).1

theorem liftable (h : InCabin o j f) : Liftable f :=
  (matrix h.has).regular.width.lifts

theorem accept {d l} (h : InCabin o j f) (i : CartInt l) (n : f.seats d l ≠ 0) :
    (matinee o j).Admits d l := (matrix h.has).carries i n

/-- In the cabin, a core seat that's occupied has label zero.
This is why we can get core estimates via `Chill`. -/
theorem Window.empty (w : Window o j) (h : InCabin o j f) (d) {l} (i : CartInt l)
    (k : channel l.1 ∈ Kin.core) (n : f.seats d l ≠ 0) : l = 0 := by
  have z : l.1 = 0 := by
    change channel l.1 = .base at k
    unfold channel at k
    split at k
    · assumption
    split at k <;> cases k
  refine Prod.ext z ((accept h i n).zero ?_ z)
  intro g
  apply n
  refine zero_of_price fun p => w.latch.here_seat h _ _ ?_ d.1 d.2.1 l
  intro a θ
  have z' : f a (θ, d.2.2) = 0 := by
    by_contra u
    exact g.elim (fun t => t rfl) (h.vault u).2
  rw [z']
  exact .zero

namespace Window

variable [FourierTheory] (w : Window o j)
include w

private theorem cold_seat (c : InCabin o j f) (z : Chill X p f) (a θ) :
    Price p ((off o f).seats (a, θ, X) 0) := by
  have k : channel ((0 : Label b.page).1) = .base := ite_eq_left rfl
  have h : channel ((0 : Label b.page).1) ∈ Kin.ret := .inl k
  rw [off, linear_seats.map_sub, Pi.sub_apply, Pi.sub_apply, w.latch.out_keep c _ _ .zero,
    w.latch.out_tone c .zero _ .zero, ite_eq_left h, pitch, ite_eq_left h, coin, k, zero_div, add_zero]
  let F (t : K) := f.seats (north (a, θ, X) (2 * K.pi / b.mz * t)) 0
  let y := f.seats (a, θ, X) 0
  let east : K →ₗ[K] Air := LinearMap.single K (fun _ : Fin 3 => K) 1
  have line : Lifts (fun t => 2 * K.pi / b.mz * t) := (LiftsOn.const _).mul .id
  have n : Lifts (fun t => north (a, θ, X) (2 * K.pi / b.mz * t)) :=
    ((LiftsOn.const a).add (line.linear east)).pair (.const _)
  have r : Lifts F := (n.pair (.const 0)).post (lifts_seat (liftable c))
  have g := price_fourierCoeffZ ((r.sub (.const y)).restrict _)
    (fun t _ => z a θ _) 0
  rw [fourierCoeffZ_sub, fourierCoeffZ_const _ .zero, ite_eq_left rfl] at g
  exact g.sub_symm

omit [FourierTheory] in
theorem toll_keep (c : InCabin o j f) (k)
    (h : ∀ a θ l, CartInt l → channel l.1 ∈ k → Price p (f.seats (a, θ, X) l)) :
    Here X (p - b.tiny) (keep k f) := by
  have e : Here X (p - handle o) (keep k f) := by
    apply w.latch.here ((w.select _).closed c)
    intro a θ l hl
    rw [w.latch.out_keep c _ _ hl]
    split
    · exact h a θ l hl ‹_›
    · exact .zero
  exact fun a s => (e a s).mono (sub_le_sub_left w.handle _)

/-- Indeed we can charge for axial violation in the core
by comparing the empty seat to its average. -/
theorem melt (c : InCabin o j f) (z : Chill X p f) :
    Here X (p - b.tiny) (off o (keep .core f)) := by
  rw [w.latch.off_keep c]
  have u := w.owe.closed c
  apply w.toll_keep u
  intro a θ l hl k
  by_cases n : (off o f).seats (a, θ, X) l = 0
  · rw [n]; exact .zero
  rw [empty w u _ hl k n]
  exact w.cold_seat c z _ _

end Window

theorem seats_stencil {m : Menu} (x : Packet m) (f : K4 → K) (d l) :
    (stencil f x).seats d l = f d.2.2 • x.seats d l := by
  have h : stencil f x = fun v z => ((algebraMap K KC) ∘ f) z.2 • x v z :=
    funext fun _ => funext fun _ => (IsScalarTower.algebraMap_smul ..).symm
  rw [h, seats_mask, Function.comp_apply, IsScalarTower.algebraMap_smul]

abbrev dawnPay (b : Book) := b.f * b.page.v 233.51

/-- On the initial record, we use facts that don't depend on
preparing a retained packet. The payment on the first day's
senior rays is considered in `ray`. -/
structure Frost (o : Office b) (Y₀ : Page b) : Prop where
  lifts : Liftable (total Y₀)
  cold {X : _} : X ∈ fund o.a → Chill X (dawnPay b) (total Y₀)
  exact {X : _} {p : _} : X ∈ fund o.a → ¬ b.dial.Admit b.ann 790 X →
    Chill X p (total Y₀)
  ray (d) {l} : CartInt l → channel l.1 ∈ senior 1 →
    Price (dawnPay b) (Packet.seats (m := b.page) (total Y₀) d l)
  venue {X : _} : X ∈ fund o.a → ∀ a t, o.oracle.venue (a + Pi.single 1 t) X = o.oracle.venue a X

section
variable [FourierTheory]

theorem wake_seats (o : Office b) (Y : Page b) (d) {l} (hl : CartInt l) :
    (wake o Y).seats d l = Packet.seats (total Y) d l -
      if l = 0 then o.oracle.venue d.1 d.2.2 else 0 := by
  refine (fourierCoeffZ_sub _ (fun _ => o.oracle.venue d.1 d.2.2) l).trans
    (congrArg (_ - ·) ?_)
  rw [fourierCoeffZ_const _ hl]
  split <;> simp only [*]

namespace Frost
variable {Y Y₀ : Page b} (r : Frost o Y₀)
variable (fly : Liftable (total Y))

def NearTotal (Y Y₀ : Page b) (X : K4) (p : ℝ) :=
  Here (m := b.page) X p (total Y - total Y₀)

omit [Socket] [FourierTheory] in
theorem nearTotal (h : Price p (Y - Y₀)) :
    NearTotal Y Y₀ X p := by
  intro a w
  change Price p ((Y.1 a X + _) - (Y₀.1 a X + _))
  rw [add_sub_add_comm]
  exact (h.fst a X).add (h.snd a _)

omit [Socket] [FourierTheory] in
theorem outside {D} (h : Within D (Y - Y₀)) (x : X ∉ D) :
    NearTotal Y Y₀ X p := by
  intro a w
  change Price p ((Y.1 a X + _) - (Y₀.1 a X + _))
  rw [add_sub_add_comm]
  change Price p (((Y - Y₀).1 a X) + (Y - Y₀).2 a _)
  rw [h.1 a X x, h.2 a _ x, zero_add]
  exact .zero

include r fly

private theorem compare_seat (h : NearTotal Y Y₀ X p) (a θ l) :
    Price p (Packet.seats (total Y) (a, θ, X) l - Packet.seats (total Y₀) (a, θ, X) l) := by
  rw [← Pi.sub_apply, ← Pi.sub_apply, ← linear_seats.map_sub]
  have g : Liftable (total Y - total Y₀) := fly.sub r.lifts
  exact price_seat (d := (a, θ, X)) (f := Function.uncurry (total Y - total Y₀)) g
    (fun _ _ => h _ _) l

private theorem chilled (x : X ∈ fund o.a) (z : Chill X p (total Y₀))
    (h : NearTotal Y Y₀ X p) : Chill X p (wake o Y) := by
  intro a θ t
  rw [wake_seats _ _ _ .zero, wake_seats _ _ _ .zero]
  simp only [north]
  rw [r.venue x a t, sub_sub_sub_cancel_right]
  exact (r.compare_seat fly h _ _ _).sub_trans
    ((z a θ t).sub_trans (r.compare_seat fly h _ _ _).sub_symm)

variable (w : Window o j) (g : Gauze o j Y)
include w g

/-- Price the current day's wrapped core violation using
a pointwise comparison to the initial record.
We only invoke the initial chill estimate within the chamber. -/
private theorem cold_core
    (z : X ∈ fund o.a → Chill X p (total Y₀))
    (h : NearTotal Y Y₀ X p) :
    Here X (p - b.tiny) (off o (keep .core (face o j Y))) := by
  rw [w.face_core g]
  apply w.melt g.weft.cabin
  intro a θ t
  rw [warp, seats_stencil, seats_stencil]
  change Price p (cloth o.a j X • _ - cloth o.a j X • _)
  rw [← smul_sub]
  by_cases e : cloth o.a j X = 0
  · rw [e, zero_smul]
    exact .zero
  have i := w.wrap_fund (w.cloth_supp e)
  exact ((w.cloth_lid.price X).smul (r.chilled fly i (z i) h a θ t)).mono (zero_add _).ge

/-- Thus exact effect outside the aperture used so far. -/
theorem ice
    (h : Within {X | Age.Admit b j X} (Y - Y₀)) :
    Only {X | Age.Admit b j X} (off o (keep .core (face o j Y))) := by
  intro a z hx
  have i : ¬b.dial.Admit b.ann 790 z.2 := by
    have l := (Age.α_range (w.time (t := j) le_rfl (by linarith only))).2
    intro n
    apply hx
    exact n.mono b.yr.nextScale.Δ_pos.le (by
      rw [← map_ofNat K.real]
      exact K.real_strictMono.monotone (l.trans (by norm_num)))
  exact zero_of_price fun q => (r.cold_core fly w g (p := q + b.tiny)
    (fun x => r.exact x i) (outside h hx) a z.1).mono (add_sub_cancel_right ..).ge

omit g w in
private theorem cold_senior (h : Price (dawnPay b) (Y - Y₀)) (d) {l} (hl : CartInt l)
    (k : channel l.1 ∈ senior 1) :
    Price (dawnPay b) ((wake o Y).seats d l) := by
  have n : l ≠ 0 := fun e => Set.disjoint_left.mp Slots.rays_core k.2
    (e.symm ▸ (show channel ((0 : Label b.page).1) ∈ Kin.core from ite_eq_left rfl))
  rw [wake_seats _ _ _ hl, ite_eq_right n, sub_zero]
  rw [← sub_add_cancel (Packet.seats (total Y) d l) (Packet.seats (total Y₀) d l)]
  exact ((r.compare_seat fly (X := d.2.2) (nearTotal h) d.1 d.2.1 l).add (r.ray d hl k))

/-- And an initial cache. -/
theorem cache
    (h : Price (dawnPay b) (Y - Y₀)) (e : j = 1) :
    Cache o j (face o j Y) := by
  subst j
  have t := g.weft.cabin
  have seed : Rung.fee b.page 1 = b.page.v 233.5 * Rung.factor := by
    rw [Rung.fee_succ, Rung.fee_zero]
  apply w.deposit (w.guard g).cabin
  · exact fun a z => (r.cold_core fly w g r.cold (nearTotal h) a z.1).mono
      (by step_cash b [seed.le])
  have raw : Price (dawnPay b - b.tiny) (keep (senior 1) (warp o 1 Y)) := by
    intro v z
    refine w.toll_keep (X := z.2) t _ ?_ v z.1
    intro a θ l hl k
    rw [warp, seats_stencil]
    exact ((w.cloth_lid.price _).smul (r.cold_senior fly h _ hl k)).mono (zero_add _).ge
  have m := w.costume.after w.retain
  rw [face, clothTT, m.keep t]
  exact (m.price ((w.select _).closed t) raw).mono (by step_cash b [seed.le])

end Frost

end

/-! ## Earliest fresh occupation and slot separation -/

omit [E.Size] [Socket] in
theorem channel_ray {m : Menu} {e : Code m K} {r}
    (h : channel e = .ray r) : e ≠ 0 ∧ e.Single ∧ e.point = r := by
  unfold channel at h
  split at h
  · cases h
  split at h
  · cases h
    exact ⟨‹_›, ‹_›, rfl⟩
  · cases h

namespace Window

variable (w : Window o j) {r : Ray b.page} {d : SeatPoint}
include w

private theorem acceptsRay (hf : InCabin o j f) {l} (i : CartInt l)
    (k : channel l.1 = .ray r) (n : f.seats d l ≠ 0) :
    ∃ c, (matinee o j).Active d c r.node.job ∧
      (matinee o j).Hit d c r.node.job r := by
  obtain ⟨z, s, rfl⟩ := channel_ray k
  obtain ⟨c, _, _, y⟩ := (accept hf i n).entry z
  have g := (w.admission.grammar.single y s).2.2
  exact ⟨c, g.active, g.hit⟩

private theorem born {c} (a : (matinee o j).Active d c r.node.job)
    (h : (matinee o j).Hit d c r.node.job r) :
    Fuzzy (b.ann.level d.2.2) (o.a.depth (o.a.birth c r.node)) := by
  obtain ⟨q, p, _⟩ := w.theater.seating.center a.lit a.slot.window
  have i : Price (b.py (j + 0.2)) (o.a.intercept c r q) := by
    rw [← (w.theater.seating.seated p).intercept]
    exact h.onRay
  rw [← p.screen, Atlas.screen, w.shutter_level p.stalls.2]
  exact (w.theater.layout.born r a.slot.works p.stalls
    (i.high w.py_toll.1)).2

private theorem activated (hf : InCabin o j f) (y : guests j f = f) {l} (i : CartInt l)
    (n : f.seats d l ≠ 0) :
    d.2.2 ∈ rail o.a (j - 0.39) := by
  obtain ⟨r, k, t⟩ := (w.latch.keep_eq hf _).mp y _ _ i n
  obtain ⟨c, a, h⟩ := w.acceptsRay hf i k n
  refine (w.born a h).trans_right (w.depth_anti.antitone
    (le_trans ?_ (w.theater.layout.later r.node a.slot.works)))
  rw [map_sub, map_natCast, real_scientific]
  exact sub_le_sub (Nat.cast_le.mpr t) (by norm_num)

private theorem only {D} (hf : InCabin o j f)
    (h : ∀ d l, CartInt l → f.seats d l ≠ 0 → d.2.2 ∈ D) :
    Only D f := by
  intro a z i
  refine zero_of_price fun p => ?_
  rw [← add_sub_cancel_right p (handle o)]
  refine w.latch.here hf _ _ ?_ a z.1
  intro a θ l j
  have : f.seats (a, θ, z.2) l = 0 := of_not_not fun n => i (h _ _ j n)
  rw [this]
  exact .zero

theorem gap (hf : InCabin o j f) (y : guests j f = f) :
    Only (rail o.a (j - 0.39)) f :=
  w.only hf (fun _ _ => w.activated hf y)

omit w [E.Size] [Socket] [Zoom] in
theorem senior_time {m : Menu} {c : Channel m} (h : c ∈ senior j) :
    ∃ r, c = .ray r ∧ r.node.job.date.val < j := by
  rcases h.1 with h₁ | ⟨r, k, t⟩
  · exact (Set.disjoint_left.mp Slots.rays_core h.2 h₁).elim
  exact ⟨r, k, lt_of_le_of_lt r.node.birth t⟩

private theorem booked {c job} (a : (matinee o j).Active d c job)
    (h : job.date.val < j) : Age.Admit b j d.2.2 := by
  obtain ⟨q, p, _⟩ := w.theater.seating.center a.lit a.slot.window
  rw [← p.screen, Atlas.screen, Age.admit_pocket w.regular (w.shutter_pocket p.stalls.2)]
  refine (Age.book_older a.slot.booked h).perturb (f_pos b) ?_
  have e : o.toJar.booth c d q 3 = (o.a.lensAt c).port q 3 := add_zero _
  rw [← e]
  exact (w.theater.seating.seated p).view.2

theorem older (hf : InCabin o j f) (y : keep (senior j) f = f) :
    Only {X | Age.Admit b j X} f := by
  apply w.only hf
  intro d l i n
  obtain ⟨_, k, t⟩ := senior_time ((w.latch.keep_eq hf _).mp y _ _ i n)
  obtain ⟨_, a, _⟩ := w.acceptsRay hf i k n
  exact w.booked a t

omit w [E.Size] [Socket] in
private theorem kid_today {a : Atlas b} {c} (n : Node b.page)
    (e : n.job.date.val < n.date.val) :
    a.birth c n = (n.date.val : K) := by
  cases n using Node.cases with
  | root _ => exact (lt_irrefl _ e).elim
  | kid => rfl

/-- A fresh equation before the belt can't come from a child.
It is actually at a slot that admits no senior rays at all. -/
private theorem early (x : d.2.2 ∉ zone o j)
    (hf : InCabin o j f) {l} (i : CartInt l) (k : channel l.1 ∈ Kin.fresh j)
    (n : f.seats d l ≠ 0) :
    ∃ c g, (matinee o j).Active d c g ∧ j ≤ g.date.val := by
  obtain ⟨r, k, t⟩ := k
  obtain ⟨c, a, h⟩ := w.acceptsRay hf i k n
  refine ⟨c, _, a, ?_⟩
  by_contra! e
  apply x
  refine (w.born a h).trans_right (w.depth_anti.antitone ?_)
  rw [kid_today r.node (e.trans_le t), map_sub, map_natCast, real_scientific]
  exact (sub_le_self _ (by norm_num)).trans (Nat.cast_le.mpr t)

/-- Thus even through a disc, no incoming senior contribution.
This disc is for the fibre (all labels). -/
theorem blocked {g : Packet b.page} (x : d.2.2 ∉ zone o j)
    (hf : InCabin o j f) {l} (i : CartInt l) (k : channel l.1 ∈ Kin.fresh j)
    (n : f.seats d l ≠ 0)
    (hg : InCabin o j g) (y : keep (senior j) g = g) {d'} (e : d' ∈ disc o.wide d) :
    ∀ l', CartInt l' → g.seats d' l' = 0 := by
  obtain ⟨c, z, a, t⟩ := w.early x hf i k n
  intro l' i'
  by_contra n'
  obtain ⟨_, k', t'⟩ := senior_time ((w.latch.keep_eq hg _).mp y _ _ i' n')
  obtain ⟨_, a', _⟩ := w.acceptsRay hg i' k' n'
  have v := w.admission.sturdy.wide a.lit e
  have u := (w.theater.seating.unique w.sound w.sound (v.active.mp a) a').2
  exact (not_lt_of_ge (u ▸ t)) t'

end Window

theorem Frost.icebox [FourierTheory] {Y Y₀} (r : Frost o Y₀)
    (fly : Liftable (total Y)) (w : Window o j) (g : Gauze o j Y)
    (h : Within {X | Age.Admit b j X} (Y - Y₀)) :
    Only {X | Age.Admit b j X} (unpaid o j Y) := by
  have x := (w.guard g).cabin
  rw [unpaid, owing, w.splitHost x, w.owe.add]
  have senior := (w.select (senior j)).closed x
  exact (r.ice fly w g h).add
    (w.owe.only senior (w.older senior (w.latch.keep_keep x _)))

/-! ## The early guest residual after dressing -/

abbrev CompanionSeats (o : Office b) (f g : Packet b.page) (d : SeatPoint) : Prop :=
  center f = center g ∧ ∀ d' ∈ disc o.wide d,
    ∀ l, CartInt l → f.seats d' l = g.seats d' l

/-- Locality of `pressure`: see the oscillator mean and
a fibre germ. -/
def Interior (o : Office b) (j : ℕ) : Prop :=
  ∀ {f g}, Thread o j f → Thread o j g → ∀ d, CompanionSeats o f g d →
    ∀ l, CartInt l → (pressure o f).seats d l = (pressure o g).seats d l

namespace Scale

variable (s : Scale o j) (w : Window o j) (h : Interior o j)
variable {x : Packet b.page} (broad : Thread o j x) (thin : Thread o j (dress o j x))
include s w broad

private theorem room {d : SeatPoint} (m : d.2.2 ∉ zone o j)
    (hf : InCabin o j f) {l} (i : CartInt l) (k : channel l.1 ∈ Kin.fresh j)
    (n : f.seats d l ≠ 0) :
    CompanionSeats o (dress o j x) x d := by
  have y := broad.cabin
  constructor
  · rw [← s.center_core (s.costume.closed y), s.dress_core y, s.center_core y]
  · intro d' e l' i'
    have z := w.blocked m hf i k n ((s.select _).closed y) (s.latch.keep_keep y _) e l' i'
    rw [dress, linear_seats.map_sub, Pi.sub_apply, Pi.sub_apply, seats_stencil,
      z, smul_zero, sub_zero]

include h thin in
/-- Therefore the extra crop on senior rays doesn't affect
guest residuals at all. -/
theorem dressed_pressure :
    guests j (pressure o (dress o j x)) = guests j (pressure o x) := by
  have R : Broad (zone o j) (cid b) :=
    fun X u _ z => s.rail_wide (by linarith only [s.plenty]) _ u (disc_anti s.breadth_cid z)
  have v := s.pressure_closed broad
  have y := s.pressure_closed thin
  apply sub_eq_zero.mp
  rw [← (s.select _).sub]
  have f := s.sub y v
  have g : Agrees (zone o j) (pressure o (dress o j x) - pressure o x) 0 := by
    apply Agrees.zero_iff.mpr
    refine s.pressure_germ thin broad R ?_
    intro a z p
    rw [dress, Pi.sub_apply, Pi.sub_apply, stencil, Pi.sub_apply, Pi.one_apply,
      s.tassel_one (s.rail_anti (by linarith only) p), sub_self, zero_smul, sub_zero]
  apply s.latch.ext ((s.select _).closed f) s.zero
  intro d l i
  rw [s.latch.out_keep f _ _ i, seats_zero, Pi.zero_apply, Pi.zero_apply]
  split
  · by_cases u : d.2.2 ∈ zone o j
    · refine zero_of_price (fun p => s.latch.here_seat f _ _ ?_ d.1 d.2.1 l)
      intro a θ
      rw [g a _ u]
      exact .zero
    · by_contra n
      have z := h thin broad d (s.room w broad u f i ‹_› n) _ i
      exact n (by rw [linear_seats.map_sub, Pi.sub_apply, Pi.sub_apply, z, sub_self])
  · rfl

omit broad in
theorem heated {Y} (g : Gauze o j Y)
    (p : Through (span o.a j (coreTime j)) (dry b 5) (pressure o (clothTT o j Y))) :
    Interior o j → Fired o j (face o j Y) := by
  intro h
  have r := s.guard g
  have thin : Thread o j _ := r.toSkein.cut (by step_cash b [])
  have broad : Thread o j _ := (s.drape g).cut (by step_cash b [])
  refine ⟨r, ?_, ?_⟩
  · refine ((p.weaken ?_).restrict s.belt_span).transfer
      (s.pressure_germ thin broad ?_ s.face_belt)
    · step_cash b [Rung.seed_le b.page (dusk b)]
    · exact fun _ x _ z => s.belt_wide _ x (disc_anti s.breadth_cid z)
  · rw [face, s.dressed_pressure w h broad thin]
    exact ((s.select _).through (s.pressure_closed broad) p).weaken
      (by step_cash b [Rung.seed_le b.page (dusk b)])

end Scale

/-! ## Record to chamber solve -/

structure Alike (D : Set K4) (k k' : Page b) : Prop where
  ground (a) : Set.EqOn (k.1 a) (k'.1 a) D
  packet : Agrees D k.2 k'.2

section
variable (o : Office b) (j : ℕ)

abbrev ShadowTunnel := span o.a j (coreTime j)

abbrev Logs : Page b → Prop :=
  (Room o j).Paid (o.rig.furnace (.mac none)) .bare

abbrev shard (x : Packet b.page) : Page b := x.spill o.oracle.venue

/-- Besides `Scale`, these are the facts we need about the mac solve itself here. -/
structure Prism : Prop extends Loom o j where
  forge : Forge o (late j) (.mac none)
  candle : o.Candle (matinee o j) .warm
  mask_wave {f x} : Lid b f → (Room o j).Wave x → (Room o j).Wave (stencil f x)
  logs {x} : Thread o j x → Logs o j (shard o x)
  vacancy : Through (fund o.a) (dry b 8) (bake o.rig 0).F
  stress_closed {x} : Thread o j x → InCabin o j (stress o.rig x)
  toll : 10^5 * o.oracle.w ≤ dot b
  venue_met : (Room o j).Met o.oracle.venue
  venue_move : b.Flowing o.oracle.venue
  venue_real (a x i k) : star (o.oracle.venue a x i k) = o.oracle.venue a x i k
  mask_move {f x} : Lid b f → b.Moving x → b.Moving (stencil f x)

/-- We replay a shadow solution as a mac solve at `x`
accurately in `D` (a chamber region). This gives stress
and optics comparisons. -/
structure Replay (Y : Page b) (D : Set K4) (x : Packet b.page) : Prop where
  fit :
    let Z := start o (.mac none) .bare (shard o x)
    Through D (dry b 6) (total Z - total Y)
  stress : Through D (dry b 5) (pressure o x)
  cone (a z) : z ∈ o.oracle.Ω → z.1 ∈ D →
    Price (dry b 6) ((bake o.rig x).J a z - (out o .bare Y).J a z)

end

omit [Socket] in
private theorem mean_here {x y : Packet b.page} (a X)
    (h : ∀ θ, x a (θ, X) = y a (θ, X)) :
    Clock.mean (x a) X = Clock.mean (y a) X := by
  unfold Clock.mean
  rw [funext h]

omit [Socket] in
theorem Alike.trans {D} {u v w : Page b} (h : Alike D u v) (h' : Alike D v w) :
    Alike D u w :=
  ⟨fun a => (h.ground a).trans (h'.ground a), h.packet.trans h'.packet⟩

omit [Socket] in
theorem Alike.restrict {D D'} {u v : Page b} (h : Alike D u v) (e : D' ⊆ D) :
    Alike D' u v :=
  ⟨fun a => (h.ground a).mono e, h.packet.restrict e⟩

omit [Socket] in
theorem twin_shards {D} {x y : Packet b.page} (h : Agrees D x y) :
    Alike D (shard o x) (shard o y) :=
  ⟨fun a _ i => congrArg (_ + ·) (mean_here _ _ fun _ => h a _ i),
   fun a z i => congrArg₂ (· - ·) (h a z i) (mean_here _ _ fun _ => h a _ i)⟩

namespace Prism
variable (r : Prism o j) {Y : Page b} (h : Warp o j Y (warp o j Y))
include r h

private theorem ground (a) :
    Set.EqOn ((shard o (clothTT o j Y)).1 a) (Y.1 a) (awning o.a j) := by
  intro X i
  have g := congrFun (congrFun (r.center_tt h.weft.cabin) a) (0, X)
  change Clock.mean ((clothTT o j Y) a) X = Clock.mean _ X at g
  change _ + Clock.mean ((clothTT o j Y) a) X = _
  rw [g, mean_here _ _ (fun _ => h.agrees a _ i), wake, total, Clock.mean_sub, Clock.mean_add,
    Clock.mean_inert, Clock.mean_inert, h.legal.wave.mean, add_zero, Pi.sub_apply, add_sub_cancel]

variable [Geo.PostTheory] [ElemTheory] [Axis.Theory]
variable [RawTheory] [GraftTheory] [BoilerTheory] [AfterTheory]
variable (z : ClearAir o j Y (warp o j Y))
variable (t : Thread o j (clothTT o j Y))
include z t

/-- Light a temporary solve that agrees with the chamber solver
through the shadow tunnel but with global high-price comparison
to the actual bare record. -/
private theorem temporary :
    ∃ k, Logs o j k ∧ Alike (ShadowTunnel o j) (shard o (clothTT o j Y)) k ∧
      k.1 = Y.1 ∧
      (o.kilnRun k).Close o.oracle.Ω (dry b 6) (out o .bare Y) := by
  obtain ⟨f, l, c, s⟩ := r.span_filter
  let u := clad o (.mac none) .bare Y
  have a : Logs o j u := r.forge.paid h.legal _ _
  let v := shard o (clothTT o j Y)
  have d : Logs o j v := r.logs t
  let k : Page b := (Y.1, u.2 - stencil f (u.2 - v.2))
  have m : Logs o j k :=
    ⟨a.metric,
      r.forge.wave_sub a.wave (r.mask_wave l (r.forge.wave_sub a.wave d.wave)),
      a.price.sub (stencil_price (a.price.sub d.price) l)⟩
  refine ⟨k, m, ⟨fun a => (r.ground h a).mono r.core_awning, ?_⟩, rfl, ?_⟩
  · intro a w i
    change v.2 a w = u.2 a w - f w.2 • (u.2 a w - v.2 a w)
    rw [c w.2 i, one_smul, sub_sub_cancel]
  · have p : Price (dry b 7) (u - k) := by
      constructor
      · change Price _ (Y.1 - Y.1)
        rw [sub_self]; exact .zero
      · change Price _ (u.2 - (u.2- _))
        rw [sub_sub_cancel]
        exact Through.mask z l s
    rw [← r.forge.fuel_out h.legal]
    refine ((r.forge.lit _).stability m a p.sub_symm).mono
      (le_trans ?_ (sub_le_sub_left r.toll _))
    step_cash b [Rung.seed_le b.page (dusk b)]

private theorem replay {D x} (hx : Thread o j x) (wide : WideZ D)
    (d : D ⊆ ShadowTunnel o j)
    (e : Agrees D x (clothTT o j Y)) :
    Replay o Y D x := by
  obtain ⟨k, g, s, w, p⟩ := r.temporary h z t
  have f := (twin_shards e).trans (s.restrict d)
  have a := r.candle (r.logs hx) g wide f.ground f.packet
  constructor
  · intro Z X i u θ
    change Price _ (((shard o x).1 u X + (o.kilnRun _).y u _) - (Y.1 u X + Y.2 u _))
    rw [f.ground u i, w, add_sub_add_left_eq_sub, a.wave u _ i]
    exact p.y u _
  · have l : D ⊆ fund o.a :=
      d.trans (r.core_awning.trans (r.awning_wrap.trans r.wrap_fund))
    have lt : dry b 6 ≤ dry b 8 := by step_cash b [Rung.seed_le b.page (dusk b)]
    have v : Through D (dry b 6) (stress o.rig x) :=
      (((through p.F).pass ((h.bare.restrict l).weaken lt)).transfer a.F).sub
        ((r.vacancy.restrict l).weaken lt)
    intro X i u θ
    refine (r.latch.pay_law.here (r.stress_closed hx) (v X i) u θ).mono
      (le_trans ?_ (sub_le_sub_left r.handle _))
    step_cash b [Rung.seed_le b.page (dusk b)]
  · intro u y hy i
    change Price _ ((o.kilnRun _).J u y - _)
    rw [a.J u y hy i]
    exact p.J u y hy

omit t in
/-- From the chamber fuel comparison through to the replay,
including enough for both the host and guest residuals. -/
theorem receipt (g : Gauze o j Y) (s : Scale o j) (w : Window o j) (i : Interior o j) :
    Fired o j (face o j Y) ∧
    Replay o Y (belt o.a j (coreTime j)) (face o j Y) := by
  have wide : Thread o j _ := (r.drape g).cut (by step_cash b [])
  have slim : Thread o j _ := (r.guard g).toSkein.cut (by step_cash b [])
  exact ⟨s.heated w g (r.replay h z wide wide ⟨_, r.core_wide⟩ .rfl (.refl _)).stress i,
    r.replay h z wide slim ⟨_, r.belt_wide⟩ r.belt_span r.face_belt⟩

end Prism

/-! ## Making the glazed window -/

theorem total_has {Y : Page b} {e}
    (s : (o.hearth e).space.Stable)
    (h : Legal o e Y) : (o.hearth e).Has (total Y) :=
  Hearth.Has.add s h.met h.wave.has

theorem total_liftable {Y : Page b} {e t} (g : Forge o e t)
    (h : Legal o e Y) : Liftable (total Y) :=
  have s := (g.lit .bare).full.stable
  (total_has s h).lifts_uncurry s

namespace Prism
variable (r : Prism o j) {Y : Page b}
include r

private theorem wake_moves (h : OnBeat b Y) : b.Moving (wake o Y) := by
  intro a a' φ d v _ e X hx
  simp only [wake, total, Pi.sub_apply, Pi.add_apply, inert]
  rw [h.1 d hx, h.2 d e hx, r.venue_move d hx, map_sub, map_add]

private theorem warp_real (h : Whole b Y) :
    companion (warp o j Y) = warp o j Y := by
  funext a z i k
  change star (cloth o.a j z.2 • wake o Y a z i k) = _
  rw [star_smul, star_trivial]
  simp only [wake, total, Pi.sub_apply, Pi.add_apply, inert, Matrix.sub_apply, Matrix.add_apply]
  rw [star_sub, star_add, h.1, h.2, r.venue_real]
  rfl

variable [Axis.Theory]

private theorem wake_met (h : Legal o (late j) Y) :
    Packet.Met (Room o j) (wake o Y) where
  has :=
    have s := (r.forge.lit .bare).full.stable
    (total_has s h).sub s r.venue_met
  symm a z := ((h.symm a _).add ((r.forge.lit .bare).wave_symm h.wave a z)).sub
    ((r.forge.venue a).symm _)
  sliced a := by
    rw [wake, total, Clock.osc_sub, Clock.osc_add, Clock.osc_inert, Clock.osc_inert,
      zero_add, sub_zero, h.wave.osc]
    exact h.wave.sliced a

/-- The wrapping `warp` does indeed give a packet
to work with in the cabin. -/
theorem gauze (h : Legal o (late j) Y) (b' : OnBeat b Y) (w : Whole b Y) :
    Gauze o j Y := by
  have m := r.mask_met r.cloth_lid (r.wake_met h)
  refine ⟨h, b', w, ⟨⟨m.has, m.symm, r.mask_move r.cloth_lid (r.wake_moves b'), ?_⟩, m⟩,
    r.warp_real w⟩
  intro a z n
  apply r.wrap_vault
  exact of_not_not fun e => n (r.support a z e)

end Prism

/-! ## Placing the transaction

Here's the offer we can make, locally in the chamber: a gauge
command (slots for actual launches separately) and transaction
session payments, to go with a given incoming state.

We can certify the resulting posterior, **even as we vary the
submitted star bids**; we need the linear guest audits arranged
(`LaunchPad`) and fresh candidate predictions. Those predictions are at trial packets,
not new actual nonlinear solves. Compare F.D9,
maintenance of the debt estimate.
-/

open Elastic

section
variable (o : Office b) (j : ℕ)

/-- Candidate comparison. Transactions predict residuals
and optical fees at packets that `CalmFit`. -/
structure Play (x a h k gross : Packet b.page) (bill : Microwave.AXJet b.page) : Prop
    extends LaunchPad o j x a h k where
  predicts {v w} : CalmFit o j a h v w →
    Price (rent b j 0.92) (hostResidual o j true (v + w + k) - gross) ∧
    Price (rent b j 0.244) (guestResidual o j true (v + w + k)) ∧
    ∀ p, Walk b p → ∀ u, Price (rent b j 0.33) (opticsFee o (v + w + k) u p - bill u p)

/-- Prices to carry out of the step, and the optical estimate
on its mac solve. -/
structure Collection (x : Packet b.page) (bill : Microwave.AXJet b.page) : Prop where
  harvest : Harvest o j x
  cone {p : _} : Walk b p → b.ann.pocketChart p ∈ lobby o.a j true →
    ∀ w, Price (rent b j 0.33) (opticsFee o x w p - bill w p)

/-- Here's what we get on making an edit, assuming it generates
a candidate comparison on the resulting shadow. -/
structure Offer (Y R : Page b) (a q : Packet b.page) (esc : Escrow o.a) : Prop where
  request : RequestLine o j q
  cleared : Cleared o j a esc
  promise {U h k bill} :
    Gauze o j U → Match o j Y U q → Match o j R U q →
    Play o j (face o j U) a h k (gross o j a esc) bill →
    Collection o j (face o j U) bill

structure Counting : Prop extends Clockwork o j where
  zeal : Zeal.Solves o
  compass : Compass o j
  host {u slack g ceiling} :
    Thread o j u → home j u = u → Only (zone o j) u →
    Zeal.Slack o j slack → Plumb o j ceiling u g → Profitable o j ceiling slack u

end

variable {a c z : Packet b.page}

private theorem supported (h : Zeal.Bill o j c) : AtChoke o j c :=
  fun _ _ i => of_not_not fun n => i (h.supp n)

private theorem Tab.bill (t : FineTab o j c) (s : AtChoke o j c) : Zeal.Bill o j c :=
  ⟨t.cabin, fun n => of_not_not fun i => n (s _ _ i), t.tt, t.host, t.owes, t.real⟩

namespace Counting
variable (s : Counting o j)
include s

private theorem slack_zero : Zeal.Slack o j 0 where
  bill := s.tabZero.bill .zero
  core := (s.select _).zero
  mean _ _ := by rw [s.mean.zero]; exact .zero
  pure := by
    intro a k _ _ w _ z _
    rw [Pi.zero_apply, Clock.mode_zero, Pi.zero_apply, w.lin_tested.map_zero, Pi.zero_apply]

private theorem margin {d g slack ceiling fine} (e : ceiling = hostFee b j fine)
    (range : Only (zone o j) d) (plumb : Plumb o j ceiling d g) (h : Zeal.Slack o j slack)
    (settled : Settled o j fine (a - slack)) :
    Margin o j fine a slack d :=
  .inl ⟨settled, (supported h.bill).mono (s.frame_choke.trans s.frame_zone), range,
    fun t k => s.host t k range h (e ▸ plumb)⟩

private theorem adjust (h : Zeal.Soft o j c) (p : Price (rent b j 0.391) c) :
    Goal o j c where
  cabin := h.cabin
  tt := h.tt
  met := h.met
  real := h.real
  weak := p.mono (by step_cash b [Rung.seed_le b.page j])
  host := h.host
  owes := h.off
  strong := ((s.select _).price h.cabin p).mono (by step_cash b [Rung.seed_le b.page j])

variable [Geo.PostTheory] [ElemTheory]

/-- Given comparison margins, do the two audits on a candidate.
This gives both the settlements (useful when starting with blanks)
and the output prices. -/
private theorem check_book {x h k gross bill} (t : Play o j x a h k gross bill)
    (g : Legacy o j z)
    (lo : Margin o j false (pressure o (a + z)) 0 (home j x - (a + z)))
    {T slack} (goal : Goal o j T)
    (hi : Margin o j true (claim o j a T gross) slack (owing o j x - T)) :
    Settled o j false (pressure o (a + z)) ∧
    Settled o j true (claim o j a T gross - slack) ∧
    (Agrees (afterCut o.a j) T 0 → Collection o j x bill) := by
  have l := t.toLaunchPad
  obtain ⟨c, v, w, p⟩ := s.ground l g lo
  obtain ⟨ph, pf, pay⟩ := t.predicts p.toCalmFit
  have b' := s.fineAudit l p goal hi ph pf
  have e := s.earn b'
  refine ⟨c, s.approve b', fun fade => ⟨Scale.harvest l p e fade, ?_⟩⟩
  intro _ hp i u
  exact (s.optics b'.toTest e t.satiety (s.trial_thread l p)
    (Scale.trial_price l p) goal hp i u).sub_trans
    (pay _ hp u)

/-- Place a transaction given incoming candidate comparison.
Compatible with varying the optical program; the promise is
universal over new candidate comparisons. -/
theorem offer {Y R h k bill} (n : Incoming o j Y R)
    (e : a = honor o j (face o j R))
    (t : Play o j (face o j R) a h k 0 bill) :
    ∃ q esc, Offer o j Y R a q esc := by
  let z := unpaid o j R
  have g : Legacy o j z := s.pending n
  have u : a + z = body o j R := by rw [e]; exact split_honor ..

  -- Check the incoming book with blank margins.
  obtain ⟨lo, hi, _⟩ := s.check_book t g
    (by rw [u, body, sub_self]; exact .blank ..) (legacy_goal g)
    (slack := 0) (by unfold z unpaid; rw [sub_self]; exact .blank ..)
  rw [claim, add_zero, sub_zero] at hi

  -- Make the transaction.
  obtain ⟨fine, supp⟩ := s.kerf_fee t.satiety g (s.safeguarded n)
  obtain ⟨c, esc, slack, cash, p, cleared, bill, pay⟩ := s.zeal s.pos s.bound
    t.satiety (fine.bill supp) fine.toEarns (hostFee b j true)
  have adj := s.adjust cash p
  have fine := supported cash.toBill
  obtain ⟨goal, st⟩ := s.roll t.satiety g hi adj pay
  have l := s.request n adj fine
  refine ⟨_, esc, l, cleared, ?_⟩

  -- Promise for a new record.
  intro U _ _ _ f m m' t'
  obtain ⟨ra, na⟩ := s.plumb s.compass n.shadow f m' l
  obtain ⟨rb, nb⟩ := s.plumb_off s.compass n.page f m l rfl
  rw [← u] at ra na
  apply (s.check_book t' g (s.margin rfl ra na s.slack_zero (by rwa [sub_zero]))
    goal (s.margin rfl rb nb bill st)).2.2
  intro v w i
  rw [Pi.add_apply, Pi.add_apply, seam, stencil, i.2.1, zero_smul, zero_add]
  exact fine _ _ (fun k => i.2.2 k.1)

end Counting

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Posterior
