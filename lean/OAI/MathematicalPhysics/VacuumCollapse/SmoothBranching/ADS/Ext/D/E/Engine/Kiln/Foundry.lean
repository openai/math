module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Moat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnArcherAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Authentic

/-!
# Changing retention

For comparing the experiment on the wall, releasing fresh waves,
and retaining the full macroscopic variables (F.D7–9).

First, sufficient conditions for preserving a feedback equation
when only the retention is changed. Second, injecting specifically
the retained part of the output to manufacture a coherent response
at first order.

Then setting up for such transfers with the designed dock and
the seeds from stems; changes of solve about specific inputs,
including the wall step.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

section

open ZoomCalc Place Aurora
open scoped Classical

open Axis
open scoped ArrayFast
variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
  {m : Menu} {b : Book}

/-- For this file we formulate the spectral policies at the label
level. Non-mac retention is neither pure nor single. -/
def Water : Ret → Prop
  | .mac _ => True
  | _ => False

def Pouring (t : Ret) (e : Code m K) : Prop :=
  Water t ∧ e.Single ∧ ¬ t.release e.point.node.date.val

def Coherent (t t' : Ret) (l : Label m) : Prop :=
  (l.1 = 0 → l.2 = 0 ∧ (Water t ↔ Water t')) ∧
  (l.1 ≠ 0 → (Pouring t l.1 ↔ Pouring t' l.1))

abbrev brand (k : Spool m) : Label m := (eh k, gh k)

/-- Transparency through every window. -/
def Mirrors (o : Office b) : Prop :=
  ∀ ⦃k⦄, o.plan.Has k → eh k ≠ 0 →
    ∀ w ∈ o.plan.windows k, ∀ z ∈ w.S, ∀ t t', (Pouring t (eh k) ↔ Pouring t' (eh k)) →
      ∀ f, w.Y (o.rig.dock.buzz t k f) z = w.Y (o.rig.dock.buzz t' k f) z

/-- The checks on changing retention at a single program. -/
structure Spillway (o : Office b) (s : Show o.toJar) : Prop where
  safe : o.rig.dock.Safe
  mirrors : Mirrors o
  sleet : o.Sleet
  fine {F} : (o.house s .warm).Has F → ∀ a, o.plan.FineM (Clock.osc (F a))
  origin {F} : (o.house s .warm).Has F → ∀ ⦃a k X⦄, CartInt k → Clock.mode (F a) k X ≠ 0 →
    ∃ θ, Packet.seats F (a,θ,X) (brand k) ≠ 0

omit [Request] [Design] [Forecast] [Size] [Socket] in
open scoped Matrix in
theorem of_window {w : Window} (g : w.Good) {z} (hz : z ∈ w.S) {u v}
    (h : w.Y u z = w.Y v z) : u (w.chart z) = v (w.chart z) := by
  have j := g.jac_good _ hz
  have m : IsUnit (w.jac z) := (Matrix.isUnit_iff_isUnit_det _).mpr j.isUnit
  have n : IsUnit (w.jac z)ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_transpose]; exact j.isUnit)
  exact n.mul_left_cancel (m.mul_right_cancel
    (smul_right_injective _ g.scale (smul_right_injective _ (inv_ne_zero (g.e _ hz)) h)))

namespace Spillway

variable {o : Office b} {s : Show o.toJar} {t t' : Ret}
variable (p : Spillway o s)

include p

private theorem pure_buzz {k} (hk : o.plan.Has k) (hp : pureMode k) (t : Ret) :
    o.rig.dock.buzz t k = if Water t then id else 0 := by
  cases t with
  | mac => rw [ite_eq_left (by trivial), p.sleet.mac hk hp]
  | wall => rw [ite_eq_right (by simp [Water]), p.sleet.wall hk hp]
  | full => rw [ite_eq_right (by simp [Water]), p.safe.full]; rfl

private theorem nz {k} (hk : o.plan.Has k) : k ≠ 0 :=
  fun e => p.safe.dc (e ▸ hk.mem)

private theorem buzz_tie {k} (hk : o.plan.Has k) (he : Coherent t t' (brand k)) {f}
    (h : o.plan.OnFace k f) :
    o.rig.dock.buzz t k f = o.rig.dock.buzz t' k f := by
  by_cases en : eh k = 0
  · have hp : pureMode k := ⟨en, (he.1 en).1, p.nz hk⟩
    rw [p.pure_buzz hk hp, p.pure_buzz hk hp, (he.1 en).2]
  funext x
  by_cases hx : x ∈ o.plan.face k
  · obtain ⟨w,hw,z,hz,rfl⟩ := p.safe.calibrated.cover k hk x hx
    exact of_window (p.safe.calibrated.good _ hk _ hw) hz
      (p.mirrors hk en w hw z hz t t' (he.2 en) f)
  · rw [p.safe.local_eq t _ hk x f 0 (h.eq_zero hx), p.safe.local_eq t' _ hk x f 0 (h.eq_zero hx),
      ((p.safe.buzz t).linear _ hk.int).map_zero, ((p.safe.buzz t').linear _ hk.int).map_zero]

/-- Trims coincide on streams with support restricted to coherent labels. -/
theorem trim {f} (hf : o.plan.Basic f)
    (co : ∀ ⦃k⦄, o.plan.Has k → Clock.mode f k ≠ 0 → Coherent t t' (brand k)) :
    o.rig.dock.trim t f = o.rig.dock.trim t' f := by
  refine congrArg (f - ·) (Kernel.play_congr fun k hk => ?_)
  by_cases h : Clock.mode f k = 0
  · rw [h, ((p.safe.buzz t).linear _ hk).map_zero, ((p.safe.buzz t').linear _ hk).map_zero]
  · have g : o.plan.Has k := ⟨hk, by_contra fun hn => h (hf.spectrum k hk hn)⟩
    exact p.buzz_tie g (co g h) (hf.face k g)

section
variable [Axis.Theory]

theorem basic {y} (hy : (o.house s .warm).Wave y) (a) : o.plan.Basic (y a) := by
  rw [← Clock.osc_of_mean_zero (hy.mean a)]
  exact (p.fine hy.has a).fineM_basic

variable [FourierTheory]

omit [Axis.Theory] in
theorem mode_osc (f) {k} (hk : o.plan.Has k) :
    Clock.mode (Clock.osc f) k = Clock.mode (f : MP _) k := by
  funext x
  rw [Clock.osc, Clock.mode_sub, Pi.sub_apply, Pi.sub_apply]
  exact sub_eq_self.mpr ((fourierCoeffZ_const (Clock.mean f x) hk.int).trans (ite_eq_right (p.nz hk)))

theorem switch {seed y F}
    (fb : (o.house s .warm).Feedback (o.rig.furnace t) seed y F)
    (co : ∀ a ⦃k⦄, o.plan.Has k →
      Clock.mode (y a) k ≠ 0 ∨ Clock.mode (F a) k ≠ 0 → Coherent t t' (brand k)) :
    (o.house s .warm).Feedback (o.rig.furnace t') seed y F :=
  { fb with
  fixed := by
    intro a
    have hy := p.basic fb.wave a
    have hf := (p.fine fb.has a).fineM_basic
    have ok := p.safe.calibrated
    refine (fb.fixed a).trans (congrArg₂ (·-·)
      (congrArg (seed a + ·) (p.trim (ok.C_response hy).1 ?_))
      (p.trim (ok.T_response hf).1 ?_))
    · intro k hk ne
      refine co a hk (.inl fun h => ne ?_)
      rw [ok.mode_C hy hk.int, h, (p.safe.C.linear _ hk.int).map_zero]
    · intro k hk ne
      refine co a hk (.inr fun h => ne ?_)
      rw [ok.mode_T hf hk.int, p.mode_osc _ hk, h, (p.safe.T.linear _ hk.int).map_zero] }

/-! ## Replanting full feedback -/

omit [Axis.Theory] [FourierTheory] in
theorem replant {seed y F}
    (full : (o.house s .warm).Feedback (o.rig.furnace .full) seed y F)
    (owns : buzz o.rig t seed = seed)
    (wave : (o.house s .warm).Wave (buzz o.rig t y)) :
    (o.house s .warm).Feedback (o.rig.furnace t) (buzz o.rig t y) y F where
  seed := wave
  wave := full.wave
  has := full.has
  fixed a := by
    let A := o.rig.dock.horn.ops.C (y a)
    let B := o.rig.dock.horn.ops.T (Clock.osc (F a))
    have h := full.fixed a
    change y a = _ + (o.rig.dock.ops .full).C _ - (o.rig.dock.ops .full).T _ at h
    rw [p.safe.ops_full] at h
    have z : o.rig.dock.trim t (seed a) = 0 := sub_eq_zero.mpr (congrFun owns a).symm
    have lin := p.safe.linear_trim t
    have j : o.rig.dock.trim t (y a) = o.rig.dock.trim t A - o.rig.dock.trim t B := by
      rw [h, lin.map_sub, lin.map_add, z, zero_add]
    rw [add_sub_assoc]
    exact sub_eq_iff_eq_add'.mp j

end

/-! ## Support -/

omit p in
theorem int_brand {k : Spool m} (hk : CartInt k) : CartInt (brand k) :=
  (cartInt_prod.mp (unpack_reindex.cartInt_iff.mpr hk)).1

theorem origin_mode {F} (hf : (o.house s .warm).Has F)
    {a k} (hk : CartInt k) (hn : Clock.mode (F a) k ≠ 0) :
    ∃ d, Packet.seats F d (brand k) ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  obtain ⟨θ,h⟩ := p.origin hf hk hx
  exact ⟨_,h⟩

omit p [Socket] in
theorem wave_ext [ClockTheory] {f g}
    (hf : o.plan.Basic f) (hg : o.plan.Basic g)
    (eq : ∀ k, o.plan.Has k → Clock.mode f k = Clock.mode g k) : f = g :=
  Clock.ext_mode hf.lifts hf.periodic hg.lifts hg.periodic fun k hk =>
    if hm : k ∈ o.plan.range then eq k ⟨hk,hm⟩
    else (hf.spectrum k hk hm).trans (hg.spectrum k hk hm).symm

theorem buzz_dry {f} (hf : o.plan.Basic f)
    (co : ∀ ⦃k⦄, o.plan.Has k → Clock.mode f k ≠ 0 → Coherent t .full (brand k)) :
    (o.rig.dock.buzz t).play f = 0 := by
  have h := p.trim hf co
  rw [p.safe.trim_full] at h
  exact sub_eq_self.mp h

variable [Axis.Theory] [GraftTheory]

/-- Erasure on pure modes. -/
theorem buzz_pure_zero {y} (hy : (o.house s .warm).Wave y)
    {date} (z : buzz o.rig (.mac date) y = 0)
    (a) {k} (hk : o.plan.Has k) (kn : brand k = 0) :
    Clock.mode (y a) k = 0 := by
  have hz : (o.rig.dock.buzz (.mac date)).play (y a) = 0 := congrFun z a
  have h := p.safe.mode_buzz (.mac date) (p.basic hy a) hk.int
  have kp : pureMode k := ⟨congrArg Prod.fst kn, congrArg Prod.snd kn, p.nz hk⟩
  rw [hz, Clock.mode_zero, p.sleet.mac hk kp] at h
  exact h.symm

theorem mute [ClockTheory] {y} (hy : (o.house s .warm).Wave y)
    {date} (z : buzz o.rig (.mac date) y = 0)
    (only : Routed (m := b.page) (fun _ l => l = 0) y) : y = 0 := by
  funext a
  refine wave_ext (p.basic hy a) .zero (fun k hk => ?_)
  rw [Pi.zero_apply, Clock.mode_zero]
  by_contra hn
  obtain ⟨d,h⟩ := p.origin_mode hy.has hk.int hn
  exact hn (p.buzz_pure_zero hy z a hk (only (int_brand hk.int) h))

end Spillway

/-! ## Transition from wall -/

section
omit [Size] [Socket]
variable {l : Label m}

theorem dry_release_zero : ¬ Pouring (.mac (some 0)) l.1 :=
  fun h => h.2.2 (Nat.zero_le _)

theorem release_to (t) (ht : ¬ Water t) (ne : l.1 ≠ 0) :
    Coherent (.mac (some 0)) t l :=
  ⟨fun h => (ne h).elim, fun _ => iff_of_false dry_release_zero (fun h => ht h.1)⟩

end

namespace Spillway

variable {o : Office b} {s : Show o.toJar}

theorem row_width [RawTheory] {y} (hy : (o.house s .warm).Has y) (a) :
    UniformZ s.canvas.w (y a) :=
  uniform_matrix.mpr fun i j => (hy i j).1.regular.width.freeze a

variable (p : Spillway o s)
include p

theorem mode_pair {y F} (hy : (o.house s .warm).Has y) (hf : (o.house s .warm).Has F)
    {k} (hk : CartInt k) (off : ∀ d,
      Packet.seats y d (brand k) = 0 ∧ Packet.seats F d (brand k) = 0) (a) :
    Clock.mode (y a) k = 0 ∧ Clock.mode (F a) k = 0 := by
  constructor <;> by_contra hn
  · obtain ⟨d,h⟩ := p.origin_mode hy hk hn
    exact h (off d).1
  · obtain ⟨d,h⟩ := p.origin_mode hf hk hn
    exact h (off d).2

variable [Axis.Theory] [FourierTheory]

/-- Transfer a coefficient to wall when no unmarked slot
or single slot occurs. -/
theorem wall {y F}
    (fb : (o.house s .warm).Feedback (o.rig.furnace (.mac none)) 0 y F)
    (off : ∀ d l, CartInt l → (l.1 = 0 ∨ l.1.Single) →
      Packet.seats y d l = 0 ∧ Packet.seats F d l = 0) :
    (o.house s .warm).Feedback (o.rig.furnace .wall) 0 y F := by
  refine p.switch fb ?_
  intro a k hk hn
  have ns : ¬ ((brand k).1 = 0 ∨ (brand k).1.Single) := by
    rintro bad
    obtain ⟨h,g⟩ := p.mode_pair fb.wave.has fb.has hk.int
      (fun d => off d _ (int_brand hk.int) bad) a
    exact hn.elim (· h) (· g)
  exact ⟨fun e => (ns (.inl e)).elim, fun _ =>
    iff_of_false (fun h => ns (.inr h.2.1)) (fun h => h.1)⟩

/-- Transfer the launch on a cutting stage.
On pure modes the erasure of the metric response propagates
to the density because we're linearized at nominal. -/
theorem at_pilot [GraftTheory] [RawTheory] [ClockTheory]
    {seed y F t} (dry : ¬ Water t)
    (fb : (o.house s .warm).Feedback (o.rig.furnace (.mac (some 0))) seed y F)
    (lock : buzz o.rig (.mac (some 0)) y = buzz o.rig (.mac (some 0)) seed)
    (lin : F = libra o.rig y)
    (beg : Routed (fun _ l => l.1 ≠ 0) seed) (tail : Routed (fun _ l => l.2 = 0) y) :
    (o.house s .warm).Feedback (o.rig.furnace t) seed y F := by
  have zap : buzz o.rig (.mac (some 0)) y = 0 := by
    rw [lock]
    funext a
    refine p.buzz_dry (p.basic fb.seed a) ?_
    intro k hk ne
    obtain ⟨d,h⟩ := p.origin_mode fb.seed.has hk.int ne
    exact release_to _ (by simp [Water]) (beg (int_brand hk.int) h)
  refine p.switch fb (fun a k hk ne => release_to _ dry (fun hz => ?_))
  have zero : Clock.mode (y a) k = 0 := by
    by_contra n
    obtain ⟨d,h⟩ := p.origin_mode fb.wave.has hk.int n
    exact n (p.buzz_pure_zero fb.wave zap a hk (Prod.ext hz (tail (int_brand hk.int) h)))
  have fzero : Clock.mode (F a) k = 0 := by
    rw [lin, libra, Clock.mode_lin (row_width fb.wave.has a), zero, RawTheory.L_zero]
  exact ne.elim (· zero) (· fzero)

end Spillway

/-! ## The full-retention projector -/

/-- The EH label either lives behind the transition or
is a spoke label. -/
def Exposed {o : Office b} (s : Show o.toJar) (d : PixelSite) (l : Label b.page) :=
  ¬ s.Open d.2.2 ∨ ∃ k, s.Speaks d k ∧ l = k.word

structure Cast (o : Office b) (s : Show o.toJar) : Prop extends Spillway o s where
  hot : o.Hot
  valid : s.Valid
  spoke {d k} : s.Speaks d k → Show.Read (j := o.toJar) k
  pins : o.Pins s .warm
  shape_zero {l} : CartInt l → l.1 ≠ 0 → ∀ x f, f x = 0 →
    o.rig.dock.buzz (.mac none) (pack (l,0)) f x = 0
  shape {d l} : CartInt l → l.1 ≠ 0 → s.Admits d l → Exposed s d l → ∀ f,
    o.rig.dock.buzz (.mac none) (pack (l,0)) f d.2.2 =
      fig o false d.2.2 l.1 (f d.2.2)

namespace Cast

variable {o : Office b} {s : Show o.toJar}
    (c : Cast o s) {y : Packet b.page} (hy : (o.house s .warm).Wave y)

include c

theorem stable : (o.house s .warm).space.Stable :=
  (c.hot.room c.valid Season.warm_valid (l := .bare)).full.stable

include hy

theorem cast_has (t) : (o.house s .warm).Has (buzz o.rig t y) := by
  simpa only [Clock.osc_of_mean_zero (hy.mean _)] using!
    c.hot.buzz c.valid Season.warm_valid t hy.has

omit c hy in
theorem admits {y} (hy : (o.house s .warm).Has y)
    {d l} (hl : CartInt l) (ne : Packet.seats y d l ≠ 0) : s.Admits d l := by
  by_contra h
  apply ne
  ext i j : 1
  rw [Packet.seats, seat_entry]
  exact by_contra fun n => h ((hy i j).1.carries hl n)

theorem cast_seat {d l} (hl : CartInt l) (ne : l.1 ≠ 0)
    (ex : y.seats d l ≠ 0 → Exposed s d l) :
    (buzz o.rig (.mac none) y).seats d l = fig o false d.2.2 l.1 (y.seats d l) := by
  have h := c.pins.buzz (.mac none) hy.has d.1 d.2.1 l hl ne
  simp only [Clock.osc_of_mean_zero (hy.mean _)] at h
  refine (congrFun h d.2.2).trans ?_
  by_cases n : y.seats d l = 0
  · rw [c.shape_zero hl ne _ _ n, n, fig_zero]
  exact c.shape hl ne (admits hy.has hl n) (ex n) _

theorem no_gh (ex : Routed (Exposed s) y) :
    Routed (fun _ l => l.1 = 0 → l.2 = 0) y := by
  intro d l hl nz e
  rcases ex hl nz with nl | ⟨k,ksp,rfl⟩
  · exact (admits hy.has hl nz).zero nl e
  · exact ((c.spoke ksp).ne e).elim

variable [Axis.Theory] [GraftTheory]

theorem cast_angle (ex : Routed (Exposed s) y) (a)
    {k} (hk : CartInt k) (en : eh k = 0) :
    Clock.mode (buzz o.rig (.mac none) y a) k = Clock.mode (y a) k := by
  have mode := c.basic hy a
  rw [buzz, c.safe.mode_buzz _ mode hk]
  by_cases z : Clock.mode (y a) k = 0
  · rw [z, ((c.safe.buzz _).linear _ hk).map_zero]
  obtain ⟨_,nz⟩ := c.origin_mode hy.has hk z
  have kp : o.plan.Has k := ⟨hk, by_contra fun n => z (mode.spectrum k hk n)⟩
  rw [c.sleet.mac kp ⟨en,c.no_gh hy ex (Spillway.int_brand hk) nz en,c.nz kp⟩]
  rfl

variable [ClockTheory]

omit hy [Axis.Theory] [GraftTheory] in
private theorem ext {f} (hf : (o.house s .warm).Has f) (a)
    (z : ∀ k, CartInt k → Clock.mode (f a) k = 0) : f a = 0 := by
  have per : Clock.Periodic (f a) := by
    intro x k j hj
    ext i b : 1
    exact (hf i b).1.regular.loop _ _ _ _ hj
  exact Clock.ext_mode (hf.lifts c.stable a) per (.const _) (fun _ _ _ _ => rfl)
    (fun k hk => by rw [Clock.mode_zero]; exact z k hk)

theorem identify (ex : Routed (Exposed s) y) {x : Packet b.page} (hx : (o.house s .warm).Has x)
    (angle : ∀ a ⦃k⦄, CartInt k → eh k = 0 → Clock.mode (x a) k = Clock.mode (y a) k)
    (shell : ∀ d l, CartInt l → l.1 ≠ 0 →
      x.seats d l = fig o false d.2.2 l.1 (y.seats d l)) :
    buzz o.rig (.mac none) y = x := by
  apply sub_eq_zero.mp
  funext a
  have sub := (c.cast_has hy (.mac none)).sub c.stable hx
  refine c.ext sub a (fun k hk => ?_)
  by_cases en : eh k = 0
  · rw [Pi.sub_apply, Clock.mode_sub, Pi.sub_apply,
      c.cast_angle hy ex a hk en, angle a hk en, sub_self]
  by_contra z
  obtain ⟨d,nz⟩ := c.origin_mode sub hk z
  apply nz
  have hl := Spillway.int_brand hk
  rw [linear_seats.map_sub, Pi.sub_apply, Pi.sub_apply,
    c.cast_seat hy hl en (ex hl), shell d _ hl en, sub_self]

theorem identity (ex : Routed (Exposed s) y)
    (shell : ∀ d l, CartInt l → y.seats d l ≠ 0 →
      y.seats d l = fig o false d.2.2 l.1 (y.seats d l)) :
    buzz o.rig (.mac none) y = y :=
  c.identify hy ex hy.has (fun _ _ _ _ => rfl) fun d l hl _ => by
    by_cases n : y.seats d l = 0
    · rw [n, fig_zero]
    exact shell d l hl n

end Cast

variable {o : Office b} {e : Age} {y : Packet b.page}

theorem cabin_vault_slot (hy : Cabin o e y)
    {d l} (n : y.seats d l ≠ 0) : Vault o d.2.2 := by
  by_contra h
  have q : AtCart d.2.2 y 0 := fun a v => by_contra fun ne => h (@hy.vault a (v,d.2.2) ne)
  exact n ((congrFun (q.seats d.1 d.2.1) l).trans (by rw [seats_zero]; rfl))

theorem Cast.tt_wave [Axis.Theory] [ClockTheory] [GraftTheory]
    (c : Cast o (e.showing o.toJar)) (late : e.stage = .late)
    (h : Latch o e) (hy : (o.hearth e).Wave y) (cab : Cabin o e y) :
    buzz o.rig (.mac none) y = tt o y := by
  refine c.identify hy (fun _ _ _ n => Or.inl (vault_not_open late (cabin_vault_slot cab n)))
    (h.tt_law.closed cab).has ?_ (fun _ _ hl _ => h.out_tt cab _ hl)
  intro a k hk en
  funext x
  rw [h.clock_tt cab a hk, en, fig, channel, ite_eq_left rfl]

/-! ## Release on positive calendar steps -/

/-- Slot exclusion. Does not insist there are no virtual labels.
These will be discarded when reading through the TT or wage
projector. -/
abbrev Exiled (k : Kin m) : Packet m → Prop :=
  Routed (fun _ l => channel l.1 ∉ k)

theorem Exiled.pay {k} (h : Latch o e) (hy : Cabin o e y) (ey : Exiled k y) :
    Exiled k (pay o y) := by
  intro d l hl n
  refine @ey d _ hl (fun z => n ?_)
  rw [h.out_pay hy _ hl, z, fig_zero]

theorem Exiled.tt {k} (h : Latch o e) (hy : Cabin o e y) (ey : Exiled k y) :
    Exiled k (tt o y) := by
  intro d l hl n
  refine @ey d _ hl (fun z => n ?_)
  rw [h.out_tt hy _ hl, z, fig_zero]

section
omit [Size] [Socket]
variable {j : ℕ} {l : Label m}

theorem stay_label (hush : l.1 = 0 → l.2 = 0)
    (ex : channel l.1 ∉ Kin.fresh j) :
    Coherent (.mac none) (.mac (some j)) l := by
  refine ⟨fun he => ⟨hush he,Iff.rfl⟩, fun en => ?_⟩
  constructor
  · exact fun h => ⟨trivial,h.2.1,fun rel =>
      ex ⟨_, by rw [channel, ite_eq_right en, ite_eq_left h.2.1], rel⟩⟩
  · exact fun h => ⟨trivial,h.2.1,id⟩

theorem unbind_label (ex : channel l.1 ∉ Kin.host j) :
    Coherent (.mac (some j)) .full l := by
  constructor
  · intro hz
    exact False.elim (ex (.inl (by rw [channel, ite_eq_left hz]; exact rfl)))
  · intro en
    refine iff_of_false (fun h => ?_) (fun h => h.1)
    exact ex (.inr ⟨_, by rw [channel, ite_eq_right en, ite_eq_left h.2.1], lt_of_not_ge h.2.2⟩)

end

private theorem draft_hush (late : e.stage = .late)
    (hy : (o.hearth e).Has y) (dy : Drafted o e y)
    {d l} (hl : CartInt l) (ne : y.seats d l ≠ 0) :
    l.1 = 0 → l.2 = 0 := by
  have v := dy hl ne
  rw [penNib, ite_eq_right (by simp [late])] at v
  rcases v with rfl | vx
  · exact fun _ => rfl
  exact (Cast.admits hy hl ne).zero (vault_not_open late vx)

theorem Exiled.vault [FourierTheory] (late : e.stage = .late)
    (hy : (o.hearth e).Has y) (dy : Drafted o e y)
    {j} (ey : Exiled (.host j) y)
    {a z} (n : y a z ≠ 0) : Vault o z.2 := by
  by_contra hn
  have h (a θ l) (hl : CartInt l) : y.seats (a,θ,z.2) l = 0 := by
    by_contra ne
    have v := dy hl ne
    rw [penNib, ite_eq_right (by simp [late])] at v
    rcases v with rfl|s
    · exact ey hl ne (.inl (by rw [Prod.fst_zero, channel, ite_eq_left rfl]; exact rfl))
    exact hn s
  have zero : Album (0 : Packet b.page) :=
    fun _ => ⟨.const _,fun _ _ _ => rfl⟩
  exact n (Facet.ext (album hy) zero (fun a θ => Facet.flat_snap.mpr
    (fun l hl => (h a θ l hl).trans (by rw [seats_zero]; rfl))) a z.1)

namespace Spillway

variable [Axis.Theory] [FourierTheory]
variable {seed F : Packet b.page}

theorem stay (p : Spillway o (e.showing o.toJar)) (late : e.stage = .late)
    (fb : (o.hearth e).Feedback (o.rig.furnace (.mac none)) seed y F)
    (dy : Drafted o e y) (df : Drafted o e F)
    {j} (ey : Exiled (.fresh j) y) (ef : Exiled (.fresh j) F) :
    (o.hearth e).Feedback (o.rig.furnace (.mac (some j))) seed y F := by
  refine p.switch fb (fun a k hk nz => ?_)
  have hl := int_brand hk.int
  rcases nz with n|n
  · obtain ⟨d,h⟩ := p.origin_mode fb.wave.has hk.int n
    exact stay_label (draft_hush late fb.wave.has dy hl h) (ey hl h)
  · obtain ⟨d,h⟩ := p.origin_mode fb.has hk.int n
    exact stay_label (draft_hush late fb.has df hl h) (ef hl h)

theorem unbind {s} (p : Spillway o s)
    {j} (fb : (o.house s .warm).Feedback (o.rig.furnace (.mac (some j))) seed y F)
    (ey : Exiled (.host j) y) (ef : Exiled (.host j) F) :
    (o.house s .warm).Feedback (o.rig.furnace .full) seed y F := by
  refine p.switch fb (fun a k hk nz => unbind_label ?_)
  have hl := int_brand hk.int
  rcases nz with n|n
  · obtain ⟨d,h⟩ := p.origin_mode fb.wave.has hk.int n
    exact ey hl h
  · obtain ⟨d,h⟩ := p.origin_mode fb.has hk.int n
    exact ef hl h

end Spillway

end

/-!
# Casting and seed apparatus

For the transfers and to press fresh waves into chambers
we use the detailed design on EH windows,
identifying the retained part through an active label
and exhibiting the waves sent in from stems.
Includes:

* transferring response to a fresh wave from a release to retention;
* opening through the wall at the cut.

F.D7–9.
-/

open ZoomCalc Place Aurora
open scoped Classical

open Axis
open scoped ArrayFast
variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
  {m : Menu} {b : Book} {o : Office b} {s : Show o.toJar}

/-! ## Slot recognition through EH windows -/

structure Foundry (o : Office b) : Prop where
  hot : o.Hot
  sleet : o.Sleet
  pins {s : Show o.toJar} : s.Valid → o.Pins s .warm
  auth : Authentic o.toJar o.vignette o.seed o.ehDock
  windows {k} : o.plan.Has k → eh k ≠ 0 →
    o.plan.windows k ⊆ o.ehDock.plan.windows k
  buzz {k} : CartInt k → eh k ≠ 0 → ∀ t, o.rig.dock.buzz t k = o.ehDock.buzz t k

section
omit [Size] [Socket]

private theorem keep_iff (t) (l : Label m) :
    Aurora.keep t l ↔ OnRail l ∧ Pouring t l.1 := by
  rw [Aurora.keep, and_congr_right_iff]
  intro hr
  cases t with
  | wall => simp [Pouring, Water]
  | full => simp [Pouring, Water]
  | mac z =>
    have eq : ∀ a b, Ret.mac a = Ret.mac b ↔ a = b :=
      fun _ _ => ⟨by rintro h; cases h; rfl, congrArg _⟩
    cases z <;> simp [Pouring, Water, hr.1, Ret.release, eq]

private theorem keep_full (l : Label m) : Aurora.keep (.mac none) l ↔ OnRail l := by
  rw [keep_iff]
  exact and_iff_left_of_imp fun h => ⟨trivial,h.1,id⟩

theorem rail_word {j : Jar b} {k : Stem j.a}
    (r : Show.Read (j := j) k) : OnRail k.word := by
  refine ⟨r.single, ?_⟩
  change _ = Slate.copy (receipt k.code)
  rw [receipt, ite_eq_left r.single, r.point, r.phrase]
  rfl

end

omit [Socket] in
theorem onRail (g : s.Grammar) {d l} (ad : s.Admits d l)
    (ex : Exposed s d l) (ne : l.1 ≠ 0) (hs : l.1.Single) :
    OnRail l := by
  rcases ex with ha | ⟨k,hk,rfl⟩
  · obtain ⟨c,u,x,bid⟩ := ad.entry ne
    obtain ⟨rfl,w,voice⟩ := g.single bid hs
    have alt := voice.entry
    refine ⟨hs, ?_⟩
    rw [receipt, ite_eq_left hs]
    exact ad.copy ha { alt with wire := w }
  exact rail_word (g.read hk)

namespace Foundry
variable (f : Foundry o)

include f

theorem mirrors : Mirrors o := by
  intro k hk ne w hw z hz t t' h y
  have he := f.windows hk ne hw
  have ke : Aurora.keep t (stub k) ↔ Aurora.keep t' (stub k) := by
    rw [keep_iff, keep_iff]
    exact and_congr Iff.rfl h
  rw [f.buzz hk.int ne t, f.buzz hk.int ne t',
    f.auth.calibrated.buzz hk.int he t y z hz, f.auth.calibrated.buzz hk.int he t' y z hz, ke]

omit f in
theorem slot_regular {F} (h : (o.house s .warm).Has F) :
    Film.Regular s.canvas.w (Function.uncurry F) :=
  .matrix (fun i j => (h i j).1.regular)

theorem spill [FourierTheory] [IntegrationTheory]
    (hs : s.Valid) : Spillway o s where
  safe := f.hot.sound.safe
  mirrors := f.mirrors
  sleet := f.sleet
  fine hy a := by
    intro i j
    have pl := f.hot.place hs Season.warm_valid (l := .bare) (t := .wall) (by simp)
    exact pl.fine (hy i j) a
  origin {F} hf a k x _ ne := by
    by_contra! h
    apply ne
    exact (mode_seat (slot_regular hf).width.lifts a k x).trans
      ((congrArg (fourierCoeffZ · (chi k)) (funext h)).trans (fourierCoeffZ_zero _))

section Window
omit f [Request] [Design] [Forecast] [Size] [Socket]
open scoped Matrix
variable {w : Window} {z : K4}

private theorem return_metric (g : w.Good) (hz : z ∈ w.S) (y) :
    (w.pixel z).back (w.e z • w.Y y z) = y (w.chart z) := by
  have j := (g.jac_good _ hz).isUnit
  rw [Window.Y, smul_inv_smul₀ (g.e _ hz)]
  simp only [Pixel.back, Window.metric, Window.pixel]
  rw [mul_smul_comm, smul_mul_assoc, inv_smul_smul₀ g.scale,
    mul_assoc _ (_ * _), mul_assoc, Matrix.mul_nonsing_inv _ j, mul_one,
    ← mul_assoc, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ j,
    Matrix.transpose_one, one_mul]

private theorem return_tt (g : w.Good) (hz : z ∈ w.S) {y m}
    (h : w.Y y z = w.render z (w.label m z)) :
    y (w.chart z) = (w.pixel z).emit ((w.pixel z).label (m (w.chart z))) := by
  have d : w.label m z = (w.e z)⁻¹ • (w.pixel z).label (m (w.chart z)) := by
    rw [Window.label, Window.Y, (SW.lin_readTT ..).map_smul, smul_comm]
    rfl
  rw [← return_metric g hz y, h, d, Window.render, (SW.lin_writeTT ..).map_smul,
    smul_comm (w.amp z), smul_inv_smul₀ (g.e _ hz)]
  rfl

end Window

variable [Pane.Factory]

private theorem shape (hs : s.Valid) {k d} (hk : CartInt k) (ne : eh k ≠ 0)
    (ad : s.Admits d (stub k)) (ex : Exposed s d (stub k)) (y) :
    o.rig.dock.buzz (.mac none) k y d.2.2 = fig o false d.2.2 (eh k) (y d.2.2) := by
  obtain ⟨c,u,x,hx⟩ := ad.entry ne
  have ha : Anchor o.toJar c u (eh k) := ⟨ne,s,hs.sound,d,x,hx⟩
  let w := f.auth.camera.window c (stub k)
  have hw := (f.auth.calibrated.windows k w).mpr ⟨c,u,ha,rfl⟩
  obtain ⟨z,hz,_⟩ := f.auth.lens.geometry.seating.center hx.lit hx.slot.window
  have zw : z ∈ w.S := f.auth.valid.seats hs.sound hx ne hz
  have chart : w.chart z = d.2.2 := hz.screen
  have prop := f.auth.valid.proper (l := stub k) ha
  have good : w.Good := (Pane.Factory.ticket (f.auth.valid.plate c) prop.ready).good
  have eq := f.auth.calibrated.buzz hk hw (.mac none) y z zw
  rw [keep_full] at eq
  rw [f.buzz hk ne, ← chart, fig, channel, ite_eq_right ne]
  by_cases sing : (eh k).Single
  · rw [ite_eq_left (onRail (f.auth.admission hs.sound).grammar ad ex ne sing)] at eq
    have px : o.vignette.view (w.chart z) (eh k) = w.pixel z := prop.view sing zw
    rw [ite_eq_left sing, px]
    exact return_tt good zw eq
  · rw [ite_eq_right (fun h => sing h.1)] at eq
    rw [ite_eq_right sing]
    refine (return_metric good zw _).symm.trans ?_
    rw [eq, smul_zero, (w.pixel z).linear_back.map_zero]

theorem cast [FourierTheory] [IntegrationTheory] (hs : s.Valid) : Cast o s where
  toSpillway := f.spill hs
  hot := f.hot
  valid := hs
  spoke h := (f.auth.admission hs.sound).grammar.read h
  pins := f.pins hs
  shape_zero {l} hl ne x y z := by
    let k := pack (l,0)
    have hk : CartInt k := pack_reindex.cartInt_iff.mpr (cartInt_prod.mpr ⟨hl,.zero⟩)
    have n : eh k ≠ 0 := by simpa only [k, pack_apply, eh_enc] using ne
    rw [f.buzz hk n]
    exact f.auth.proscenium.buzz_local _ _ _ _ hk z
  shape {d l} hl ne ad ex y := by
    let k := pack (l,0)
    have hk : CartInt k := pack_reindex.cartInt_iff.mpr (cartInt_prod.mpr ⟨hl,.zero⟩)
    have hr := f.shape hs (d := d) hk
    simp only [k, pack_apply, stub, eh_enc, gh_enc, Prod.mk.eta] at hr
    exact hr ne ad ex y

end Foundry

/-! ## Seed and primary economics -/

local notation "hut" => o.house s Season.warm

omit [Size] [Socket] in
private theorem tag_test (h : 0 < b.f) : priceTag b ≤ b.f := by eprice [h]

/-- Value of component Y in one slot. -/
abbrev heel (o : Office b) (t : Ret) (u v : Packet b.page) : Packet b.page :=
  (mold o.rig t u (fun _ : Unit => v) Finset.univ).y

namespace Thermal

section
variable {t : Ret} (T : Thermal o s .warm t) {u} (hu : Kindling b (o.house s .warm) u)
include T hu

theorem heel_wave {v} (hv : MetB hut v) : (hut).Wave (heel o t u v) :=
  (T.frozen hu hv).feedback.wave

theorem heel_family {X R : Type} [Reps X R] [Tabular X]
    {w : X → Packet b.page} (hw : Bunch hut w) : Bunch hut (heel o t u ∘ w) := by
  obtain ⟨p,hp⟩ := hw.bd
  exact ⟨fun x => T.wave_met (T.heel_wave hu (hw.point x)),
    T.y.lifts (fun _ => hu) (Bunch.const T.stable hu.metB).lift (fun _ : Unit => hw) _,
    _, fun x => T.y.one_price hu (hw.met x) (hp x)⟩

end

variable {j : ℕ} (T : Thermal o s .warm (.mac (some j))) {u} (hu : Kindling b (o.house s .warm) u)
include T hu

theorem primary_wave {v} (hv : MetB hut v) :
    (hut).Wave (primary o.rig j u v) :=
  (T.buzzer (.mac none)).wave (T.heel_wave hu hv)

theorem primary_price {v} (hv : MetB hut v) {q} (hp : Price q v) :
    Price (q-2*b.f-b.f) (primary o.rig j u v) :=
  (T.buzzer (.mac none)).price (T.heel_wave hu hv) (T.y.one_price hu hv.met hp)

theorem primary_fuel {v} (hv : MetB hut v) : MetB hut (primary o.rig j u v) := by
  obtain ⟨q,hq⟩ := hv.bd
  exact ⟨T.wave_met (T.primary_wave hu hv),_,T.primary_price hu hv hq⟩

theorem primary_family {X R : Type} [Reps X R] [Tabular X]
    {w : X → Packet b.page} (hw : Bunch hut w) :
    Bunch hut (primary o.rig j u ∘ w) := by
  obtain ⟨q,hq⟩ := hw.bd
  exact ⟨fun x => (T.primary_fuel hu (hw.point x)).met,
    (T.buzzer _).lifts (fun x => T.heel_wave hu (hw.point x)) (T.heel_family hu hw).lift,
    _,fun x => T.primary_price hu (hw.point x) (hq x)⟩

theorem primary_tab [GenericTheory] [IntegrationTheory]
    {X R : Type} [Reps X R] [Tabular X]
    {w : X → Packet b.page} (hw : Bunch hut w) :
    primary o.rig j u (packetSum w) = packetSum (primary o.rig j u ∘ w) := by
  unfold primary
  rw [T.y.one_rider hu (hw.metB T.stable) hw rfl]
  exact (T.buzzer _).packetSum (fun x => T.heel_wave hu (hw.point x)) (T.heel_family hu hw).lift

theorem primary_pair {v w} (hv : MetB hut v) (hw : MetB hut w)
    (base : Kiln.companion u = u) (hwv : w = Kiln.companion v) :
    primary o.rig j u w = Kiln.companion (primary o.rig j u v) := by
  have e : Kiln.companion (heel o _ u v) = heel o _ u w :=
    (T.companion hu hu (fun _ => hv) (fun _ => hw) base (fun _ => hwv.symm) _).y
  refine (congrArg _ e.symm).trans
    ((T.buzzer (.mac none)).companion (T.heel_wave hu hv) (e.symm ▸ T.heel_wave hu hw))

theorem primary_moving {v} (hv : MetB hut v) (mu : b.Moving u) (mv : b.Moving v) :
    b.Moving (primary o.rig j u v) :=
  (T.buzzer _).moving (T.heel_wave hu hv)
    ((T.mold hu (fun _ => hv) _).moves mu (fun _ => mv)).y

theorem primary_lip {u'} (hu' : Kindling b hut u')
    {p} (hp : Price p (u-u')) {v} (hv : MetB hut v) {q} (hq : Price q v) :
    Price (p+q-2*b.f-b.f) (primary o.rig j u v - primary o.rig j u' v) := by
  unfold primary
  rw [← (T.buzzer _).linear.map_sub]
  exact (T.buzzer _).price ((T.heel_wave hu hv).sub T.stable (T.heel_wave hu' hv))
    (T.y.one_lip hu hu' hv.met hq hp)

end Thermal

structure Burner (o : Office b) (s : Show o.toJar) : Prop extends Foundry o where
  valid : s.Valid
  seed_wave {F} : s.Contract F → (o.house s .warm).Wave (o.seed F)
  thermal (d) : Thermal o s .warm (.mac d)
  reads {d k} : s.Speaks d k → let p := o.vignette.view d.2.2 k.code; ∀ t, p.label (p.emit t) = t

namespace Burner

variable (g : Burner o s) {F G : Kick o.a}

include g

theorem speaks (hf : s.Contract F) {d l} (hl : CartInt l)
    (n : Packet.seats (o.seed F) d l ≠ 0) :
    ∃ k, F k ≠ 0 ∧ s.Speaks d k ∧ l = k.word := by
  obtain ⟨_,h,rfl,c⟩ := (g.auth.debut g.valid hf).voice hl n
  exact ⟨_,c,h,rfl⟩

theorem read {d k} (h : s.Speaks d k) : Show.Read (j := o.toJar) k :=
  (g.auth.admission g.valid.sound).grammar.read h

theorem seed_slot (hf : s.Contract F) {d l} (hl : CartInt l)
    (n : Packet.seats (o.seed F) d l ≠ 0) :
    Packet.seats (o.seed F) d l = fig o false d.2.2 l.1 (Packet.seats (o.seed F) d l) := by
  obtain ⟨k,_,voice,rfl⟩ := g.speaks hf hl n
  have one : k.word.1.Single := (g.read voice).single
  have ne : k.word.1 ≠ 0 := (g.read voice).ne
  have emiss := (g.auth.debut g.valid hf).emit voice
  change Packet.seats (o.seed F) d k.word = _ at emiss
  rw [emiss, fig, channel,
    ite_eq_right ne, ite_eq_left one]
  change _ = (o.vignette.view _ k.code).emit ((o.vignette.view _ k.code).label _)
  rw [smul_smul, (Pixel.linear_label _).map_smul, g.reads voice, (Pixel.linear_emit _).map_smul]

theorem seed_route (hf : s.Contract F) :
    Routed (fun _ l => l.1 ≠ 0) (o.seed F) := by
  intro d l hl n
  obtain ⟨k,_,voice,rfl⟩ := g.speaks hf hl n
  exact (g.read voice).ne

theorem seed_buzz [Axis.Theory] [ClockTheory] [GraftTheory]
    (cast : Cast o s) (hf : s.Contract F) :
    buzz o.rig (.mac none) (o.seed F) = o.seed F := by
  refine cast.identity (g.seed_wave hf) ?_ (fun _ _ => g.seed_slot hf)
  intro d l hl n
  obtain ⟨k,_,voice,rfl⟩ := g.speaks hf hl n
  exact .inr ⟨_,voice,rfl⟩

theorem pair (hf : s.Contract F) (hG : s.Contract G) (he : F.Pair G) :
    o.seed G = companion (o.seed F) :=
  (funext fun a => funext fun z => Matrix.ext fun i j =>
    (g.auth.assembles g.valid).pair hf hG he a z i j).symm

theorem seed_met (hf : s.Contract F) : Packet.Met hut (o.seed F) :=
  (g.thermal none).wave_met (g.seed_wave hf)

theorem pos : 0 < b.f := (g.thermal none).pos

theorem price (hf : s.Contract F) {q} (hq : Price q F) :
    Price (q-2*b.f) (o.seed F) :=
  ((g.auth.debut g.valid hf).price hq).mono (by linarith only [tag_test g.pos])

variable [GenericTheory] [IntegrationTheory]

theorem fuel (hf : s.Contract F) : MetB hut (o.seed F) := by
  obtain ⟨_,hp⟩ := contractCost hf
  exact ⟨g.seed_met hf,_,g.price hf hp⟩

theorem raw : FireLaw o s o.seed where
  zero := g.auth.linear.map_zero
  add _ _ := g.auth.linear.map_add ..
  sub _ _ := g.auth.linear.map_sub ..
  smul _ _ := g.auth.linear.map_smul ..
  price hf hp := (g.price hf hp).mono (by linarith only [g.pos])
  fuel hf := g.fuel hf
  wave hf := g.seed_wave hf
  bunch lift hf := by
    obtain ⟨_,hp⟩ := contractCostFamily hf lift
    exact ⟨fun x => g.seed_met (hf x), (g.auth.assembles g.valid).lifts _ hf lift,
      _, fun x => g.price (hf x) (hp x)⟩
  tab {X R} _ _ _ _ lift hf := (g.auth.assembles g.valid).tab (.mk X R) _ hf lift

theorem froth {u} (hu : Kindling b hut u) (j) : FireLaw o s (foam o j u) := by
  have T := g.thermal (some j)
  have lin := (T.buzzer (.mac none)).linear
  exact {
    zero := by
      unfold foam primary
      rw [g.raw.zero, T.y.one_zero hu, lin.map_zero]
    add := fun hf hG => by
      unfold foam primary
      rw [g.raw.add hf hG, T.y.one_add hu (g.fuel hf) (g.fuel hG), lin.map_add]
    sub := fun hf hG => by
      unfold foam primary
      rw [g.raw.sub hf hG, T.y.one_sub hu (g.fuel hf) (g.fuel hG), lin.map_sub]
    smul := fun hf _ => by
      unfold foam primary
      rw [g.raw.smul hf, T.y.one_smul hu (g.fuel hf), lin.map_smul]
    price := fun hf hp =>
      (T.primary_price hu (g.fuel hf) (g.price hf hp)).mono (by linarith only [g.pos])
    fuel := fun hf => T.primary_fuel hu (g.fuel hf)
    wave := fun hf => T.primary_wave hu (g.fuel hf)
    bunch := fun lift hf => T.primary_family hu (g.raw.bunch lift hf)
    tab := fun lift hf => by
      unfold foam
      rw [g.raw.tab lift hf]
      exact T.primary_tab hu (g.raw.bunch lift hf)
  }

theorem kettle : Kettle o s where
  seed := g.raw
  seed_pair hf := g.pair hf
  seed_moves hf := (g.auth.debut g.valid hf).moving
  speaks hf := g.speaks hf
  foam_moves hu mu hf _ :=
    (g.thermal _).primary_moving hu (g.fuel hf) mu (g.auth.debut g.valid hf).moving
  foam_pair hu cu hf hG he _ :=
    (g.thermal _).primary_pair hu (g.fuel hf) (g.fuel hG) cu (g.pair hf hG he)
  lip hu hu' hp hf hq _ :=
    ((g.thermal _).primary_lip hu hu' hp (g.fuel hf) (g.price hf hq)).mono
      (by linarith only [g.pos])
  foam hu := g.froth hu

end Burner

/-! ## From feedback transfer to comparison -/

abbrev toe (o : Office b) (t : Ret) (u v : Packet b.page) : Packet b.page :=
  (mold o.rig t u (fun _ : Unit => v) Finset.univ).F

section
omit [Socket]
variable {h : Hearth (Fin (G.dim m))} {v : Packet m}

theorem center_of_wave (w : h.Wave v) : center v = 0 := by
  funext a z
  exact congrFun (w.mean a) z.2

theorem split_of_wave (w : h.Wave v) : v.split = (0,v) :=
  Prod.ext (funext w.mean) (funext fun a => Clock.osc_of_mean_zero (w.mean a))

end

section
omit [Request] [Design] [Forecast] [Size] [Socket]
variable {ι : Type} {f f' : Furnace ι}

private theorem serve_eq (e : f.oracle = f'.oracle) (g y) :
    f.serve .bare g y = f'.serve .bare g y := by unfold Furnace.serve; rw [e]

private theorem switch_step [Finite ι] {h : Hearth ι} {k : Fuel ι} {y F}
    (fb : h.Feedback f' k.2 y F) (den : F = f.serve .bare k.1 y)
    (e : f.oracle = f'.oracle) :
    f'.step .bare k y = y := by
  rw [den, serve_eq e] at fb
  exact funext fun a => (fb.fixed a).symm

end

/-- Zeroth order: retention change. -/
theorem ice_transfer [BoilerTheory] {t t' : Ret}
    (T : Thermal o s .warm t) (T' : Thermal o s .warm t')
    {u} (hu : Kindling b hut u)
    (fb : (hut).Feedback (o.rig.furnace t') u.split.2
      (pour o.rig t u).y (pour o.rig t u).F) :
    ice o t u = ice o t' u := by
  have ys : (pour o.rig t u).y = (pour o.rig t' u).y := by
    exact T'.lit.unique (T'.paid hu) fb.wave (T.lit.price_y (T.paid hu))
      (switch_step (k := u.spill o.oracle.venue) fb (Furnace.solve_F ..) rfl)
  funext a θ
  rw [ice, ice, ys]

variable {j : ℕ} {u v : Packet b.page}

theorem shot_feedback {t : Ret}
    (T : Thermal o s .warm t) (hu : Kindling b hut u)
    (hv : MetB hut v) (wave : (hut).Wave v) :
    (hut).Feedback (o.rig.furnace t) v (heel o t u v) (toe o t u v) := by
  have q := (T.frozen hu hv).feedback
  rw [split_of_wave wave] at q
  exact q

local notation "m0" => Ret.mac none
local notation "mj" => Ret.mac (some j)
local notation "P" => primary o.rig j u v

/-- First order: from the fresh release to response using the primary.
At fixed older background, provided the latter survives the change
of retention and the directional release actually solves untrimmed
feedback. -/
theorem rise (p : Spillway o s)
    (T : Thermal o s .warm mj) (mac : Thermal o s .warm m0)
    (hu : Kindling b hut u) (hv : MetB hut v)
    (wave : (hut).Wave v)
    (owns : buzz o.rig m0 v = v)
    (base : ice o m0 u = ice o mj u)
    (full : (hut).Feedback (o.rig.furnace .full) v (heel o mj u v) (toe o mj u v)) :
    heel o mj u v = heel o m0 u P ∧ toe o mj u v = toe o m0 u P := by
  have raw := T.frozen hu hv
  have wp := T.primary_wave hu hv
  refine mac.frozen_unique hu (T.primary_fuel hu hv) ⟨?_,raw.bd,?_⟩
  · rw [split_of_wave wp]
    exact p.replant full owns wp
  · intro a θ
    rw [base, center_of_wave wp, ← center_of_wave wave]
    exact raw.lin a θ

section

variable {σ : Type} [Finite σ] {v : σ → Packet b.page}

omit [Socket] [Finite σ] in
theorem mold_single {t i x} (h : v i = x) :
    mold o.rig t u v {i} =
      mold o.rig t u (fun _ : Unit => x) Finset.univ := by
  simp only [mold, Furnace.response, show (Finset.univ : Finset Unit) = {()} from rfl,
    Butterfly.variation_singleton, h]

/-- Higher-degree coefficients come with homogeneous feedback. -/
theorem Thermal.feedback_many {t} (T : Thermal o s .warm t)
    (hu : Kindling b hut u) (hv : ∀ i, MetB hut (v i))
    {I} (many : 2 ≤ Finset.card I) :
    (hut).Feedback (o.rig.furnace t) 0
      (Kiln.mold o.rig t u v I).y (Kiln.mold o.rig t u v I).F := by
  have fb := (T.mold hu hv I).feedback
  rw [seedSlot, Butterfly.slot_large _ _ many] at fb
  exact fb

end

/-! ## The wall -/

section
variable (o) (e : Age)

/-- Apparatus benchmarked for both running and cutting steps. -/
structure Landing : Prop extends Burner o (e.showing o.toJar) where
  age : e.Valid b
  stage : e.stage = .cut ∨ e.stage = .late
  kettle : Kettle o (e.showing o.toJar)
  cast : Cast o (e.showing o.toJar)
  oar : Oar o e
  draft {d} {σ : Type} [Finite σ] {u} {v : σ → Packet b.page} :
    (d = none ∨ d = some e.j) →
    Kindling b (o.hearth e) u → (∀ i, MetB (o.hearth e) (v i)) →
    Drafted o e u → (∀ i, Drafted o e (v i)) →
    ∀ I, Drafted o e (mold o.rig (.mac d) u v I).y ∧ Drafted o e (mold o.rig (.mac d) u v I).F

end

variable {e : Age}
local notation "day" => e.showing o.toJar
local notation "run" => Ret.mac (some e.j)

theorem Burner.landing [Wire] [Pane.Factory] [VentTheory] [ButterflyTheory]
    [FourierTheory] [IntegrationTheory] [GenericTheory]
    (g : Burner o day) (age : e.Valid b)
    (B : Buttress o e) (braz : ∀ d, Brazier o day (.mac d)) :
    Landing o e where
  toBurner := g
  age := age
  stage := B.stage
  kettle := g.kettle
  cast := g.toFoundry.cast g.valid
  oar := B.oar g.kettle braz
  draft hd hu hv du dv I :=
    let h := B.grade hd (braz _) hu hv du dv (I := I)
    ⟨(keen_of_tent h.y.has).ok, (keen_of_tent h.F).ok⟩

namespace Landing

variable (g : Landing o e)

include g

theorem mac : Thermal o day .warm m0 := g.thermal _

theorem launch : Thermal o day .warm run := g.thermal _

theorem draftHeel (hu : Kindling b (o.hearth e) u) (hv : MetB (o.hearth e) v)
    (du : Drafted o e u) (dv : Drafted o e v) :
    Drafted o e (heel o run u v) ∧ Drafted o e (toe o run u v) :=
  g.draft (.inr rfl) hu (fun _ => hv) du (fun _ => dv) _

theorem draftPour (hu : Kindling b (o.hearth e) u) (du : Drafted o e u) :
    Drafted o e (pour o.rig m0 u).y ∧ Drafted o e (pour o.rig m0 u).F := by
  simpa only [mold_empty] using g.draft (.inl rfl) hu (fun _ : Unit => hu.metB) du (fun _ => du) ∅

variable (cut : e.stage = .cut)
include cut

theorem start : e.j = 0 :=
  Nat.eq_zero_of_not_pos fun h => by simpa [cut] using g.age.late.mpr h

variable [Axis.Theory] [FourierTheory] [GraftTheory] [ClockTheory] [RawTheory]
variable {F : Kick o.a}
local notation "seed" => o.seed F
local notation "prim" => foam o e.j 0 F

/-- Through wall or full resolution. -/
theorem open_full (hf : (day).Contract F) (sd : Drafted o e seed)
    {t} (dry : ¬ Water t) :
    (o.hearth e).Feedback (o.rig.furnace t) seed
      (heel o run 0 seed) (toe o run 0 seed) := by
  have zero := g.launch.zero
  have fuel := g.kettle.seed.fuel hf
  have wave := g.kettle.seed.wave hf
  have fb := shot_feedback g.launch zero fuel wave
  refine g.cast.at_pilot dry ?_ ?_ ?_ (g.seed_route hf) ?_
  · rwa [← g.start cut]
  · rw [← g.start cut]
    exact (g.launch.buzzer _).lock fb
  · have hf := g.launch.frozen_zero (g.launch.frozen zero fuel)
    rwa [center_of_wave wave, zero_add] at hf
  · intro d l hl n
    have q := (g.draftHeel zero fuel .zero sd).1 hl n
    rwa [penNib, ite_eq_left cut] at q

theorem cut_rise (hf : (day).Contract F) (sd : Drafted o e seed) :
    heel o run 0 seed = heel o m0 0 prim ∧ toe o run 0 seed = toe o m0 0 prim := by
  refine rise g.cast.toSpillway g.launch g.mac g.mac.zero (g.kettle.seed.fuel hf)
    (g.kettle.seed.wave hf) (g.seed_buzz g.cast hf) ?_
    (g.open_full cut hf sd (by simp [Water]))
  funext a θ
  rw [g.mac.ice_zero, g.launch.ice_zero]

theorem cut_wall (hf : (day).Contract F) (sd : Drafted o e seed) :
    (o.hearth e).Feedback (o.rig.furnace .wall) seed
      (heel o m0 0 (foam o 0 0 F)) (toe o m0 0 (foam o 0 0 F)) := by
  obtain ⟨hy,hF⟩ := g.cut_rise cut hf sd
  rw [← g.start cut, ← hy, ← hF]
  exact g.open_full cut hf sd (by simp [Water])

theorem thatch {W : Batch o.a} {d}
    (good : W.Good o.toJar e) (night : W.Night d) :
    Thatch o e W where
  one i := by
    have sd : Drafted o e (o.seed (W i)) := by
      refine g.oar.seed (good i) (fun k n => ⟨by rw [g.start cut]; exact Nat.zero_le _, ?_⟩)
      obtain ⟨_,h⟩ := (night n).1
      rw [h]
      exact fun _ => rfl
    dsimp only [kilnWall, Sample.grit]
    rw [mold_single rfl]
    exact g.cut_wall cut (good i) sd
  next {I} many := by
    dsimp only
    intro off
    have fb := g.mac.feedback_many g.mac.zero
      (v := (W.moonPack o 0).seed)
      (fun i => (g.kettle.foam g.mac.zero _).fuel (good i)) many
    constructor
    · intro a k hk hz
      exact g.cast.mode_pair fb.wave.has fb.has hk
        (fun d => off d (Spillway.int_brand hk) (.inl hz)) a
    exact fun h => g.cast.wall fb
      (fun d _ hl v => off d hl (v.imp_right fun m => ⟨h,m⟩))

end Landing

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
